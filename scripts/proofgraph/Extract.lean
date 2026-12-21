import StrictHomogeneity.IntegerOrdinalAudits
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.ForEachExpr
import Lean.DeclarationRange

/-!
Extract the dependency graph of the namespace audit and its external dependencies.
Run with Lean 4.24 in the built hierarchy project; writes NDJSON.
-/

open Lean Elab Command Meta

namespace ProofGraph

private def isProject (name : Name) : Bool :=
  -- Include safe private declarations as well as the public names in the hierarchy.
  (`StrictHomogeneity).isPrefixOf (privateToUserName name)

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"

/-- Lean 4.19's getUsedConstants skips the inductive name on a projection.
Record both ordinary constants and projection types to match the 4.36 graph. -/
private def references (e : Expr) : MetaM (Array Name) := do
  let names ← IO.mkRef ({} : NameSet)
  e.forEach fun sub => do
    match sub with
    | .const n _ | .proj n _ _ => names.modify (·.insert n)
    | _ => pure ()
  return (← names.get).toArray

/-- The structural part of Lean's ConstantInfo.getUsedConstantsAsSet, including the
constructor self-reference, augmented by the constructor and body of each recursor rule. -/
private def structural (info : ConstantInfo) : MetaM NameSet := do
  match info with
  | .inductInfo v => return .ofList v.ctors
  | .ctorInfo v => return ({} : NameSet).insert v.name
  | .recInfo v =>
    let mut deps : NameSet := .ofList v.all
    for rule in v.rules do
      deps := deps.insert rule.ctor
      for dep in ← references rule.rhs do
        deps := deps.insert dep
    return deps
  | _ => return {}

private def prettyType (type : Expr) : MetaM String := do
  return (← ppExpr type).pretty 120

/-- Explicit proof arguments, in binder order. For example, a binder (p : Prop)
is a parameter, while a binder (h : p) is a hypothesis. -/
private def hypotheses (type : Expr) : MetaM (Array Json) :=
  forallTelescope type fun args _ => do
    let mut out := #[]
    for arg in args do
      let d ← arg.fvarId!.getDecl
      if d.binderInfo.isExplicit && (← isProp d.type) then
        out := out.push <| Json.mkObj [
          ("name", toJson d.userName.eraseMacroScopes.toString),
          ("type", toJson (← prettyType d.type))]
    return out

private def namesJson (names : Array Name) : Json :=
  toJson <| (names.qsort Name.lt).map Name.toString

private def emit : MetaM Unit := do
  let env ← getEnv
  let kernel := env
  let output ← IO.FS.Handle.mk "verification/proofgraph-rows.ndjson" .write
  let mut roots := #[]
  for (name, info) in env.constants.toList do
    if isProject name && !(info.isUnsafe || info.isPartial) then
      roots := roots.push name
  let mut pending := (roots.qsort Name.lt).toList
  let mut seen : NameSet := {}
  repeat
    let name :: rest := pending | break
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some info := kernel.find? name
      | throwError "Missing checked declaration {name}"
    let typeDeps ← references info.type
    let valueDeps ← match info.value? (allowOpaque := true) with
      | some value => references value
      | none => pure #[]
    let extraDeps := (← structural info).toArray
    for dep in typeDeps ++ valueDeps ++ extraDeps do
      unless seen.contains dep do pending := dep :: pending
    let project := isProject name
    let modName := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!.toString
      | none => ""
    let line := match ← findDeclarationRanges? name with
      | some range => range.selectionRange.pos.line
      | none => 0
    let axs ← if project then Lean.collectAxioms name else pure #[]
    let hyps ← if project && info.isTheorem then hypotheses info.type else pure #[]
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("display", toJson (privateToUserName name).toString),
      ("kind", toJson (kind info)),
      ("module", toJson modName),
      ("line", toJson line),
      ("project", toJson project),
      ("typeDeps", namesJson typeDeps),
      ("valueDeps", namesJson valueDeps),
      ("extraDeps", namesJson extraDeps),
      ("axioms", namesJson axs),
      -- Lean 4.19 computes each axiom set afresh. Maintain the same schema
      -- as the 4.36 graph, where the cached and uncached answers may differ.
      ("cachedAxioms", namesJson axs),
      ("signature", toJson (← prettyType info.type)),
      ("hypotheses", toJson hyps)]
    -- Report rows individually. A single run_cmd stdout message would force
    -- Lean to reformat the entire file as one diagnostic.
    output.putStrLn row.compress

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do emit

end ProofGraph

