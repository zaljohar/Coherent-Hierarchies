import StrictHomogeneity.IntegerOrdinalAudits
import Lean
open Lean Elab Command
def roots : List Name :=
  [`StrictHomogeneity.RealEmpty.IntegerHierarchy.auditD7,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.boffa_to_consistency,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditD1,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditD2,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditD3,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditD4,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditD5,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditD6,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.hostile_unique_empty,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.hostile_global_automorphism,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.coherent_ordinal_finite,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.canonicalEquiv_order,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.canonical_iff_code,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.no_set_of_canonical,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.weak_ordinal_not_linear,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditO1,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditO2,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditO3,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditO4,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditO5,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditO6,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.auditO7,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.hostile_omega_order,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.hostile_weak_linearity,
   `StrictHomogeneity.RealEmpty.IntegerHierarchy.hostile_ambient_ordinal_collection]
def project (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).toString.startsWith "StrictHomogeneity."
  | none => false
run_cmd do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots.toArray
  let mut lines : Array String := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for dep in ci.getUsedConstantsAsSet.toList do
        if dep != n then
          lines := lines.push (n.toString ++ "\t" ++ dep.toString)
          if project env dep && !seen.contains dep then todo := todo.push dep
  liftIO <| IO.FS.writeFile "verification/integer-dependencies.tsv" (String.intercalate "\n" lines.toList ++ "\n")
  let mut mods : Array String := #[]
  for n in seen.toList do
    if let some idx := env.getModuleIdxFor? n then
      mods := mods.push (n.toString ++ "\t" ++ (env.header.moduleNames[idx.toNat]!).toString)
  liftIO <| IO.FS.writeFile "verification/integer-modules.tsv" (String.intercalate "\n" mods.toList ++ "\n")
