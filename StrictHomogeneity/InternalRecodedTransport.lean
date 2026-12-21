import StrictHomogeneity.InternalRecodedWindows
import StrictHomogeneity.InternalCoveringChain

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language DefinableMaps

abbrev L := SFml.L

/-- Compile pure source formulas with named ambient parameters. -/
def atomParam {M : Type} {n : ℕ} : Atom M n → L.Term (M ⊕ Fin n)
  | .var i => .var (.inr i)
  | .constant a => .var (.inl a)

def compileParam {M : Type} : {n : ℕ} → Fml M n → L.BoundedFormula M n
  | _, .bot => .falsum
  | _, .equal a b => .equal (atomParam a) (atomParam b)
  | _, .mem a b => .rel RelationSymbol.membership ![atomParam a,atomParam b]
  | _, .imp a b => .imp (compileParam a) (compileParam b)
  | _, .all a => .all (compileParam a)

@[simp] theorem atomParam_eval {M N : Type} [L.Structure N] {n : ℕ}
    (a : Atom M n) (e : M → N) (v : Fin n → N) :
    (atomParam a).realize (Sum.elim e v) = a.eval e v := by cases a <;> rfl

theorem compileParam_eval {M N : Type} [L.Structure N] {n : ℕ}
    (p : Fml M n) (e : M → N) (v : Fin n → N) :
    (compileParam p).Realize e v ↔ p.eval (ExactFO.rel (C := Empty) N) e v := by
  induction p with
  | bot => rfl
  | equal a b => simp [compileParam,BoundedFormula.Realize,Fml.eval]
  | mem a b =>
    change Structure.RelMap (L := L) (M := N) RelationSymbol.membership _ ↔ _
    have he : (fun j => (![atomParam a,atomParam b] j).realize (Sum.elim e v)) =
        ![a.eval e v,b.eval e v] := by funext j; fin_cases j <;> simp
    rw [he]
    rfl
  | imp p q hp hq => exact imp_congr (hp v) (hq v)
  | all p hp => exact forall_congr' (fun x => hp (Fin.snoc v x))

theorem param_elementary {M N C : Type} [L.Structure M] [L.Structure N]
    (e : M ↪ₑ[L] N) {n : ℕ} (φ : Fml C n) (p : C → M) (v : Fin n → M) :
    φ.eval (ExactFO.rel (C := Empty) M) p v ↔
      φ.eval (ExactFO.rel (C := Empty) N) (e ∘ p) (e ∘ v) := by
  let ψ := φ.mapConsts p
  have h := e.map_boundedFormula (compileParam ψ) id v
  rw [compileParam_eval,compileParam_eval] at h
  simpa [ψ,Function.comp_def] using h.symm

/-- The recoded relation in an elementary extension is interpreted by the
same source formula, with its parameters transported by the embedding. -/
def recRel {C N : Type} [L.Structure N] (r : Fml C 2) (p : C → N) (x y : N) : Prop :=
  r.eval (ExactFO.rel (C := Empty) N) p ![x,y]

theorem recRel_transport {M N C : Type} [L.Structure M] [L.Structure N]
    (e : M ↪ₑ[L] N) (r : Fml C 2) (p : C → M) (x y : M) :
    recRel r p x y ↔ recRel r (e ∘ p) (e x) (e y) := by
  have h := param_elementary e r p ![x,y]
  have hv : e ∘ ![x,y] = ![e x,e y] := by funext i; fin_cases i <;> rfl
  rw [hv] at h
  exact h

theorem eval_substAtom_general {M N : Type} (p : M → N) {n m : ℕ} (a : Atom M n) (s : Fin n → Atom M m) (v : Fin m → N) :
    (substAtom s a).eval p v = a.eval p (fun i => (s i).eval p v) := by cases a <;> rfl

theorem eval_substFml_general {M N : Type} (E : N → N → Prop) (p : M → N) {n m : ℕ} (φ : Fml M n) (s : Fin n → Atom M m) (v : Fin m → N) :
    (substFml φ s).eval E p v ↔ φ.eval E p (fun i => (s i).eval p v) := by
  induction φ generalizing m with
  | bot => rfl
  | equal a b => simp [substFml, Fml.eval, eval_substAtom_general]
  | mem a b => simp [substFml, Fml.eval, eval_substAtom_general]
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ s v) (ihψ s v)
  | all φ ih =>
      simp only [substFml, Fml.eval]
      apply forall_congr'
      intro a
      rw [ih]
      have hh : (fun i => (substExtend s i).eval p (Fin.snoc v a)) =
          Fin.snoc (fun i => (s i).eval p v) a := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [substExtend, Atom.eval]
        · cases hsj : s j <;> simp [substExtend, hsj, Atom.rename, Atom.eval]
      rw [hh]

/-- Translate any formula in recoded membership into a source formula. -/
def translateRec {C : Type} (r : Fml C 2) : {n : ℕ} → Fml C n → Fml C n
  | _, .bot => .bot
  | _, .equal a b => .equal a b
  | _, .mem a b => substFml r ![a,b]
  | _, .imp p q => .imp (translateRec r p) (translateRec r q)
  | _, .all p => .all (translateRec r p)

theorem translateRec_eval {C N : Type} [L.Structure N] (r : Fml C 2) (p : C → N)
    {n : ℕ} (φ : Fml C n) (v : Fin n → N) :
    (translateRec r φ).eval (ExactFO.rel (C := Empty) N) p v ↔ φ.eval (recRel r p) p v := by
  induction φ with
  | bot => rfl
  | equal => rfl
  | mem a b =>
    rw [translateRec]
    -- substitution is capture-free, independently of the parameter values
    change (substFml r ![a,b]).eval _ p v ↔ recRel r p (a.eval p v) (b.eval p v)
    unfold recRel
    have hv : (fun i : Fin 2 => (![a,b] i).eval p v) = ![a.eval p v,b.eval p v] := by
      funext i; fin_cases i <;> rfl
    rw [← hv]
    exact eval_substFml_general _ _ _ _ _
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ v) (ih₂ v)
  | all φ ih => exact forall_congr' (fun x => ih (Fin.snoc v x))

/-- Elementarity of the recoded reduct, not only preservation of atomic membership. -/
theorem recoded_elementary {M N C : Type} [L.Structure M] [L.Structure N]
    (e : M ↪ₑ[L] N) (r : Fml C 2) (p : C → M)
    {n : ℕ} (φ : Fml C n) (v : Fin n → M) :
    φ.eval (recRel r p) p v ↔ φ.eval (recRel r (e ∘ p)) (e ∘ p) (e ∘ v) :=
  (translateRec_eval r p φ v).symm.trans
    ((param_elementary e (translateRec r φ) p v).trans
      (translateRec_eval r (e ∘ p) φ (e ∘ v)))

namespace SFml
variable {I : Type} {s : I → I}

/-- Typed formulas are pure formulas with tier objects as parameters. -/
def boundedRec {C : Type} (B : I → C) : {n : ℕ} → {ρ : Fin n → I} →
    SFml s ρ → Fml C n
  | _,_,.bot => .bot
  | _,_,.eq i j _ => .equal (.var i) (.var j)
  | _,_,.mem i j _ => .mem (.var i) (.var j)
  | _,_,.imp φ ψ => .imp (boundedRec B φ) (boundedRec B ψ)
  | n,_,.all k φ => .all (.imp (.mem (.var (Fin.last n)) (.constant (B k))) (boundedRec B φ))

theorem boundedRec_eval {C N : Type} (R : N → N → Prop) (B : I → C) (p : C → N)
    {n : ℕ} {ρ : Fin n → I} (φ : SFml s ρ) (v : Fin n → N) :
    (boundedRec B φ).eval R p v ↔ sat R (p ∘ B) φ v := by
  induction φ with
  | bot => rfl
  | eq => rfl
  | mem => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v) (ihψ v)
  | all k φ ih =>
    simp only [boundedRec,Fml.eval,Atom.eval,sat,Fin.snoc_last,Function.comp_apply]
    exact forall_congr' fun x => imp_congr Iff.rfl (ih (Fin.snoc v x))

def compileRec {M : Type} (r : Fml M 2) (B : I → M)
    {n : ℕ} {ρ : Fin n → I} (φ : SFml s ρ) : L.BoundedFormula M n :=
  compileParam (translateRec r (boundedRec B φ))

theorem compileRec_eval {M N : Type} [L.Structure N] (r : Fml M 2) (B : I → M) (e : M → N)
    {n : ℕ} {ρ : Fin n → I} (φ : SFml s ρ) (v : Fin n → N) :
    (compileRec r B φ).Realize e v ↔ sat (recRel r e) (e ∘ B) φ v :=
  (compileParam_eval _ e v).trans
    ((translateRec_eval r e _ v).trans (boundedRec_eval _ B e φ v))

theorem recoded_typed_transport {M N : Type} [L.Structure M] [L.Structure N]
    (e : M ↪ₑ[L] N) (r : Fml M 2) (B : I → M)
    {n : ℕ} {ρ : Fin n → I} (φ : SFml s ρ) (v : Fin n → M) :
    sat (recRel r id) B φ v ↔ sat (recRel r e) (e ∘ B) φ (e ∘ v) := by
  have h := e.map_boundedFormula (compileRec r B φ) id v
  rw [compileRec_eval,compileRec_eval] at h
  exact h.symm

end SFml

open Untagged in
theorem recoding_definable {M : Type} [L.Structure M] [Nonempty M]
    (K : ZFKit (ExactFO.rel (C := Empty) M)) :
    ∃ r : Fml M 2, ∀ x y, recRel r id x y ↔ RealEmpty.R K x y := by
  obtain ⟨r,hr⟩ := RealEmpty.def_R K
  exact ⟨r,fun x y => hr ![x,y]⟩

end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.recoded_elementary
#print axioms StrictHomogeneity.InternalModelTheory.SFml.recoded_typed_transport
#print axioms StrictHomogeneity.InternalModelTheory.recoding_definable
