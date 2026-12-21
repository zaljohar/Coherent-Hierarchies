import StrictHomogeneity.InternalBoffaMonster

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language Cardinal

/-- The elementary hull language names the actual hierarchy graphs as sets
and their evaluations as auxiliary functions. The final external F is not
part of this language. -/
inductive HullFn : ℕ → Type
  | c : Fin 4 → HullFn 0
  | u : Fin 3 → HullFn 1
  | b : Fin 2 → HullFn 2

def HullLang : Language where
  Functions := HullFn
  Relations := RelationSymbol

theorem hullLang_countable : HullLang.card ≤ ℵ₀ := by
  apply mk_le_aleph0_iff.2
  change Countable ((Σ l, HullFn l) ⊕ (Σ l, RelationSymbol l))
  haveI : Countable (Σ l, HullFn l) := by
    let f : Fin 4 ⊕ (Fin 3 ⊕ Fin 2) → Σ l, HullFn l
      | .inl i => ⟨0,.c i⟩
      | .inr (.inl i) => ⟨1,.u i⟩
      | .inr (.inr i) => ⟨2,.b i⟩
    apply Function.Surjective.countable (f := f)
    rintro ⟨n,x⟩
    cases x with
    | c i => exact ⟨.inl i,rfl⟩
    | u i => exact ⟨.inr (.inl i),rfl⟩
    | b i => exact ⟨.inr (.inr i),rfl⟩
  haveI : Subsingleton (Σ l, RelationSymbol l) := ⟨by
    rintro ⟨n,x⟩ ⟨m,y⟩; cases x; cases y; rfl⟩
  infer_instance

def hullStructure {M : Type} (R : M → M → Prop) (C : Fin 4 → M)
    (U : Fin 3 → M → M) (D : Fin 2 → M → M → M) : HullLang.Structure M where
  funMap f v := match f with
    | .c i => C i
    | .u i => U i (v 0)
    | .b i => D i (v 0) (v 1)
  RelMap r v := match r with | .membership => R (v 0) (v 1)

def hullRel (M : Type) [HullLang.Structure M] (x y : M) :=
  Structure.RelMap (L := HullLang) RelationSymbol.membership ![x,y]

/-- Pure membership formula compiler in the hull language. -/
def hullAtom {C : Type} {n : ℕ} : Atom C n → HullLang.Term (C ⊕ Fin n)
  | .var i => .var (.inr i)
  | .constant c => .var (.inl c)

def hullCompile {C : Type} : {n : ℕ} → Fml C n → HullLang.BoundedFormula C n
  | _,.bot => .falsum
  | _,.equal a b => .equal (hullAtom a) (hullAtom b)
  | _,.mem a b => .rel RelationSymbol.membership ![hullAtom a,hullAtom b]
  | _,.imp p q => .imp (hullCompile p) (hullCompile q)
  | _,.all p => .all (hullCompile p)

@[simp] theorem hullAtom_eval {C M : Type} [HullLang.Structure M] {n : ℕ}
    (a : Atom C n) (p : C → M) (v : Fin n → M) :
    (hullAtom a).realize (Sum.elim p v) = a.eval p v := by cases a <;> rfl

theorem hullCompile_eval {C M : Type} [HullLang.Structure M] {n : ℕ}
    (φ : Fml C n) (p : C → M) (v : Fin n → M) :
    (hullCompile φ).Realize p v ↔ φ.eval (hullRel M) p v := by
  induction φ with
  | bot => rfl
  | equal a b => simp [hullCompile,BoundedFormula.Realize,Fml.eval]
  | mem a b =>
    change Structure.RelMap (L := HullLang) (M := M) RelationSymbol.membership _ ↔ _
    have he : (fun j => (![hullAtom a,hullAtom b] j).realize (Sum.elim p v)) =
        ![a.eval p v,b.eval p v] := by funext j; fin_cases j <;> simp
    rw [he]; rfl
  | imp p q hp hq => exact imp_congr (hp v) (hq v)
  | all p hp => exact forall_congr' (fun x => hp (Fin.snoc v x))

theorem hull_pure_elementary {M : Type} [HullLang.Structure M]
    (H : HullLang.ElementarySubstructure M) {C : Type} {n : ℕ} (φ : Fml C n)
    (p : C → H) (v : Fin n → H) :
    φ.eval (hullRel H) p v ↔ φ.eval (hullRel M) (H.subtype ∘ p) (H.subtype ∘ v) := by
  have h := H.subtype.map_boundedFormula (hullCompile φ) p v
  rw [hullCompile_eval,hullCompile_eval] at h
  exact h.symm

variable {M : Type} (R : M → M → Prop) (C : Fin 4 → M)
    (U : Fin 3 → M → M) (D : Fin 2 → M → M → M)

theorem hull_constant : letI : HullLang.Structure M := hullStructure R C U D
    ∀ (H : HullLang.ElementarySubstructure M) (i : Fin 4), C i ∈ H := by
  letI : HullLang.Structure M := hullStructure R C U D
  intro H i
  exact H.toSubstructure.fun_mem (.c i) Fin.elim0 (fun j => j.elim0)

theorem hull_unary : letI : HullLang.Structure M := hullStructure R C U D
    ∀ (H : HullLang.ElementarySubstructure M) (i : Fin 3) (x : M), x ∈ H → U i x ∈ H := by
  letI : HullLang.Structure M := hullStructure R C U D
  intro H i x hx
  exact H.toSubstructure.fun_mem (.u i) ![x] (fun j => by fin_cases j; exact hx)

theorem hull_binary : letI : HullLang.Structure M := hullStructure R C U D
    ∀ (H : HullLang.ElementarySubstructure M) (i : Fin 2) (x y : M), x ∈ H → y ∈ H → D i x y ∈ H := by
  letI : HullLang.Structure M := hullStructure R C U D
  intro H i x y hx hy
  exact H.toSubstructure.fun_mem (.b i) ![x,y] (fun j => by fin_cases j <;> assumption)

end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.hull_pure_elementary
