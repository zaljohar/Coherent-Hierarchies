import StrictHomogeneity.InternalComponentAmbiguity
import Mathlib.ModelTheory.DirectLimit

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language

variable {L : Language.{0,0}} (G : ℕ → Type) [∀ i, L.Structure (G i)]
variable (e : ∀ i j : ℕ, i ≤ j → G i ↪ₑ[L] G j)
variable [DirectedSystem G (fun i j h => (e i j h).toEmbedding)]

abbrev chainMap (i j : ℕ) (h : i ≤ j) := (e i j h).toEmbedding

/-- Direct-limit embeddings of an elementary directed chain are elementary.
The proof includes the witness step for new limit elements. -/
theorem limit_bounded {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∀ i (v : Fin n → G i),
      φ.Realize default (DirectLimit.of L ℕ G (chainMap G e) i ∘ v) ↔
      φ.Realize default v := by
  induction φ with
  | falsum => intros; rfl
  | equal t u =>
    intro i v
    let f := DirectLimit.of L ℕ G (chainMap G e) i
    have hv : Sum.elim (default : Empty → Language.DirectLimit G (chainMap G e)) (f ∘ v) =
      f ∘ Sum.elim (default : Empty → G i) v := by
      funext x; cases x with | inl x => exact x.elim | inr x => rfl
    change t.realize (Sum.elim default (f ∘ v)) = u.realize (Sum.elim default (f ∘ v)) ↔ _
    rw [hv,HomClass.realize_term,HomClass.realize_term]
    exact f.injective.eq_iff
  | rel r t =>
    intro i v
    let f := DirectLimit.of L ℕ G (chainMap G e) i
    have hv : Sum.elim (default : Empty → Language.DirectLimit G (chainMap G e)) (f ∘ v) =
      f ∘ Sum.elim (default : Empty → G i) v := by
      funext x; cases x with | inl x => exact x.elim | inr x => rfl
    change Structure.RelMap r (fun z => (t z).realize (Sum.elim default (f ∘ v))) ↔ _
    rw [hv]
    simp only [HomClass.realize_term]
    exact f.map_rel r _
  | imp p q hp hq => intro i v; exact imp_congr (hp i v) (hq i v)
  | @all n p ih =>
    intro i v
    let f := DirectLimit.of L ℕ G (chainMap G e) i
    simp only [BoundedFormula.Realize]
    constructor
    · intro h x
      have hh := h (f x)
      rw [← Fin.comp_snoc] at hh
      exact (ih i _).1 hh
    · intro h z
      obtain ⟨j,x,hx⟩ := DirectLimit.exists_of z
      let k := max i j
      let ei := e i k (le_max_left _ _)
      let ej := e j k (le_max_right _ _)
      let fk := DirectLimit.of L ℕ G (chainMap G e) k
      have hva : f ∘ v = fk ∘ ei ∘ v := by
        funext t
        exact (DirectLimit.of_f (f := chainMap G e) (hij := le_max_left i j) (x := v t)).symm
      have hza : z = fk (ej x) := hx.symm.trans (DirectLimit.of_f (f := chainMap G e) (hij := le_max_right i j)).symm
      rw [hva,hza,← Fin.comp_snoc]
      apply (ih k _).2
      have hh := (ei.map_boundedFormula (.all p) (default : Empty → G i) v).2 h
      simpa only [Unique.eq_default (⇑ei ∘ (default : Empty → G i))] using hh (ej x)

/-- Bundled elementary limit embedding. -/
noncomputable def limitElementary (i : ℕ) : G i ↪ₑ[L] Language.DirectLimit G (chainMap G e) :=
  ⟨DirectLimit.of L ℕ G (chainMap G e) i,fun n φ v => by
    rw [← Formula.realize_relabel_sumInr φ,← Formula.realize_relabel_sumInr φ]
    exact limit_bounded G e _ i v⟩

end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.limitElementary
