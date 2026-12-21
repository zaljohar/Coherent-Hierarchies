import StrictHomogeneity.InternalIndexTransport
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language Filter

/-- Countable finite satisfiability of one-variable types, with arbitrary
parameters. The formula sequence need not be an internal object. -/
def CountablySaturated (L : Language.{0,0}) (M : Type) [L.Structure M] : Prop :=
  ∀ φ : ℕ → L.Formula (M ⊕ Unit),
    (∀ n : ℕ, ∃ x : M, ∀ i < n, (φ i).Realize (Sum.elim id (fun _ => x))) →
    ∃ x : M, ∀ i, (φ i).Realize (Sum.elim id (fun _ => x))

/-- The nonprincipal natural-index ultrapower realizes every countable
finitely satisfiable type. The witness at coordinate k satisfies the
largest possible initial fragment of length at most k. -/
theorem ultrapower_countablySaturated {L : Language.{0,0}} {M : Type}
    [L.Structure M] [Nonempty M] :
    let u := Ultrafilter.of (Filter.atTop : Filter ℕ)
    let N := (u : Filter ℕ).Product (fun _ => M)
    letI : L.Structure N := Ultraproduct.structure
    CountablySaturated L N := by
  classical
  dsimp only
  let u := Ultrafilter.of (Filter.atTop : Filter ℕ)
  let N := (u : Filter ℕ).Product (fun _ => M)
  letI : L.Structure N := Ultraproduct.structure
  change CountablySaturated L N
  intro φ hfin
  have hrep : ∀ x : N, ∃ f : ℕ → M, (f : N) = x := by
    intro x
    induction x using Quotient.inductionOn with
    | _ f => exact ⟨f,rfl⟩
  let rep (x : N) : ℕ → M := Classical.choose (hrep x)
  have hrep' (x : N) : (rep x : N) = x := Classical.choose_spec (hrep x)
  let V (w : ℕ → M) : N ⊕ Unit → ℕ → M := Sum.elim rep (fun _ => w)
  have los (i : ℕ) (w : ℕ → M) :
      (φ i).Realize (Sum.elim id (fun _ => (w : N))) ↔
        ∀ᶠ k in u, (φ i).Realize (Sum.elim (fun x => rep x k) (fun _ => w k)) := by
    have hv : Sum.elim id (fun _ : Unit => (w : N)) = fun j => (V w j : N) := by
      funext j
      cases j with
      | inl x => exact (hrep' x).symm
      | inr x => rfl
    rw [hv,Ultraproduct.realize_formula_cast (u := u)]
    apply Filter.eventually_congr
    filter_upwards with k
    have he : (fun j => V w j k) = Sum.elim (fun x => rep x k) (fun _ => w k) := by
      funext j; cases j <;> rfl
    rw [he]
  let Good (k n : ℕ) : Prop := ∃ x : M, ∀ i < n,
    (φ i).Realize (Sum.elim (fun y => rep y k) (fun _ => x))
  have gzero (k : ℕ) : Good k 0 := ⟨Classical.arbitrary M,by simp⟩
  have gfin (n : ℕ) : ∀ᶠ k in u, Good k n := by
    obtain ⟨x,hx⟩ := hfin n
    have hall : ∀ i : Fin n, ∀ᶠ k in u,
        (φ i.val).Realize (Sum.elim (fun y => rep y k) (fun _ => rep x k)) := by
      intro i
      apply (los i.val (rep x)).1
      rw [hrep']
      exact hx i.val i.isLt
    have hh : ∀ᶠ k in u, ∀ i : Fin n,
        (φ i.val).Realize (Sum.elim (fun y => rep y k) (fun _ => rep x k)) :=
      Filter.eventually_all.2 hall
    filter_upwards [hh] with k hk
    exact ⟨rep x k,fun i hi => hk ⟨i,hi⟩⟩
  let choices (k : ℕ) := (Finset.range (k+1)).filter (Good k)
  have hnon (k : ℕ) : (choices k).Nonempty := ⟨0,by simp [choices,gzero]⟩
  let cut (k : ℕ) := (choices k).max' (hnon k)
  have hcut (k : ℕ) : cut k ∈ choices k := Finset.max'_mem _ _
  have hgood (k : ℕ) : Good k (cut k) := (Finset.mem_filter.1 (hcut k)).2
  let w (k : ℕ) : M := Classical.choose (hgood k)
  refine ⟨(w : N),fun i => (los i w).2 ?_⟩
  have htail : ∀ᶠ k in u, i+1 ≤ k :=
    Filter.Eventually.filter_mono (Ultrafilter.of_le _) (eventually_atTop.2 ⟨i+1,fun _ h => h⟩)
  filter_upwards [gfin (i+1),htail] with k hk ht
  have hmem : i+1 ∈ choices k := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ht),hk⟩
  have hle : i+1 ≤ cut k := Finset.le_max' _ _ hmem
  exact Classical.choose_spec (hgood k) i (Nat.lt_of_succ_le hle)

end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.ultrapower_countablySaturated
