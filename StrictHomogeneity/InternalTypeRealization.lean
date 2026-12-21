import StrictHomogeneity.InternalShiftGlue
import Mathlib.ModelTheory.Ultraproducts

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language Filter

/-- Simultaneous realization of an arbitrary finitely satisfiable family of
one-variable formulas with parameters in a fixed ambient structure.
The extension is elementary in the whole source language. -/
theorem realize_type {L : Language.{0,0}} {M I : Type} [L.Structure M] [Nonempty M]
    (φ : I → L.Formula (M ⊕ Unit))
    (hfin : ∀ s : Finset I, ∃ x : M, ∀ i ∈ s, (φ i).Realize (Sum.elim id (fun _ => x))) :
    ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N) (y : N),
      ∀ i, (φ i).Realize (Sum.elim e (fun _ => y)) := by
  classical
  let u := Ultrafilter.of (Filter.atTop : Filter (Finset I))
  let N := (u : Filter (Finset I)).Product (fun _ => M)
  letI : L.Structure N := Ultraproduct.structure
  let d : M → N := fun x => ((fun _ : Finset I => x) : N)
  let e : M ↪ₑ[L] N := ⟨d,by
    intro n ψ v
    change ψ.Realize (d ∘ v) ↔ ψ.Realize v
    exact (Ultraproduct.realize_formula_cast (u := u) ψ (fun i _ => v i)).trans
      (eventually_const)⟩
  let w : Finset I → M := fun s => Classical.choose (hfin s)
  refine ⟨N,inferInstance,e,(w : N),?_⟩
  intro i
  let v : M ⊕ Unit → Finset I → M := Sum.elim (fun m _ => m) (fun _ => w)
  have hv : (Sum.elim e (fun _ => (w : N))) = fun j => (v j : N) := by
    funext j; cases j <;> rfl
  rw [hv,Ultraproduct.realize_formula_cast (u := u)]
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  apply Filter.eventually_atTop.2
  refine ⟨{i},fun s hs => ?_⟩
  have hi := hs (Finset.mem_singleton_self i)
  have hw := Classical.choose_spec (hfin s) i hi
  convert hw using 1
  funext j
  cases j <;> rfl

end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.realize_type
