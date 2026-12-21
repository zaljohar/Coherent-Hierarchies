import StrictHomogeneity.InternalPartialUnion

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language Untagged CoherentTagged
open SourceComponents

/-- Actual one-point back-and-forth move on an internal successor component
of a source Boffa model. The starting index may be nonstandard. -/
theorem first_component_move {M : Type} [Nonempty M] [Countable M]
    [SFml.L.Structure M] (K : ZFKit (ExactFO.rel (C := Empty) M))
    (j : M ≃ M) (hj : ∀ x y, ExactFO.rel (C := Empty) M (j x) (j y) ↔
      ExactFO.rel (C := Empty) M x y)
    (a : M) (ha : DefinableMaps.Equinumerous K.pair (j a) (Marked.full K a))
    (i : RealEmpty.Idx K) (k : Comp K i) (x : M)
    (hx : ExactFO.rel (C := Empty) M x (K.natDomain.powAt a k.val)) :
    ∃ (N : Type) (_ : SFml.L.Structure N) (_ : Countable N) (e : M ↪ₑ[SFml.L] N) (y : N),
      ExactFO.rel (C := Empty) N y (e (K.natDomain.powAt a (S K k.val))) ∧
      ∀ φ : SFml (compS K i) (Fin.snoc (Fin.elim0 : Fin 0 → Comp K i) k),
      SFml.sat (ExactFO.rel (C := Empty) M) (fun n => K.natDomain.powAt a n.val) φ (Fin.snoc Fin.elim0 x) ↔
      SFml.sat (ExactFO.rel (C := Empty) N) (fun n => e (K.natDomain.powAt a (S K n.val))) φ (Fin.snoc Fin.elim0 y) := by
  let B : Comp K i → M := fun n => K.natDomain.powAt a n.val
  let C : Comp K i → M := fun n => K.natDomain.powAt a (S K n.val)
  obtain ⟨N,hN,hc,e,y,hy,hφ⟩ := extend_tuple_countable B C
    (Fin.elim0 : Fin 0 → M) Fin.elim0 (full_component_ambiguity K j hj a ha i) k x hx
  letI := hN
  refine ⟨N,hN,hc,e,y,hy,fun φ => ?_⟩
  have he : (e ∘ (Fin.elim0 : Fin 0 → M)) = (Fin.elim0 : Fin 0 → N) := Subsingleton.elim _ _
  rw [he] at hφ
  exact hφ φ

end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.first_component_move
