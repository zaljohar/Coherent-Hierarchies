import StrictHomogeneity.InternalGlobalConstruction

namespace StrictHomogeneity.RealEmpty
open FirstOrder Language DefinableMaps CoherentTagged Untagged Marked InternalModelTheory
open InternalModelTheory.MonsterState
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E) (a : M)
variable (Q : letI := hierarchyStructure K a
  Covered (A := HullLang) (R := R K) (B := PInternal K a) (s := S K) (iv K))
variable [InternalModelTheory.L.Structure M]

theorem final_pure {C : Type} {n : ℕ} (φ : Fml C n)
    (p : C → FinalHull K a Q) (v : Fin n → FinalHull K a Q) :
    φ.eval (finalR K a Q) p v ↔ φ.eval (R K) (Subtype.val ∘ p) (Subtype.val ∘ v) := by
  letI := hierarchyStructure K a
  exact hull_pure_elementary Q.hull φ p v

theorem final_nonempty (x : FinalHull K a Q) :
    (∃ y, finalR K a Q y x) ↔ ∃ y, R K y x.val := by
  let φ : Fml Empty 1 := .ex (.mem (.var 1) (.var 0))
  have h := final_pure K a Q φ Empty.elim ![x]
  simpa [φ,Fml.eval_ex,Fml.eval,Atom.eval,Function.comp_def,Fin.snoc] using h

theorem final_subset (x y : FinalHull K a Q) :
    (∀ z, finalR K a Q z x → finalR K a Q z y) ↔ ∀ z, R K z x.val → R K z y.val := by
  let φ : Fml Empty 2 := .all (.imp (.mem (.var 2) (.var 0)) (.mem (.var 2) (.var 1)))
  have h := final_pure K a Q φ Empty.elim ![x,y]
  simpa [φ,Fml.eval,Atom.eval,Function.comp_def,Fin.snoc] using h

theorem final_power (i : FinalIdx K a Q) (x : FinalHull K a Q) :
    finalR K a Q x (finalP K a Q (finalS K a Q i)) ↔
      ((∃ y, finalR K a Q y x) ∧ (∀ z, finalR K a Q z x → finalR K a Q z (finalP K a Q i))) ∨
        x = finalE K a Q i := by
  rw [final_nonempty,final_subset]
  exact (internal_tier K a i.val x.val).trans (or_congr Iff.rfl
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)

theorem final_empty (i : FinalIdx K a Q) (x : FinalHull K a Q) : ¬ finalR K a Q x (finalE K a Q i) :=
  emptyAt_empty K i.val.property x.val

theorem final_level_unique {i j : FinalIdx K a Q} {x : FinalHull K a Q}
    (hi : finalR K a Q x (finalP K a Q i)) (hj : finalR K a Q x (finalP K a Q j)) : i = j :=
  Subtype.ext (internal_unique_level K a hi hj)

noncomputable def finalF (x : FinalHull K a Q) : FinalHull K a Q := by
  classical
  exact if hx : ∃ i : FinalIdx K a Q, finalR K a Q x (finalP K a Q i) then
    (finalStep K a Q (Classical.choose hx) ⟨x,Classical.choose_spec hx⟩).val
  else x

theorem finalF_step (i : FinalIdx K a Q) (x : FinalLevel K a Q i) :
    finalF K a Q x.val = (finalStep K a Q i x).val := by
  classical
  unfold finalF
  let hx : ∃ j : FinalIdx K a Q, finalR K a Q x.val (finalP K a Q j) := ⟨i,x.property⟩
  rw [dif_pos hx]
  have he := final_level_unique K a Q (Classical.choose_spec hx) x.property
  have aux (j : FinalIdx K a Q) (hj : finalR K a Q x.val (finalP K a Q j)) (h : j = i) :
      (finalStep K a Q j ⟨x.val,hj⟩).val = (finalStep K a Q i x).val := by subst j; rfl
  exact aux _ _ he

theorem finalF_outside (x : FinalHull K a Q) (hx : ¬ ∃ i, finalR K a Q x (finalP K a Q i)) :
    finalF K a Q x = x := by
  classical
  simp [finalF,hx]

theorem finalF_range (i : FinalIdx K a Q) (x : FinalHull K a Q) (hx : finalR K a Q x (finalP K a Q i)) :
    finalR K a Q (finalF K a Q x) (finalP K a Q (finalS K a Q i)) := by
  rw [finalF_step K a Q i ⟨x,hx⟩]
  exact (finalStep K a Q i ⟨x,hx⟩).property

theorem finalF_injective (i : FinalIdx K a Q) (x y : FinalHull K a Q)
    (hx : finalR K a Q x (finalP K a Q i)) (hy : finalR K a Q y (finalP K a Q i))
    (he : finalF K a Q x = finalF K a Q y) : x = y := by
  rw [finalF_step K a Q i ⟨x,hx⟩,finalF_step K a Q i ⟨y,hy⟩] at he
  exact congrArg Subtype.val ((finalStep K a Q i).injective (Subtype.ext he))

theorem finalF_surjective (i : FinalIdx K a Q) (y : FinalHull K a Q)
    (hy : finalR K a Q y (finalP K a Q (finalS K a Q i))) :
    ∃ x, finalR K a Q x (finalP K a Q i) ∧ finalF K a Q x = y := by
  obtain ⟨x,hx⟩ := (finalStep K a Q i).surjective ⟨y,hy⟩
  exact ⟨x.val,x.property,(finalF_step K a Q i x).trans (congrArg Subtype.val hx)⟩

theorem final_sub (i : FinalIdx K a Q) (y : FinalHull K a Q)
    (hy : finalR K a Q y (finalP K a Q (finalS K a Q i))) :
    ∀ x, finalR K a Q x y → finalR K a Q x (finalP K a Q i) := by
  rcases (final_power K a Q i y).1 hy with ⟨_,h⟩|rfl
  · exact h
  · exact fun x hx => False.elim (final_empty K a Q i x hx)

theorem finalF_coherence (i : FinalIdx K a Q) (y : FinalHull K a Q)
    (hy : finalR K a Q y (finalP K a Q (finalS K a Q i))) (u : FinalHull K a Q) :
    finalR K a Q u (finalF K a Q y) ↔ ∃ x, finalR K a Q x y ∧ finalF K a Q x = u := by
  rw [finalF_step K a Q (finalS K a Q i) ⟨y,hy⟩]
  let Y := finalStep K a Q (finalS K a Q i) ⟨y,hy⟩
  constructor
  · intro hu
    have hut := final_sub K a Q (finalS K a Q i) Y.val Y.property u hu
    obtain ⟨x,hx⟩ := (finalStep K a Q i).surjective ⟨u,hut⟩
    refine ⟨x.val,(finalStep_coherent K a Q i x ⟨y,hy⟩).1 ?_,
      (finalF_step K a Q i x).trans (congrArg Subtype.val hx)⟩
    rw [hx]
    exact hu
  · rintro ⟨x,hx,he⟩
    have hxt := final_sub K a Q i y hy x hx
    rw [finalF_step K a Q i ⟨x,hxt⟩] at he
    rw [← he]
    exact (finalStep_coherent K a Q i ⟨x,hxt⟩ ⟨y,hy⟩).2 hx

theorem finalF_empty (i : FinalIdx K a Q) : finalF K a Q (finalE K a Q i) = finalE K a Q (finalS K a Q i) := by
  have hm := (final_power K a Q i _).2 (Or.inr rfl)
  have hr := finalF_range K a Q (finalS K a Q i) _ hm
  rcases (final_power K a Q (finalS K a Q i) _).1 hr with ⟨⟨x,hx⟩,_⟩|he
  · obtain ⟨z,hz,_⟩ := (finalF_coherence K a Q i _ hm x).1 hx
    exact False.elim (final_empty K a Q i z hz)
  · exact he

theorem final_ext (x y : FinalHull K a Q) (hx : ∃ z, finalR K a Q z x)
    (he : ∀ z, finalR K a Q z x ↔ finalR K a Q z y) : x = y := by
  apply Subtype.ext
  apply r_ext K _ _ ((final_nonempty K a Q x).1 hx)
  intro z
  have h₁ := (final_subset K a Q x y).1 (fun z hz => (he z).1 hz)
  have h₂ := (final_subset K a Q y x).1 (fun z hz => (he z).2 hz)
  exact ⟨h₁ z,h₂ z⟩

theorem finalF_tier (i : FinalIdx K a Q) : finalF K a Q (finalP K a Q i) = finalP K a Q (finalS K a Q i) := by
  have hm := (final_power K a Q i _).2 (Or.inr rfl)
  obtain ⟨x,hx,_⟩ := finalF_surjective K a Q i _ hm
  have hp : finalR K a Q (finalP K a Q i) (finalP K a Q (finalS K a Q i)) :=
    (final_power K a Q i _).2 (Or.inl ⟨⟨x,hx⟩,fun _ h => h⟩)
  apply final_ext K a Q
  refine ⟨finalF K a Q x,(finalF_coherence K a Q i _ hp _).2 ⟨x,hx,rfl⟩⟩
  intro u
  exact (finalF_coherence K a Q i _ hp u).trans
    ⟨fun ⟨v,hv,he⟩ => he ▸ finalF_range K a Q i v hv,finalF_surjective K a Q i u⟩

end StrictHomogeneity.RealEmpty

#print axioms StrictHomogeneity.RealEmpty.finalF_coherence
#print axioms StrictHomogeneity.RealEmpty.finalF_empty
#print axioms StrictHomogeneity.RealEmpty.finalF_tier
