import StrictHomogeneity.InternalHierarchyHull

namespace StrictHomogeneity.RealEmpty
open FirstOrder Language DefinableMaps CoherentTagged Untagged Marked InternalModelTheory
open InternalModelTheory.MonsterState
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E) (a : M)

noncomputable def hullPGraph : M := Classical.choose (internal_p_graph K a)
noncomputable def hullEGraph : M := Classical.choose (internal_e_graph K)
noncomputable def hullC : Fin 4 → M := ![K.zero,g K (w K),hullPGraph K a,hullEGraph K]
noncomputable def hullU : Fin 3 → M → M := by
  classical
  exact ![K.succ,
  fun x => if h : E x (w K) then PInternal K a ⟨x,h⟩ else K.zero,emptyAt K]
noncomputable def hullD : Fin 2 → M → M → M := ![rPair K,rOrdered K]
noncomputable def hierarchyStructure : HullLang.Structure M :=
  hullStructure (R K) (hullC K a) (hullU K a) (hullD K)

abbrev iv : Idx K ↪ M := ⟨Subtype.val,Subtype.val_injective⟩

/-- An actual covered graph in an elementary hull of the recoded hierarchy. -/
theorem global_covered [InternalModelTheory.L.Structure M] (he : E = ExactFO.rel (C := Empty) M)
    (hsat : CountablySaturated InternalModelTheory.L M) (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (ha : Equinumerous K.pair (j a) (full K a)) :
    letI : HullLang.Structure M := hierarchyStructure K a
    Nonempty (Covered (A := HullLang) (R := R K) (B := PInternal K a) (s := S K) (iv K)) := by
  classical
  subst E
  letI : HullLang.Structure M := hierarchyStructure K a
  obtain ⟨r,hr⟩ := recoding_definable K
  have hR : recRel r id = R K := funext fun x => funext fun y => propext (hr x y)
  have moves : MoveLaws (s := S K) (hs := SourceComponents.S_inj K)
      (R := R K) (B := PInternal K a) := by
    rw [← hR]
    exact moveLaws_of_saturation r hsat
  obtain ⟨H,hH,_⟩ := countable_hull (M := M) hullLang_countable (fun _ : Unit => K.zero)
  let start := initial (A := HullLang) (hs := SourceComponents.S_inj K)
    (R := R K) (B := PInternal K a) (SourceComponents.S_iterate_inj K)
    (recoded_window_ambiguity K a j hj ha) H hH
  exact ⟨cover moves (iv K) hullLang_countable start⟩

variable [InternalModelTheory.L.Structure M]
variable (Q : letI := hierarchyStructure K a
  Covered (A := HullLang) (R := R K) (B := PInternal K a) (s := S K) (iv K))

noncomputable abbrev FinalHull : Type := letI := hierarchyStructure K a; Q.hull
abbrev FinalIdx := {i : Idx K // i.val ∈ (letI := hierarchyStructure K a; Q.hull)}

theorem final_succ_closed (i : FinalIdx K a Q) :
    (S K i.val).val ∈ (letI := hierarchyStructure K a; Q.hull) := by
  letI := hierarchyStructure K a
  exact hull_unary (R K) (hullC K a) (hullU K a) (hullD K) Q.hull 0 i.val.val i.property

noncomputable def finalS (i : FinalIdx K a Q) : FinalIdx K a Q := ⟨S K i.val,final_succ_closed K a Q i⟩

theorem final_tier_mem (i : FinalIdx K a Q) : PInternal K a i.val ∈ (letI := hierarchyStructure K a; Q.hull) := by
  classical
  letI := hierarchyStructure K a
  have h := hull_unary (R K) (hullC K a) (hullU K a) (hullD K) Q.hull 1 i.val.val i.property
  simpa [hullU,i.val.property] using h

theorem final_empty_mem (i : FinalIdx K a Q) : emptyAt K i.val.val ∈ (letI := hierarchyStructure K a; Q.hull) := by
  letI := hierarchyStructure K a
  exact hull_unary (R K) (hullC K a) (hullU K a) (hullD K) Q.hull 2 i.val.val i.property

noncomputable def finalP (i : FinalIdx K a Q) : FinalHull K a Q :=
  ⟨PInternal K a i.val,final_tier_mem K a Q i⟩
noncomputable def finalE (i : FinalIdx K a Q) : FinalHull K a Q :=
  ⟨emptyAt K i.val.val,final_empty_mem K a Q i⟩

def finalR (x y : FinalHull K a Q) := R K x.val y.val

abbrev FinalLevel (i : FinalIdx K a Q) := {x : FinalHull K a Q // finalR K a Q x (finalP K a Q i)}

noncomputable def finalStep (i : FinalIdx K a Q) :
    FinalLevel K a Q i ≃ FinalLevel K a Q (finalS K a Q i) := by
  classical
  letI := hierarchyStructure K a
  let h (x : FinalLevel K a Q i) := Q.domain i.val i.property x.val.val x.val.property x.property
  let f (x : FinalLevel K a Q i) : FinalLevel K a Q (finalS K a Q i) :=
    ⟨⟨Classical.choose (h x),(Q.within _ _ _ (Classical.choose_spec (h x))).2⟩,
      (Q.typed _ _ _ (Classical.choose_spec (h x))).2⟩
  have hf (x : FinalLevel K a Q i) : Q.p i.val x.val.val (f x).val.val :=
    Classical.choose_spec (h x)
  apply Equiv.ofBijective f
  constructor
  · intro x z he
    apply Subtype.ext
    apply Subtype.ext
    exact Q.injective _ _ _ _ (he ▸ hf x) (hf z)
  · intro y
    obtain ⟨x,hx⟩ := Q.range i.val i.property y.val.val y.val.property y.property
    let X : FinalLevel K a Q i := ⟨⟨x,(Q.within _ _ _ hx).1⟩,(Q.typed _ _ _ hx).1⟩
    exact ⟨X,Subtype.ext (Subtype.ext (Q.functional _ _ _ _ (hf X) hx))⟩

theorem finalStep_graph (i : FinalIdx K a Q) (x : FinalLevel K a Q i) :
    letI := hierarchyStructure K a
    Q.p i.val x.val.val ((finalStep K a Q i x).val.val) := by
  letI := hierarchyStructure K a
  change Q.p i.val x.val.val (Classical.choose (Q.domain i.val i.property x.val.val x.val.property x.property))
  exact Classical.choose_spec (Q.domain i.val i.property x.val.val x.val.property x.property)

theorem finalStep_coherent (i : FinalIdx K a Q) (x : FinalLevel K a Q i)
    (y : FinalLevel K a Q (finalS K a Q i)) :
    finalR K a Q (finalStep K a Q i x).val (finalStep K a Q (finalS K a Q i) y).val ↔
      finalR K a Q x.val y.val := by
  letI := hierarchyStructure K a
  exact Q.coherent _ _ _ _ _ (finalStep_graph K a Q i x) (finalStep_graph K a Q (finalS K a Q i) y)

end StrictHomogeneity.RealEmpty

#print axioms StrictHomogeneity.RealEmpty.global_covered
#print axioms StrictHomogeneity.RealEmpty.finalStep
#print axioms StrictHomogeneity.RealEmpty.finalStep_coherent
