import StrictHomogeneity.InternalGlobalFunction

namespace StrictHomogeneity.RealEmpty
open FirstOrder Language DefinableMaps CoherentTagged Untagged Marked InternalModelTheory
open InternalModelTheory.MonsterState
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E) (a : M)
variable (Q : letI := hierarchyStructure K a
  Covered (A := HullLang) (R := R K) (B := PInternal K a) (s := S K) (iv K))
variable [InternalModelTheory.L.Structure M]

noncomputable def finalZero : FinalHull K a Q := by
  letI := hierarchyStructure K a
  exact ⟨K.zero,
  hull_constant (R K) (hullC K a) (hullU K a) (hullD K) Q.hull 0⟩
noncomputable def finalOmega : FinalHull K a Q := by
  letI := hierarchyStructure K a
  exact ⟨g K (w K),
  hull_constant (R K) (hullC K a) (hullU K a) (hullD K) Q.hull 1⟩
noncomputable def finalPGraph : FinalHull K a Q := by
  letI := hierarchyStructure K a
  exact ⟨hullPGraph K a,
  hull_constant (R K) (hullC K a) (hullU K a) (hullD K) Q.hull 2⟩
noncomputable def finalEGraph : FinalHull K a Q := by
  letI := hierarchyStructure K a
  exact ⟨hullEGraph K,
  hull_constant (R K) (hullC K a) (hullU K a) (hullD K) Q.hull 3⟩

noncomputable def finalZeroIdx : FinalIdx K a Q := ⟨K.natDomain.zeroN,(finalZero K a Q).property⟩

/-- The index domain is precisely the members of the internal omega-set
in the final recoded model. It is not the set of standard indices. -/
noncomputable def finalIndexEquiv : FinalIdx K a Q ≃ {i : FinalHull K a Q // finalR K a Q i (finalOmega K a Q)} where
  toFun i := ⟨⟨i.val.val,i.property⟩,(r_represent K _ _).2 i.val.property⟩
  invFun i := ⟨⟨i.val.val,(r_represent K _ _).1 i.property⟩,i.val.property⟩
  left_inv i := rfl
  right_inv i := rfl

theorem finalZero_empty (x : FinalHull K a Q) : ¬ finalR K a Q x (finalZero K a Q) := by
  intro h
  exact K.zero_spec x.val (h_zero K ▸ h)

theorem recoded_succ (i : Idx K) (x : M) :
    R K x (S K i).val ↔ R K x i.val ∨ x = i.val := by
  change E x (h K (K.succ i.val)) ↔ E x (h K i.val) ∨ x = i.val
  rw [h_fixed K (lower_noC K ((K.succ_mem _ _).2 (Or.inl (nat_in_L K i.property)))),
      h_fixed K (lower_noC K ((K.succ_mem _ _).2 (Or.inl (nat_in_L K (K.natDomain.succ_closed i.property)))))]
  exact K.succ_mem _ _

theorem finalSucc_spec (i : FinalIdx K a Q) :
    Successor (finalR K a Q) (finalIndexEquiv K a Q i).val
      (finalIndexEquiv K a Q (finalS K a Q i)).val := by
  intro x
  exact (recoded_succ K i.val x.val).trans (or_congr Iff.rfl
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)

def InductiveR {N : Type} (r : N → N → Prop) (z b : N) :=
  r z b ∧ ∀ x, r x b → ∃ y, r y b ∧ Successor r x y

theorem omega_least_recoded (b : M) (hb : InductiveR (R K) K.zero b) :
    ∀ i : Idx K, R K i.val b := by
  have hd := def_rel_apply (def_R K) (.var (0 : Fin 1)) (.constant b)
  intro i
  apply K.natDomain.induction (p := fun n => R K n b) hd hb.1 _ i.val i.property
  intro n hn ih
  obtain ⟨y,hy,hs⟩ := hb.2 n ih
  have he : (S K ⟨n,hn⟩).val = y := by
    apply r_ext K
    · exact ⟨n,(recoded_succ K ⟨n,hn⟩ n).2 (Or.inr rfl)⟩
    · intro x
      exact (recoded_succ K ⟨n,hn⟩ x).trans (hs x).symm
  change K.succ n = y at he
  exact he.symm ▸ hy

-- The bounded successor definition in the pure membership language.
def inductiveFormula (C : Type) : Fml C 2 :=
  let q : Fml C 5 := .iff' (.mem (.var 4) (.var 3))
    (.imp (.neg (.mem (.var 4) (.var 2))) (.equal (.var 4) (.var 2)))
  let r : Fml C 4 := .conj (.mem (.var 3) (.var 1)) (.all q)
  .conj (.mem (.var 0) (.var 1)) (.all (.imp (.mem (.var 2) (.var 1)) (.ex r)))

theorem inductiveFormula_eval {N C : Type} (R : N → N → Prop) (p : C → N) (z b : N) :
    (inductiveFormula C).eval R p ![z,b] ↔ InductiveR R z b := by
  classical
  simp [inductiveFormula,Fml.eval_conj,Fml.eval_ex,Fml.eval_iff',Fml.eval_neg,Fml.eval,Atom.eval,Fin.snoc,InductiveR,Successor,imp_iff_not_or]

theorem finalOmega_least (b : FinalHull K a Q)
    (hb : InductiveR (finalR K a Q) (finalZero K a Q) b) :
    ∀ x, finalR K a Q x (finalOmega K a Q) → finalR K a Q x b := by
  have h := final_pure K a Q (inductiveFormula Empty) Empty.elim ![finalZero K a Q,b]
  have hv : Subtype.val ∘ ![finalZero K a Q,b] = ![K.zero,b.val] := by funext j; fin_cases j <;> rfl
  rw [hv,inductiveFormula_eval,inductiveFormula_eval] at h
  intro x hx
  exact omega_least_recoded K b.val (h.1 hb) ⟨x.val,(r_represent K _ _).1 hx⟩

theorem finalOmega_inductive : InductiveR (finalR K a Q) (finalZero K a Q) (finalOmega K a Q) := by
  refine ⟨(finalIndexEquiv K a Q (finalZeroIdx K a Q)).property,?_⟩
  intro x hx
  let i := (finalIndexEquiv K a Q).symm ⟨x,hx⟩
  exact ⟨(finalIndexEquiv K a Q (finalS K a Q i)).val,
    (finalIndexEquiv K a Q (finalS K a Q i)).property,finalSucc_spec K a Q i⟩

noncomputable def finalPair (x y : FinalHull K a Q) : FinalHull K a Q := by
  letI := hierarchyStructure K a
  exact ⟨rPair K x.val y.val,hull_binary (R K) (hullC K a) (hullU K a) (hullD K)
    Q.hull 0 x.val y.val x.property y.property⟩
noncomputable def finalOrdered (x y : FinalHull K a Q) : FinalHull K a Q :=
  finalPair K a Q (finalPair K a Q x x) (finalPair K a Q x y)

theorem finalPair_spec (x y z : FinalHull K a Q) :
    finalR K a Q z (finalPair K a Q x y) ↔ z = x ∨ z = y := by
  exact (rPair_spec K x.val y.val z.val).trans
    (or_congr ⟨Subtype.ext,congrArg Subtype.val⟩ ⟨Subtype.ext,congrArg Subtype.val⟩)

theorem rOrdered_inj : Function.Injective (fun p : M × M => rOrdered K p.1 p.2) := by
  have hpair (x y : M) : rPair K x y = pair (r_pair K) x y := by
    apply r_ext K
    · exact ⟨x,(rPair_spec K x y x).2 (Or.inl rfl)⟩
    · intro z
      exact (rPair_spec K x y z).trans (pair_mem (r_pair K) x y z).symm
  have hord (x y : M) : rOrdered K x y = ordered (r_pair K) x y := by
    simp [rOrdered,hpair,ordered,sing]
  intro x y h
  apply ordered_injective (r_pair K)
  simpa only [hord] using h

/-- Recover both coordinates of a Kuratowski pair in the hull by elementarity
in the language with its auxiliary ordered-pair operation. -/
theorem final_ordered_coordinates (z : FinalHull K a Q) (x y : M)
    (he : rOrdered K x y = z.val) :
    x ∈ (letI := hierarchyStructure K a; Q.hull) ∧ y ∈ (letI := hierarchyStructure K a; Q.hull) := by
  letI := hierarchyStructure K a
  let φ : HullLang.BoundedFormula (FinalHull K a Q) 2 :=
    .equal (.func (.b 1) ![.var (.inr 0),.var (.inr 1)]) (.var (.inl z))
  have h : φ.ex.ex.Realize Q.hull.subtype Fin.elim0 := by
    apply BoundedFormula.realize_ex.2
    refine ⟨x,BoundedFormula.realize_ex.2 ⟨y,?_⟩⟩
    exact he
  have h' := (Q.hull.subtype.map_boundedFormula φ.ex.ex id Fin.elim0).1
    (by simpa only [Function.comp_id,show Q.hull.subtype ∘ (Fin.elim0 : Fin 0 → FinalHull K a Q) = Fin.elim0 from Subsingleton.elim _ _] using h)
  obtain ⟨u,hu⟩ := BoundedFormula.realize_ex.1 h'
  obtain ⟨v,hv⟩ := BoundedFormula.realize_ex.1 hu
  have hv' : rOrdered K u.val v.val = z.val := congrArg Subtype.val hv
  have hh : (u.val,v.val) = (x,y) := rOrdered_inj K (hv'.trans he.symm)
  have hx : u.val = x := congrArg Prod.fst hh
  have hy : v.val = y := congrArg Prod.snd hh
  exact ⟨hx ▸ u.property,hy ▸ v.property⟩

theorem finalPGraph_spec (z : FinalHull K a Q) :
    finalR K a Q z (finalPGraph K a Q) ↔
      ∃ i : FinalIdx K a Q, finalOrdered K a Q (finalIndexEquiv K a Q i).val (finalP K a Q i) = z := by
  have hg := Classical.choose_spec (internal_p_graph K a) z.val
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := hg.1 hz
    let I : FinalIdx K a Q := ⟨i,(final_ordered_coordinates K a Q z _ _ hi).1⟩
    exact ⟨I,Subtype.ext hi⟩
  · rintro ⟨i,hi⟩
    exact hg.2 ⟨i.val,congrArg Subtype.val hi⟩

theorem finalEGraph_spec (z : FinalHull K a Q) :
    finalR K a Q z (finalEGraph K a Q) ↔
      ∃ i : FinalIdx K a Q, finalOrdered K a Q (finalIndexEquiv K a Q (finalS K a Q i)).val (finalE K a Q i) = z := by
  have hg := Classical.choose_spec (internal_e_graph K) z.val
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := hg.1 hz
    have hsH := (final_ordered_coordinates K a Q z _ _ hi).1
    -- The predecessor of a natural in the elementary hull belongs to the hull,
    -- since the successor has exactly one such preimage.
    letI := hierarchyStructure K a
    let b : FinalHull K a Q := ⟨(S K i).val,hsH⟩
    let φ : HullLang.BoundedFormula (FinalHull K a Q) 1 :=
      .equal (.func (.u 0) ![.var (.inr 0)]) (.var (.inl b))
    have h : φ.ex.Realize Q.hull.subtype Fin.elim0 := BoundedFormula.realize_ex.2 ⟨i.val,rfl⟩
    have h' := (Q.hull.subtype.map_boundedFormula φ.ex id Fin.elim0).1
      (by simpa only [Function.comp_id,show Q.hull.subtype ∘ (Fin.elim0 : Fin 0 → FinalHull K a Q) = Fin.elim0 from Subsingleton.elim _ _] using h)
    obtain ⟨u,hu⟩ := BoundedFormula.realize_ex.1 h'
    have hu' : K.succ u.val = K.succ i.val := congrArg Subtype.val hu
    have hn := K.succ_injective hu'
    let I : FinalIdx K a Q := ⟨i,hn ▸ u.property⟩
    exact ⟨I,Subtype.ext hi⟩
  · rintro ⟨i,hi⟩
    exact hg.2 ⟨i.val,congrArg Subtype.val hi⟩

end StrictHomogeneity.RealEmpty

#print axioms StrictHomogeneity.RealEmpty.finalOmega_least
#print axioms StrictHomogeneity.RealEmpty.finalPGraph_spec
#print axioms StrictHomogeneity.RealEmpty.finalEGraph_spec
