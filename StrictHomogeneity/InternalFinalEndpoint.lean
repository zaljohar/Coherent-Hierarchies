import StrictHomogeneity.InternalFinalIndex

namespace StrictHomogeneity.RealEmpty
open FirstOrder Language DefinableMaps CoherentTagged Untagged Marked InternalModelTheory
open InternalModelTheory.MonsterState
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E) (a : M)
variable (Q : letI := hierarchyStructure K a
  Covered (A := HullLang) (R := R K) (B := PInternal K a) (s := S K) (iv K))
variable [InternalModelTheory.L.Structure M]

theorem final_ambient {φ : Fml Empty 0} (h : Exact.Ambient φ) :
    φ.eval (finalR K a Q) Empty.elim Fin.elim0 := by
  have hh := final_pure K a Q φ Empty.elim Fin.elim0
  apply hh.2
  have h₁ : Subtype.val ∘ (Empty.elim : Empty → FinalHull K a Q) = Empty.elim := Subsingleton.elim _ _
  have h₂ : Subtype.val ∘ (Fin.elim0 : Fin 0 → FinalHull K a Q) = Fin.elim0 := Subsingleton.elim _ _
  rw [h₁,h₂]
  exact Exact.ambient K h

noncomputable def finalStandard : ℕ → FinalIdx K a Q
  | 0 => finalZeroIdx K a Q
  | n+1 => finalS K a Q (finalStandard n)

theorem finalStandard_eq (n : ℕ) : (finalStandard K a Q n).val = standardIndex K n := by
  induction n with
  | zero => rfl
  | succ n ih => change S K (finalStandard K a Q n).val = S K (standardIndex K n); rw [ih]

noncomputable def finalNames : Exact.Name → FinalHull K a Q
  | .tier i => finalP K a Q (finalStandard K a Q i)
  | .emptyCode i => finalE K a Q (finalStandard K a Q i)

theorem final_realize_standard (σ : Exact.A 0) (hσ : Exact.Axiom σ) :
    letI := ExactFO.structureOn (finalR K a Q) (finalNames K a Q) (finalF K a Q)
    FinalHull K a Q ⊨ σ := by
  letI := ExactFO.structureOn (finalR K a Q) (finalNames K a Q) (finalF K a Q)
  have hrel : ExactFO.rel (C := Exact.Name) (FinalHull K a Q) = finalR K a Q := rfl
  have hname : ExactFO.name (FinalHull K a Q) = finalNames K a Q := rfl
  have hf : ExactFO.shift (C := Exact.Name) (FinalHull K a Q) = finalF K a Q := rfl
  open ExactFO Exact in
  cases hσ with
  | ambient ha => exact (eval_pure _).2 (final_ambient K a Q ha)
  | ext => simpa [ExactFO.sentence_eval,Exact.extAx,Exact.nonemptyFO,hrel,Fin.snoc] using final_ext K a Q
  | empty i =>
    simpa [ExactFO.sentence_eval,Exact.emptyAx,Exact.nonemptyFO,Exact.e,hrel,hname,finalNames,Fin.snoc] using
      final_empty K a Q (finalStandard K a Q i)
  | marker i =>
    simp [ExactFO.sentence_eval,Exact.markerAx,Exact.e,Exact.P,hrel,hname,finalNames,finalStandard]
    exact (final_power K a Q (finalStandard K a Q i) _).2 (Or.inr rfl)
  | distinct i j hij =>
    simp [ExactFO.sentence_eval,Exact.distinctAx,Exact.e,hname,finalNames]
    intro he
    have he' := congrArg Subtype.val he
    have h := emptyAt_inj K (finalStandard K a Q i).val.property he'
    rw [finalStandard_eq,finalStandard_eq] at h
    exact K.no_self _ (h ▸ standard_distinct K i j hij)
  | power i =>
    simpa [ExactFO.sentence_eval,Exact.powerAx,Exact.nonemptyFO,subFO,Exact.e,Exact.P,hrel,hname,finalNames,finalStandard,Fin.snoc] using
      final_power K a Q (finalStandard K a Q i)
  | disjoint i j hij =>
    have hd : ∀ x : FinalHull K a Q, finalR K a Q x (finalP K a Q (finalStandard K a Q i)) →
        ¬ finalR K a Q x (finalP K a Q (finalStandard K a Q j)) := by
      intro x hx hy
      have h := congrArg Subtype.val (final_level_unique K a Q hx hy)
      rw [finalStandard_eq,finalStandard_eq] at h
      exact K.no_self _ (h ▸ standard_distinct K i j hij)
    simpa [ExactFO.sentence_eval,Exact.disjointAx,Exact.P,hrel,hname,finalNames] using hd
  | range i =>
    simpa [ExactFO.sentence_eval,Exact.rangeAx,Exact.P,hrel,hname,finalNames,finalStandard,hf,Fin.snoc] using
      finalF_range K a Q (finalStandard K a Q i)
  | inject i =>
    simpa [ExactFO.sentence_eval,Exact.injectAx,Exact.P,hrel,hname,finalNames,hf,Fin.snoc] using
      finalF_injective K a Q (finalStandard K a Q i)
  | surject i =>
    simpa [ExactFO.sentence_eval,Exact.surjectAx,Exact.P,hrel,hname,finalNames,finalStandard,hf,Fin.snoc] using
      finalF_surjective K a Q (finalStandard K a Q i)
  | coherence i =>
    simpa [ExactFO.sentence_eval,Exact.coherenceAx,Exact.P,hrel,hname,finalNames,finalStandard,hf,Fin.snoc] using
      finalF_coherence K a Q (finalStandard K a Q i)

theorem final_interprets_NF : NFModel (fun x y : FinalLevel K a Q (finalZeroIdx K a Q) =>
    finalR K a Q x.val (finalF K a Q y.val)) := by
  letI := ExactFO.structureOn (finalR K a Q) (finalNames K a Q) (finalF K a Q)
  exact Exact.interpret_model (M := FinalHull K a Q) (final_realize_standard K a Q)

/-- Semantic presentation of the internally indexed theory. P and e
are auxiliary evaluation functions; e(i) denotes the empty object at the
successor of i. The actual sequence graphs are internal sets. -/
structure InternalHierarchy (N : Type) where
  mem : N → N → Prop
  zero : N
  omega : N
  succ : {i : N // mem i omega} → {i : N // mem i omega}
  P : {i : N // mem i omega} → N
  e : {i : N // mem i omega} → N
  pGraph : N
  eGraph : N
  pair : N → N → N
  F : N → N
  ambient : ∀ φ, Exact.Ambient φ → φ.eval mem Empty.elim Fin.elim0
  ext : ∀ x y, (∃ z, mem z x) → (∀ z, mem z x ↔ mem z y) → x = y
  zero_empty : ∀ x, ¬ mem x zero
  omega_inductive : InductiveR mem zero omega
  omega_least : ∀ b, InductiveR mem zero b → ∀ x, mem x omega → mem x b
  succ_spec : ∀ i, Successor mem i.val (succ i).val
  succ_inj : Function.Injective succ
  succ_nonzero : ∀ i, (succ i).val ≠ zero
  pred : ∀ i : {i : N // mem i omega}, i.val ≠ zero → ∃ j, succ j = i
  pair_spec : ∀ x y z, mem z (pair x y) ↔ z = x ∨ z = y
  pGraph_spec : ∀ z, mem z pGraph ↔ ∃ i, pair (pair i.val i.val) (pair i.val (P i)) = z
  eGraph_spec : ∀ z, mem z eGraph ↔ ∃ i, pair (pair (succ i).val (succ i).val) (pair (succ i).val (e i)) = z
  empty : ∀ i x, ¬ mem x (e i)
  empty_distinct : Function.Injective e
  disjoint : ∀ i j x, mem x (P i) → mem x (P j) → i = j
  power : ∀ i y, mem y (P (succ i)) ↔ ((∃ x, mem x y) ∧ (∀ x, mem x y → mem x (P i))) ∨ y = e i
  range : ∀ i x, mem x (P i) → mem (F x) (P (succ i))
  injective : ∀ i x y, mem x (P i) → mem y (P i) → F x = F y → x = y
  surjective : ∀ i y, mem y (P (succ i)) → ∃ x, mem x (P i) ∧ F x = y
  coherence : ∀ i y, mem y (P (succ i)) → ∀ u, mem u (F y) ↔ ∃ x, mem x y ∧ F x = u
  outside : ∀ x, (¬ ∃ i, mem x (P i)) → F x = x
  shift_tier : ∀ i, F (P i) = P (succ i)
  shift_empty : ∀ i, F (e i) = e (succ i)
  nf : NFModel (fun x y : {x // mem x (P ⟨zero,omega_inductive.1⟩)} => mem x.val (F y.val))

/-- Predecessor closure of the final hull uses the elementary successor
function, not external standard induction. -/
theorem final_pred_mem (i : Idx K) (hi : (S K i).val ∈ (letI := hierarchyStructure K a; Q.hull)) :
    i.val ∈ (letI := hierarchyStructure K a; Q.hull) := by
  letI := hierarchyStructure K a
  let b : FinalHull K a Q := ⟨(S K i).val,hi⟩
  let φ : HullLang.BoundedFormula (FinalHull K a Q) 1 :=
    .equal (.func (.u 0) ![.var (.inr 0)]) (.var (.inl b))
  have h : φ.ex.Realize Q.hull.subtype Fin.elim0 := BoundedFormula.realize_ex.2 ⟨i.val,rfl⟩
  have h' := (Q.hull.subtype.map_boundedFormula φ.ex id Fin.elim0).1
    (by simpa only [Function.comp_id,show Q.hull.subtype ∘ (Fin.elim0 : Fin 0 → FinalHull K a Q) = Fin.elim0 from Subsingleton.elim _ _] using h)
  obtain ⟨u,hu⟩ := BoundedFormula.realize_ex.1 h'
  have hu' : K.succ u.val = K.succ i.val := congrArg Subtype.val hu
  exact (K.succ_injective hu') ▸ u.property

noncomputable def hierarchy_of_hull : InternalHierarchy (FinalHull K a Q) := by
  let eq := finalIndexEquiv K a Q
  let Z := finalZeroIdx K a Q
  let S' := fun i => eq (finalS K a Q (eq.symm i))
  let P' := fun i => finalP K a Q (eq.symm i)
  let e' := fun i => finalE K a Q (eq.symm i)
  refine {
    mem := finalR K a Q
    zero := finalZero K a Q
    omega := finalOmega K a Q
    succ := S'
    P := P'
    e := e'
    pGraph := finalPGraph K a Q
    eGraph := finalEGraph K a Q
    pair := finalPair K a Q
    F := finalF K a Q
    ambient := fun _ h => final_ambient K a Q h
    ext := final_ext K a Q
    zero_empty := finalZero_empty K a Q
    omega_inductive := finalOmega_inductive K a Q
    omega_least := finalOmega_least K a Q
    succ_spec := fun i => ?_
    succ_inj := ?_
    succ_nonzero := ?_
    pred := ?_
    pair_spec := finalPair_spec K a Q
    pGraph_spec := ?_
    eGraph_spec := ?_
    empty := fun i => final_empty K a Q (eq.symm i)
    empty_distinct := ?_
    disjoint := ?_
    power := ?_
    range := ?_
    injective := ?_
    surjective := ?_
    coherence := ?_
    outside := ?_
    shift_tier := ?_
    shift_empty := ?_
    nf := ?_
  }
  · simpa [S',eq] using finalSucc_spec K a Q (eq.symm i)
  · intro i j h
    apply eq.symm.injective
    apply Subtype.ext
    apply SourceComponents.S_inj K
    exact congrArg Subtype.val (eq.injective h)
  · intro i he
    have h : K.succ (eq.symm i).val.val = K.zero := congrArg Subtype.val he
    exact K.zero_spec _ (h ▸ (K.succ_mem _ _).2 (Or.inr rfl))
  · intro i hi
    let J := eq.symm i
    rcases K.natDomain.cases_nat J.val.property with h|⟨j,hj,he⟩
    · exact False.elim (hi (Subtype.ext h))
    · let I : Idx K := ⟨j,hj⟩
      have hIJ : S K I = J.val := Subtype.ext he.symm
      have hI : (S K I).val ∈ (letI := hierarchyStructure K a; Q.hull) := hIJ.symm ▸ J.property
      let I' : FinalIdx K a Q := ⟨I,final_pred_mem K a Q I hI⟩
      refine ⟨eq I',?_⟩
      change eq (finalS K a Q (eq.symm (eq I'))) = i
      rw [eq.symm_apply_apply,← eq.apply_symm_apply i]
      exact congrArg eq (Subtype.ext hIJ)
  · intro z
    rw [finalPGraph_spec K a Q]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨eq i,?_⟩
      simpa [P',eq,finalOrdered] using hi
    · rintro ⟨i,hi⟩
      refine ⟨eq.symm i,?_⟩
      simpa [P',eq,finalOrdered] using hi
  · intro z
    rw [finalEGraph_spec K a Q]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨eq i,?_⟩
      simpa [S',e',eq,finalOrdered] using hi
    · rintro ⟨i,hi⟩
      refine ⟨eq.symm i,?_⟩
      simpa [S',e',eq,finalOrdered] using hi
  · intro i j h
    apply eq.symm.injective
    apply Subtype.ext
    apply Subtype.ext
    exact emptyAt_inj K (eq.symm i).val.property (congrArg Subtype.val h)
  · intro i j x hx hy
    exact eq.symm.injective (final_level_unique K a Q hx hy)
  · intro i y
    simpa [P',S',e',eq] using final_power K a Q (eq.symm i) y
  · intro i x hx
    simpa [P',S',eq] using finalF_range K a Q (eq.symm i) x hx
  · intro i x y hx hy he
    exact finalF_injective K a Q (eq.symm i) x y hx hy he
  · intro i y hy
    have h : finalR K a Q y (finalP K a Q (finalS K a Q (eq.symm i))) := by simpa [P',S',eq] using hy
    exact finalF_surjective K a Q (eq.symm i) y h
  · intro i y hy u
    have h : finalR K a Q y (finalP K a Q (finalS K a Q (eq.symm i))) := by simpa [P',S',eq] using hy
    exact finalF_coherence K a Q (eq.symm i) y h u
  · intro x hx
    apply finalF_outside K a Q x
    rintro ⟨i,hi⟩
    apply hx
    refine ⟨eq i,?_⟩
    simpa [P',eq] using hi
  · intro i
    simpa [P',S',eq] using finalF_tier K a Q (eq.symm i)
  · intro i
    simpa [e',S',eq] using finalF_empty K a Q (eq.symm i)
  · exact final_interprets_NF K a Q

/-- End-to-end semantic model existence, with no postulated covering chain,
no postulated shift, and no standardness hypothesis on omega. -/
theorem boffa_to_internal_hierarchy (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    ∃ N : Type, Nonempty (InternalHierarchy N) := by
  obtain ⟨M,hne,hstr,hsat,hbM⟩ := saturatedBoffa hb
  letI := hne
  letI := hstr
  obtain ⟨K,a,j,hj,ha⟩ := seed_in_model hbM
  obtain ⟨Q⟩ := global_covered K a rfl hsat j hj ha
  exact ⟨FinalHull K a Q,⟨hierarchy_of_hull K a Q⟩⟩

end StrictHomogeneity.RealEmpty

#print axioms StrictHomogeneity.RealEmpty.final_interprets_NF

#print axioms StrictHomogeneity.RealEmpty.hierarchy_of_hull
#print axioms StrictHomogeneity.RealEmpty.boffa_to_internal_hierarchy
