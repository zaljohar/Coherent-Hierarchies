import StrictHomogeneity.InternalTCObstruction

namespace StrictHomogeneity.RealEmpty
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
open FirstOrder Language DefinableMaps CoherentTagged Untagged Marked InternalModelTheory
open InternalModelTheory.MonsterState
open InternalTCObstruction (Desc Trans)
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E) (a : M)

theorem safe_fixed {x : M} (hx : E x (safe K)) : RealEmpty.h K x = x :=
  h_fixed K (lower_noC K ((K.succ_mem _ _).2 (Or.inl (safe_in_L K hx))))

theorem baseInner_safe {x : M} (hx : E x (buffer K)) :
    E (pair K.pair (buffer K) x) (safe K) := by
  apply (full_spec K _ _).2
  intro y hy
  rcases (pair_mem K.pair _ _ _).1 hy with rfl|rfl
  · exact (K.succ_mem _ _).2 (Or.inr rfl)
  · exact (K.succ_mem _ _).2 (Or.inl hx)

theorem baseTag_in_L {x : M} (hx : E x (buffer K)) : E (baseTag K x) (L K) := by
  apply (full_spec K _ _).2
  intro y hy
  rcases (pair_mem K.pair _ _ _).1 hy with rfl|rfl
  · exact (full_spec K _ _).2 (fun z hz => False.elim (K.zero_spec z hz))
  · exact baseInner_safe K hx

theorem baseTag_not_safe (x : M) : ¬ E (baseTag K x) (safe K) := by
  intro h
  have hh := (full_spec K _ _).1 h _ ((pair_mem K.pair _ _ _).2 (Or.inr rfl))
  have hb : E (buffer K) (pair K.pair (buffer K) x) :=
    (pair_mem K.pair _ _ _).2 (Or.inl rfl)
  rcases (K.succ_mem _ _).1 hh with he|he
  · exact K.no_self _ (buffer_trans K he hb)
  · exact K.no_self _ (he ▸ hb)

theorem baseMap_eq_tag {x : M} (hx : E x (buffer K)) : baseMap K x = baseTag K x :=
  g_other K (lower_noC K ((K.succ_mem _ _).2 (Or.inl (baseTag_in_L K hx))))

theorem base_out_safe (ha : E a K.bound) {x : M}
    (hx : R K x (PInternal K a K.natDomain.zeroN)) : ¬ E x (safe K) := by
  have h := (PInternal_mem K a _ x).1 hx
  rw [TInternal_zero] at h
  obtain ⟨y,hy,rfl⟩ := (img_mem K _ _ _ _).1 h
  rw [baseMap_eq_tag K ((buffer_mem K y).2 (Or.inl (K.bound_trans a y ha hy)))]
  exact baseTag_not_safe K y

theorem base_sub_safe (ha : E a K.bound) {x y : M}
    (hx : R K x (PInternal K a K.natDomain.zeroN)) (hy : R K y x) : E y (safe K) := by
  have h := (PInternal_mem K a _ x).1 hx
  rw [TInternal_zero] at h
  obtain ⟨z,hz,rfl⟩ := (img_mem K _ _ _ _).1 h
  have hmem := (r_represent K _ _).1 hy
  rcases (pair_mem K.pair _ _ _).1 hmem with rfl|rfl
  · exact (full_spec K _ _).2 (fun u hu => False.elim (K.zero_spec u hu))
  · exact baseInner_safe K ((buffer_mem K z).2 (Or.inl (K.bound_trans a z ha hz)))

theorem all_out_safe (ha : E a K.bound) (i : Idx K) (x : M)
    (hx : R K x (PInternal K a i)) : ¬ E x (safe K) := by
  have hd : Def E (fun v : Fin 1 → M => ∀ x, At K a (v 0) x → ¬ E x (safe K)) :=
    def_all (def_imp (def_rel_apply (def_At K a) (.var 0) (.var 1))
      (def_not (def_mem (.var 1) (.constant (safe K)))))
  have hh := K.natDomain.induction (p := fun n => ∀ x, At K a n x → ¬ E x (safe K)) hd
    (fun x hx => base_out_safe K a ha ((at_iff K a K.natDomain.zeroN x).1 hx)) (by
      intro n hn ih y hy hs
      let i : Idx K := ⟨n,hn⟩
      have hy' := (at_iff K a (K.natDomain.succN i) y).1 hy
      rcases (internal_tier K a i y).1 hy' with ⟨⟨z,hz⟩,hsub⟩|he
      · have hzs := safe_trans K y z hs (show E z y from safe_fixed K hs ▸ hz)
        exact ih z ((at_iff K a i z).2 (hsub z hz)) hzs
      · exact code_out K (he ▸ safe_in_L K hs))
  exact hh i.val i.property x ((at_iff K a i x).2 hx)

noncomputable def tEval (i : M) : M := by
  classical exact if hi : E i (w K) then TInternal K a ⟨i,hi⟩ else K.zero

theorem def_tEval : DefMap E (tEval K a) := by
  apply def_congr (def_or
    (def_and (def_mem (.var 0) (.constant (w K)))
      (def_subst (K.def_recValue (def_tierStep K))
        ![.constant (img K (baseMap K) (def_baseMap K) a),.var 0,.var 1]))
    (def_and (def_not (def_mem (.var 0) (.constant (w K))))
      (def_eq (.var 1) (.constant K.zero))))
  intro v
  classical
  change ((E (v 0) (w K) ∧ K.RecValue (TierStep K) _ (v 0) (v 1)) ∨
    (¬ E (v 0) (w K) ∧ v 1 = K.zero)) ↔ tEval K a (v 0) = v 1
  by_cases h : E (v 0) (w K)
  · simp only [tEval,dif_pos h,h,true_and,not_true_eq_false,false_and,or_false]
    exact TInternal_iff K a ⟨v 0,h⟩ (v 1)
  · simp [tEval,h,eq_comm]

theorem lower_tier_set (i : Idx K) :
    ∃ b, ∀ x, E x b ↔ E x (safe K) ∨ ∃ j : Idx K, E j.val i.val ∧ R K x (PInternal K a j) := by
  obtain ⟨u,hu⟩ := K.union (img K (tEval K a) (def_tEval K a) i.val)
  obtain ⟨b,hb⟩ := K.union (pair K.pair (safe K) u)
  refine ⟨b,fun x => ?_⟩
  have h1 : E x b ↔ E x (safe K) ∨ E x u := by
    rw [hb]
    constructor
    · rintro ⟨y,hy,hxy⟩
      rcases (pair_mem K.pair _ _ _).1 hy with rfl|rfl
      · exact Or.inl hxy
      · exact Or.inr hxy
    · rintro (h|h)
      · exact ⟨safe K,(pair_mem K.pair _ _ _).2 (Or.inl rfl),h⟩
      · exact ⟨u,(pair_mem K.pair _ _ _).2 (Or.inr rfl),h⟩
  rw [h1]
  apply or_congr Iff.rfl
  rw [hu]
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨j,hj,rfl⟩ := (img_mem K _ _ _ _).1 hp
    have hjw := K.natDomain.members_nat i.property j hj
    have he : tEval K a j = TInternal K a ⟨j,hjw⟩ := by
      unfold tEval
      have hjw' : E j (w K) := hjw
      rw [dif_pos hjw']
    exact ⟨⟨j,hjw⟩,hj,(PInternal_mem K a _ _).2 (he ▸ hx)⟩
  · rintro ⟨j,hj,hx⟩
    exact ⟨TInternal K a j,(img_mem K _ _ _ _).2
      ⟨j.val,hj,by simp [tEval,j.property]⟩,(PInternal_mem K a _ _).1 hx⟩

theorem tier_member_container (ha : E a K.bound) (i : Idx K) (x y : M)
    (hx : R K x (PInternal K a i)) (hy : R K y x) :
    E y (safe K) ∨ ∃ j : Idx K, E j.val i.val ∧ R K y (PInternal K a j) := by
  rcases K.natDomain.cases_nat i.property with hz|⟨j,hj,he⟩
  · have hi : i = K.natDomain.zeroN := Subtype.ext hz
    exact Or.inl (base_sub_safe K a ha (hi ▸ hx) hy)
  · let J : Idx K := ⟨j,hj⟩
    have hi : i = K.natDomain.succN J := Subtype.ext he
    have hx' := (internal_tier K a J x).1 (hi ▸ hx)
    rcases hx' with h|h
    · exact Or.inr ⟨J,he.symm ▸ (K.succ_mem j j).2 (Or.inr rfl),h.2 y hy⟩
    · exact False.elim (emptyAt_empty K hj y (h ▸ hy))

theorem internal_tc_exclusion (ha : E a K.bound) (i : Idx K) (x y : M)
    (hx : R K x (PInternal K a i)) (hy : R K y (PInternal K a i)) :
    ¬ Desc (R K) y x := by
  obtain ⟨b,hb⟩ := lower_tier_set K a i
  have ht : Trans (R K) (g K b) := by
    intro v z hv hz
    apply (r_represent K b z).2
    rcases (hb v).1 ((r_represent K b v).1 hv) with h|⟨j,hj,hv'⟩
    · exact (hb z).2 (Or.inl (safe_trans K v z h (show E z v from safe_fixed K h ▸ hz)))
    · rcases tier_member_container K a ha j v z hv' hz with h|⟨k,hk,hz'⟩
      · exact (hb z).2 (Or.inl h)
      · exact (hb z).2 (Or.inr ⟨k,K.natDomain.transitive_nat i.property _ _ hj hk,hz'⟩)
  have hsub : InternalReduced.Sub (R K) x (g K b) := by
    intro z hz
    exact (r_represent K b z).2 ((hb z).2 (tier_member_container K a ha i x z hx hz))
  intro h
  rcases (hb y).1 ((r_represent K b y).1 (h _ ht hsub)) with hs|⟨j,hj,hj'⟩
  · exact all_out_safe K a ha i y hy hs
  · exact internal_disjoint K a j i hj y ⟨hj',hy⟩

end StrictHomogeneity.RealEmpty

namespace StrictHomogeneity.RealEmpty
open FirstOrder Language DefinableMaps CoherentTagged Untagged Marked InternalModelTheory
open InternalModelTheory.MonsterState
open InternalTCObstruction (Desc descF eval_descF)
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E) (a : M)
variable [InternalModelTheory.L.Structure M]
variable (Q : letI := hierarchyStructure K a
  Covered (A := HullLang) (R := R K) (B := PInternal K a) (s := S K) (iv K))

theorem final_tc_exclusion (ha : E a K.bound) (i : FinalIdx K a Q) (x y : FinalHull K a Q)
    (hx : finalR K a Q x (finalP K a Q i)) (hy : finalR K a Q y (finalP K a Q i)) :
    ¬ Desc (finalR K a Q) y x := by
  intro h
  let φ : Fml Empty 2 := descF (.var 0) (.var 1)
  have hh := final_pure K a Q φ Empty.elim ![y,x]
  have hv : Subtype.val ∘ ![y,x] = ![y.val,x.val] := by funext j; fin_cases j <;> rfl
  rw [hv] at hh
  have h' : Desc (R K) y.val x.val := by
    have h'' : φ.eval (R K) (Subtype.val ∘ Empty.elim) ![y.val,x.val] :=
      hh.1 (by simpa [φ,eval_descF,Atom.eval] using h)
    have he : Subtype.val ∘ (Empty.elim : Empty → FinalHull K a Q) = (Empty.elim : Empty → M) :=
      Subsingleton.elim _ _
    rw [he] at h''
    simpa [φ,eval_descF,Atom.eval] using h''
  exact internal_tc_exclusion K a ha i.val x.val y.val hx hy h'

theorem recoded_empty_edge (x : M) (hx : ¬ ∃ y, R K y x) :
    x = K.zero ∨ ∃ n, R K n (g K (w K)) ∧ n ≠ K.zero ∧ InternalReduced.Edge (R K) (hullEGraph K) n x := by
  have hh : RealEmpty.h K x = K.zero := by
    apply K.ext
    intro y
    exact iff_of_false (fun he => hx ⟨y,he⟩) (K.zero_spec y)
  rcases (empty_iff K x).1 hh with h|⟨i,hi,hx'⟩
  · exact Or.inl h
  · let j : Idx K := ⟨i,hi⟩
    have hspec := Classical.choose_spec (internal_e_graph K)
    refine Or.inr ⟨K.succ i,(r_represent K _ _).2 (K.natDomain.succ_closed hi),
      K.succ_ne_zero i,?_⟩
    refine ⟨rOrdered K (K.succ i) x,?_,?_⟩
    · exact ⟨rPair K (K.succ i) (K.succ i),rPair K (K.succ i) x,
        rPair_spec K _ _,rPair_spec K _ _,rPair_spec K _ _⟩
    · apply (hspec _).2
      exact ⟨j,by rw [hx']; rfl⟩

theorem final_empty_edge (x : FinalHull K a Q) (hx : ¬ ∃ y, finalR K a Q y x) :
    x = finalZero K a Q ∨ ∃ n, finalR K a Q n (finalOmega K a Q) ∧
      n ≠ finalZero K a Q ∧ InternalReduced.Edge (finalR K a Q) (finalEGraph K a Q) n x := by
  let φ : Fml Empty 4 := Marked.Rank.disj (Fml.equal (.var 3) (.var 0))
    (.ex ((Fml.mem (.var 4) (.var 1)).conj ((Fml.equal (.var 4) (.var 0)).neg.conj
      (Marked.Rank.edgeF (.var 2) (.var 4) (.var 3)))))
  have h := final_pure K a Q φ Empty.elim ![finalZero K a Q,finalOmega K a Q,finalEGraph K a Q,x]
  have hv : Subtype.val ∘ ![finalZero K a Q,finalOmega K a Q,finalEGraph K a Q,x] =
    ![K.zero,g K (w K),hullEGraph K,x.val] := by funext j; fin_cases j <;> rfl
  have he : Subtype.val ∘ (Empty.elim : Empty → FinalHull K a Q) = (Empty.elim : Empty → M) :=
    Subsingleton.elim _ _
  rw [hv,he] at h
  have ht := recoded_empty_edge K x.val (fun hh => hx ((final_nonempty K a Q x).2 hh))
  simp only [φ,Marked.Rank.eval_disj,Fml.eval_ex,Fml.eval_conj,Marked.Rank.eval_edgeF,
    Fml.eval,Atom.eval,Fin.snoc] at h
  change (x = finalZero K a Q ∨ ∃ n, finalR K a Q n (finalOmega K a Q) ∧
      n ≠ finalZero K a Q ∧ InternalReduced.Edge (finalR K a Q) (finalEGraph K a Q) n x) ↔
    (x.val = K.zero ∨ ∃ n, R K n (g K (w K)) ∧ n ≠ K.zero ∧
      InternalReduced.Edge (R K) (hullEGraph K) n x.val) at h
  exact h.2 ht


end StrictHomogeneity.RealEmpty

namespace StrictHomogeneity.RealEmpty.InternalTCConsistency
open FirstOrder Language ExactFO DefinableMaps CoherentTagged Untagged Marked InternalModelTheory
open InternalModelTheory.MonsterState
open InternalReduced (Edge edge)
open InternalTCObstruction (Desc tcFO eval_tc)
variable {M : Type}

def exhaustFO : InternalReduced.A 4 :=
  .all ((((ExactFO.mem (ExactFO.v 5) (ExactFO.v 4)).ex).not).imp
    (ExactFO.eq (ExactFO.v 4) (ExactFO.v 0) ⊔ (.ex ((ExactFO.mem (ExactFO.v 5) (ExactFO.v 1) ⊓ (ExactFO.eq (ExactFO.v 5) (ExactFO.v 0)).not) ⊓ edge (ExactFO.v 3) (ExactFO.v 5) (ExactFO.v 4)))))

def zeroOutsideFO : InternalReduced.A 4 :=
  .all (.all ((ExactFO.mem (ExactFO.v 4) (ExactFO.v 1) ⊓ edge (ExactFO.v 2) (ExactFO.v 4) (ExactFO.v 5)).imp (ExactFO.mem (ExactFO.v 0) (ExactFO.v 5)).not))

def body : InternalReduced.A 4 :=
  InternalReduced.zeroFO ⊓ (InternalReduced.omegaFO ⊓ (InternalReduced.leastFO ⊓
  (InternalReduced.pDomainFO ⊓ (InternalReduced.eDomainFO ⊓ (InternalReduced.pTotalFO ⊓
  (InternalReduced.eTotalFO ⊓ (InternalReduced.emptyFO ⊓ (InternalReduced.distinctFO ⊓
  (tcFO ⊓ (exhaustFO ⊓ (zeroOutsideFO ⊓ (InternalReduced.outsideFO ⊓ InternalSimple.transitionFO))))))))))))

def hierarchyAx : InternalReduced.A 0 := body.ex.ex.ex.ex

variable [InternalReduced.L.Structure M]
@[simp] theorem eval_exhaust (z w gp ge : M) :
    sat exhaustFO ![z,w,gp,ge] ↔ ∀ x, (¬ ∃ v, rel (C := Empty) M v x) →
      x = z ∨ ∃ n, (rel (C := Empty) M n w ∧ n ≠ z) ∧ Edge (rel (C := Empty) M) ge n x := by
  simp [exhaustFO,Fin.snoc] <;> rfl

@[simp] theorem eval_zeroOutside (z w gp ge : M) :
    sat zeroOutsideFO ![z,w,gp,ge] ↔ ∀ n p, rel (C := Empty) M n w ∧
      Edge (rel (C := Empty) M) gp n p → ¬ rel (C := Empty) M z p := by
  simp [zeroOutsideFO,Fin.snoc] <;> rfl

inductive Axiom : InternalReduced.A 0 → Prop where
  | ambient {φ} : Exact.Ambient φ → Axiom (ExactFO.pure φ)
  | ext : Axiom InternalReduced.extFO
  | hierarchy : Axiom hierarchyAx

def Theory : InternalReduced.L.Theory := {σ | Axiom σ}

end StrictHomogeneity.RealEmpty.InternalTCConsistency

namespace StrictHomogeneity.RealEmpty.InternalTCConsistency
open FirstOrder Language ExactFO DefinableMaps CoherentTagged Untagged Marked InternalModelTheory
open InternalModelTheory.MonsterState
open InternalReduced (Edge edge)
open InternalTCObstruction (Desc tcFO eval_tc)

variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E) (a : M)
variable [InternalModelTheory.L.Structure M]
variable (Q : letI := hierarchyStructure K a
  Covered (A := HullLang) (R := R K) (B := PInternal K a) (s := S K) (iv K))

theorem final_realize (ha : E a K.bound) :
    let H := hierarchy_of_hull K a Q
    letI := ExactFO.structureOn H.mem (Empty.elim : Empty → FinalHull K a Q) H.F
    ∀ σ, InternalTCConsistency.Axiom σ → FinalHull K a Q ⊨ σ := by
  let H := hierarchy_of_hull K a Q
  letI := ExactFO.structureOn H.mem (Empty.elim : Empty → FinalHull K a Q) H.F
  have hr : rel (C := Empty) (FinalHull K a Q) = H.mem := rfl
  have hf : shift (C := Empty) (FinalHull K a Q) = H.F := rfl
  let C := InternalSimple.simplify_core (InternalReduced.core_of_hierarchy H)
  change ∀ σ, InternalTCConsistency.Axiom σ → FinalHull K a Q ⊨ σ
  intro σ hσ
  cases hσ with
  | ambient h => exact (eval_pure _).2 (by rw [hr]; exact H.ambient _ h)
  | ext => exact InternalReduced.ext_eval.2 (by rw [hr]; exact H.ext)
  | hierarchy =>
    rw [ExactFO.sentence_eval]
    simp only [hierarchyAx,sat_ex]
    refine ⟨H.zero,H.omega,H.pGraph,H.eGraph,?_⟩
    have hvec : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → FinalHull K a Q)
      H.zero) H.omega) H.pGraph) H.eGraph = ![H.zero,H.omega,H.pGraph,H.eGraph] := by
      funext j; fin_cases j <;> rfl
    rw [hvec]
    simp only [body,sat_inf,InternalReduced.eval_zero,InternalReduced.eval_omega,
      InternalReduced.eval_least,InternalReduced.eval_pDomain,InternalReduced.eval_eDomain,
      InternalReduced.eval_pTotal,InternalReduced.eval_eTotal,InternalReduced.eval_empty,
      InternalReduced.eval_distinct,eval_tc,eval_exhaust,eval_zeroOutside,
      InternalReduced.eval_outside,InternalSimple.eval_transition,hr,hf]
    refine ⟨C.zero,C.omega,C.least,C.pDomain,C.eDomain,C.pTotal,C.eTotal,
      C.empty,C.distinct,?_,?_,?_,C.outside,C.transition⟩
    · rintro n p x y ⟨hn,hp,hx,hdesc⟩ hy
      have hp' := (InternalReduced.pEval H ⟨n,hn⟩ p).1 hp
      subst p
      let i := (finalIndexEquiv K a Q).symm ⟨n,hn⟩
      exact final_tc_exclusion K a Q ha i x y hx hy hdesc
    · intro x hx
      rcases final_empty_edge K a Q x hx with h|⟨n,hn,hnz,he⟩
      · exact Or.inl h
      · exact Or.inr ⟨n,⟨hn,hnz⟩,he⟩
    · rintro n p ⟨hn,hp⟩
      have hp' := (InternalReduced.pEval H ⟨n,hn⟩ p).1 hp
      subst p
      let i := (finalIndexEquiv K a Q).symm ⟨n,hn⟩
      exact internal_zero_out K a i.val

/-- The same constructed model satisfies the exact revised theory and has
the full NF interpretation already recorded in its hierarchy witness H.nf. -/
theorem boffa_to_revised_hierarchy (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    ∃ (N : Type) (H : InternalHierarchy N),
      letI := ExactFO.structureOn H.mem (Empty.elim : Empty → N) H.F
      N ⊨ InternalTCConsistency.Theory := by
  obtain ⟨N,hne,hstr,hsat,hbN⟩ := saturatedBoffa hb
  letI := hne
  letI := hstr
  obtain ⟨K,a,j,hj,ha⟩ := seed_in_model hbN
  obtain ⟨b,hb',ht⟩ := Marked.Rank.transitive_container K a
  let K' : ZFKit (ExactFO.rel (C := Empty) N) := { K with bound := b, bound_trans := fun x y hx hy => ht x hx y hy }
  have ha' : Equinumerous K'.pair (j a) (full K' a) := ha
  obtain ⟨Q⟩ := global_covered K' a rfl hsat j hj ha'
  let H := hierarchy_of_hull K' a Q
  letI := ExactFO.structureOn H.mem (Empty.elim : Empty → FinalHull K' a Q) H.F
  exact ⟨FinalHull K' a Q,H,⟨fun σ h => final_realize K' a Q hb' σ h⟩⟩

theorem boffa_to_revised (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    InternalTCConsistency.Theory.IsSatisfiable := by
  obtain ⟨N,H,ht⟩ := boffa_to_revised_hierarchy hb
  letI : Nonempty N := ⟨H.zero⟩
  letI := ExactFO.structureOn H.mem (Empty.elim : Empty → N) H.F
  letI : N ⊨ InternalTCConsistency.Theory := ht
  exact FirstOrder.Language.Theory.Model.isSatisfiable N

end StrictHomogeneity.RealEmpty.InternalTCConsistency
#print axioms StrictHomogeneity.RealEmpty.internal_tc_exclusion
#print axioms StrictHomogeneity.RealEmpty.final_empty_edge
#print axioms StrictHomogeneity.RealEmpty.InternalTCConsistency.boffa_to_revised
#print axioms StrictHomogeneity.RealEmpty.InternalTCConsistency.boffa_to_revised_hierarchy
