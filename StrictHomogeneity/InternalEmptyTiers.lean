import StrictHomogeneity.AllInternalAmbiguity

namespace StrictHomogeneity.RealEmpty
open DefinableMaps CoherentTagged Untagged Marked
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E)

-- Internal index i labels the distinguished empty at the successor stage.
noncomputable def emptyAt (i : M) := code K i K.zero

theorem emptyAt_empty {i : M} (hi : E i (w K)) (x : M) : ¬ R K x (emptyAt K i) :=
  fun hx => K.zero_spec x (empty_code K hi ▸ hx)

theorem emptyAt_inj {i j : M} (hi : E i (w K)) (he : emptyAt K i = emptyAt K j) : i = j :=
  (code_inj K hi K.natDomain.zero_mem he).1

noncomputable def nextAt (i x : M) : M := by
  classical exact if x = K.zero then emptyAt K i else g K x

theorem def_nextAt : Def E (fun v : Fin 3 → M => nextAt K (v 0) (v 1) = v 2) := by
  apply def_congr (def_or (def_and (def_eq (.var 1) (.constant K.zero))
    (def_subst (def_code K) ![.var 0,.constant K.zero,.var 2]))
    (def_and (def_not (def_eq (.var 1) (.constant K.zero)))
      (def_rel_apply (def_g K) (.var 1) (.var 2))))
  intro v
  classical
  change ((v 1 = K.zero ∧ emptyAt K (v 0) = v 2) ∨ (v 1 ≠ K.zero ∧ g K (v 1) = v 2)) ↔ _
  by_cases hx : v 1 = K.zero <;> simp [nextAt,hx]

theorem def_nextAt_map (i : M) : DefMap E (nextAt K i) :=
  def_subst (def_nextAt K) ![.constant i,.var 0,.var 1]

theorem nextAt_payload {i : M} (hi : E i (w K)) (x : M) : h K (nextAt K i x) = x := by
  classical
  by_cases hx : x = K.zero
  · simp [nextAt,hx,emptyAt,empty_code K hi]
  · simp [nextAt,hx,h_g]

/-- Whole-tier transition on payload sets, definable in the pure source. -/
def TierStep (i a b : M) : Prop :=
  ∀ y, E y b ↔ ∃ x, (∀ z, E z x → E z a) ∧ nextAt K i x = y

theorem def_tierStep : Def E (fun v : Fin 3 → M => TierStep K (v 0) (v 1) (v 2)) := by
  apply def_congr (def_all (def_iff (def_mem (.var 3) (.var 2))
    (def_ex (def_and
      (def_all (def_imp (def_mem (.var 5) (.var 4)) (def_mem (.var 5) (.var 1))))
      (def_subst (def_nextAt K) ![.var 0,.var 4,.var 3])))))
  intro v; rfl

theorem tierStep_unique (i a : M) : ∃! b, TierStep K i a b := by
  let b := img K (nextAt K i) (def_nextAt_map K i) (full K a)
  have hb : TierStep K i a b := by
    intro y
    exact (img_mem K _ _ _ _).trans (exists_congr (fun x => and_congr_left (fun _ => full_spec K a x)))
  exact ⟨b,hb,fun z hz => K.ext _ _ (fun y => (hz y).trans (hb y).symm)⟩

abbrev Idx := {x // E x (w K)}
noncomputable def TInternal (a : M) (n : Idx K) : M :=
  Classical.choose ((K.natDomain).recValue_unique (def_tierStep K) (tierStep_unique K)
    (img K (baseMap K) (def_baseMap K) a) n.property)

theorem TInternal_spec (a : M) (n : Idx K) :
    K.RecValue (TierStep K) (img K (baseMap K) (def_baseMap K) a) n.val (TInternal K a n) :=
  (Classical.choose_spec ((K.natDomain).recValue_unique (def_tierStep K) (tierStep_unique K)
    (img K (baseMap K) (def_baseMap K) a) n.property)).1

theorem TInternal_iff (a : M) (n : Idx K) (y : M) :
    K.RecValue (TierStep K) (img K (baseMap K) (def_baseMap K) a) n.val y ↔ TInternal K a n = y := by
  have hh := Classical.choose_spec ((K.natDomain).recValue_unique (def_tierStep K) (tierStep_unique K)
    (img K (baseMap K) (def_baseMap K) a) n.property)
  exact ⟨fun h => (hh.2 _ h).symm,fun h => h ▸ hh.1⟩

noncomputable def PInternal (a : M) (n : Idx K) : M := g K (TInternal K a n)

theorem PInternal_mem (a : M) (n : Idx K) (x : M) :
    R K x (PInternal K a n) ↔ E x (TInternal K a n) := r_represent K _ _

theorem TInternal_zero (a : M) :
    TInternal K a (K.natDomain).zeroN = img K (baseMap K) (def_baseMap K) a :=
  ZFKit.NatDomain.recValue_zero _ _ (TInternal_spec K a (K.natDomain).zeroN)

theorem TInternal_step (a : M) (n : Idx K) :
    TierStep K n.val (TInternal K a n) (TInternal K a ((K.natDomain).succN n)) :=
  (K.natDomain).recValue_step (tierStep_unique K) _ n.property (TInternal_spec K a n) (TInternal_spec K a ((K.natDomain).succN n))

theorem internal_tier (a : M) (n : Idx K) (y : M) :
    R K y (PInternal K a ((K.natDomain).succN n)) ↔
      ((∃ x, R K x y) ∧ ∀ x, R K x y → R K x (PInternal K a n)) ∨ y = emptyAt K n.val := by
  rw [PInternal_mem,TInternal_step K a n y]
  constructor
  · rintro ⟨z,hz,rfl⟩
    classical
    by_cases h0 : z = K.zero
    · exact Or.inr (by simp [nextAt,h0])
    · apply Or.inl
      have hn : ∃ x, E x z := by
        by_contra hh
        exact h0 (K.ext _ _ (fun x => iff_of_false (fun hx => hh ⟨x,hx⟩) (K.zero_spec x)))
      refine ⟨?_,fun x hx => (PInternal_mem K _ _ _).2 (hz x ?_)⟩
      · obtain ⟨x,hx⟩ := hn
        exact ⟨x,by simpa [R,nextAt_payload K n.property] using hx⟩
      · simpa [R,nextAt_payload K n.property] using hx
  · rintro (⟨hn,hs⟩|rfl)
    · have h0 : h K y ≠ K.zero := fun he => hn.elim (fun x hx => K.zero_spec x (he ▸ hx))
      refine ⟨h K y,fun x hx => (PInternal_mem K _ _ _).1 (hs x hx),?_⟩
      classical
      simpa [nextAt,h0] using g_h K h0
    · exact ⟨K.zero,fun x hx => False.elim (K.zero_spec x hx),by simp [nextAt]⟩

theorem internal_base_haszero {a y : M} (hy : R K y (PInternal K a (K.natDomain).zeroN)) : R K K.zero y := by
  have hy' := (PInternal_mem K _ _ _).1 hy
  rw [TInternal_zero] at hy'
  obtain ⟨x,hx,rfl⟩ := (img_mem K _ _ _ _).1 hy'
  exact baseMap_haszero K x

theorem internal_zero_out (a : M) (n : Idx K) : ¬ R K K.zero (PInternal K a n) := by
  rcases (K.natDomain).cases_nat n.property with hz|⟨i,hi,he⟩
  · have h : n = (K.natDomain).zeroN := Subtype.ext hz
    subst n
    intro hh
    have hh' : E K.zero (h K K.zero) := internal_base_haszero K hh
    rw [h_zero K] at hh'
    exact K.zero_spec _ hh'
  · have h : n = (K.natDomain).succN ⟨i,hi⟩ := Subtype.ext he
    rw [h,internal_tier]
    rintro (⟨⟨x,hx⟩,_⟩|he')
    · exact K.zero_spec x (show E x K.zero from (h_zero K) ▸ (show E x (RealEmpty.h K K.zero) from hx))
    · exact code_ne_zero K _ _ he'.symm

/-- Membership in the internal payload level is a pure first-order relation
in the source, including for nonstandard index values. -/
def At (a n x : M) : Prop :=
  ∃ t, K.RecValue (TierStep K) (img K (baseMap K) (def_baseMap K) a) n t ∧ E x t

theorem def_At (a : M) : DefRel E (At K a) := by
  apply def_congr (def_ex (def_and
    (def_subst (K.def_recValue (def_tierStep K)) ![.constant (img K (baseMap K) (def_baseMap K) a),.var 0,.var 2])
    (def_mem (.var 1) (.var 2))))
  intro v; rfl

theorem at_iff (a : M) (n : Idx K) (x : M) :
    At K a n.val x ↔ R K x (PInternal K a n) := by
  rw [PInternal_mem]
  exact ⟨fun ⟨t,ht,hx⟩ => ((TInternal_iff K a n t).1 ht).symm ▸ hx,
    fun hx => ⟨_,TInternal_spec K a n,hx⟩⟩

theorem internal_disjoint (a : M) :
    ∀ (i j : Idx K), E i.val j.val → ∀ y, ¬ (R K y (PInternal K a i) ∧ R K y (PInternal K a j)) := by
  have hdef : Def E (fun v : Fin 1 → M => ∀ i y, E i (v 0) → ¬ (At K a i y ∧ At K a (v 0) y)) := by
    apply def_congr (def_all (def_all (def_imp (def_mem (.var 1) (.var 0))
      (def_not (def_and (def_rel_apply (def_At K a) (.var 1) (.var 2))
        (def_rel_apply (def_At K a) (.var 0) (.var 2)))))))
    intro v; rfl
  have hforall := (K.natDomain).induction (p := fun j => ∀ i y, E i j → ¬ (At K a i y ∧ At K a j y)) hdef
    (fun i y hi => False.elim (K.zero_spec i hi)) (by
      intro j hj ih i y hij ⟨hy,hz⟩
      let J : Idx K := ⟨j,hj⟩
      have hiw := (K.natDomain).members_nat ((K.natDomain).succ_closed hj) _ hij
      let I : Idx K := ⟨i,hiw⟩
      have hy' := (at_iff K a I y).1 hy
      have hz' := (at_iff K a ((K.natDomain).succN J) y).1 hz
      rcases (K.natDomain).cases_nat hiw with h0|⟨k,hk,he⟩
      · have hI : I = (K.natDomain).zeroN := Subtype.ext h0
        rw [hI] at hy'
        rcases (internal_tier K a J y).1 hz' with ⟨_,hs⟩|hm
        · exact internal_zero_out K a J (hs _ (internal_base_haszero K hy'))
        · exact emptyAt_empty K hj _ (hm ▸ internal_base_haszero K hy')
      · let I' : Idx K := ⟨k,hk⟩
        have hI : I = (K.natDomain).succN I' := Subtype.ext he
        rw [hI] at hy'
        have hk_i : E k i := he.symm ▸ (K.succ_mem k k).2 (Or.inr rfl)
        have hkj : E k j := by
          rcases (K.succ_mem j i).1 hij with h|h
          · exact (K.natDomain).transitive_nat hj _ _ h hk_i
          · exact h ▸ hk_i
        rcases (internal_tier K a I' y).1 hy' with ⟨⟨x,hx⟩,hs⟩|hm <;>
          rcases (internal_tier K a J y).1 hz' with ⟨⟨z,hz⟩,ht⟩|hn
        · exact ih k x hkj ⟨(at_iff K a I' x).2 (hs _ hx),(at_iff K a J x).2 (ht _ hx)⟩
        · exact emptyAt_empty K hj _ (hn ▸ hx)
        · exact emptyAt_empty K hk _ (hm ▸ hz)
        · have heq : k = j := emptyAt_inj K hk (hm.symm.trans hn)
          exact K.no_self j (heq ▸ hkj))
  intro i j hij y ⟨hy,hz⟩
  exact hforall j.val j.property i.val y hij ⟨(at_iff K a i y).2 hy,(at_iff K a j y).2 hz⟩

/-- At every internal index the recoded level has the source powerset
cardinality, witnessed by an internal bijection. -/
theorem internal_equino (a : M) (n : Idx K) :
    Equinumerous K.pair ((K.natDomain).powAt a n) (TInternal K a n) := by
  let N := K.natDomain
  let b := img K (baseMap K) (def_baseMap K) a
  have hd : Def E (fun v : Fin 1 → M => ∃ x y,
      K.RecValue K.PowerStep a (v 0) x ∧ K.RecValue (TierStep K) b (v 0) y ∧ Equinumerous K.pair x y) := by
    apply def_congr (def_ex (def_ex (def_and
      (def_subst (K.def_recValue K.def_powerStep) ![.constant a,.var 0,.var 1])
      (def_and (def_subst (K.def_recValue (def_tierStep K)) ![.constant b,.var 0,.var 2])
        (K.def_equino (.var 1) (.var 2))))))
    intro v; rfl
  have hforall := N.induction (p := fun i => ∃ x y, K.RecValue K.PowerStep a i x ∧
    K.RecValue (TierStep K) b i y ∧ Equinumerous K.pair x y) hd
    (by
      refine ⟨N.powAt a N.zeroN,TInternal K a N.zeroN,N.powAt_spec a N.zeroN,TInternal_spec K a N.zeroN,?_⟩
      rw [N.powAt_zero,TInternal_zero]
      exact K.equinoOfInternal (imgBij K _ _ _ (fun x y _ _ h => baseMap_inj K h)))
    (by
      intro i hi ⟨x,y,hx,hy,he⟩
      let t : Idx K := ⟨i,hi⟩
      rw [← (N.powAt_iff a t x).1 hx,← (TInternal_iff K a t y).1 hy] at he
      obtain ⟨f⟩ := (K.equino_iff _ _).1 he
      let g₁ := WeakBoffa.powerLift K.ext K.sep (N.powAt_power a t) (full_spec K _) f
      let g₂ := imgBij K (nextAt K i) (def_nextAt_map K i) (full K (TInternal K a t))
        (fun x y _ _ h => by
          have hh := congrArg (RealEmpty.h K) h
          simpa only [nextAt_payload K hi] using hh)
      have heq : img K (nextAt K i) (def_nextAt_map K i) (full K (TInternal K a t)) =
          TInternal K a (N.succN t) := by
        apply K.ext
        intro z
        rw [TInternal_step K a t z,img_mem K (nextAt K i) (def_nextAt_map K i) (full K (TInternal K a t)) z]
        exact exists_congr (fun x => and_congr_left (fun _ => full_spec K _ x))
      have hh := K.equinoOfInternal (g₁.trans g₂)
      rw [heq] at hh
      exact ⟨_,_,N.powAt_spec a (N.succN t),TInternal_spec K a (N.succN t),hh⟩)
  obtain ⟨x,y,hx,hy,hq⟩ := hforall n.val n.property
  rw [(N.powAt_iff a n x).1 hx,(TInternal_iff K a n y).1 hy]
  exact hq

/-- Nonempty pair representatives and the Kuratowski pair for R. -/
noncomputable def rPair (x y : M) := g K (pair K.pair x y)
noncomputable def rOrdered (x y : M) := rPair K (rPair K x x) (rPair K x y)

theorem rPair_spec (x y z : M) : R K z (rPair K x y) ↔ z = x ∨ z = y :=
  (r_represent K _ _).trans (pair_mem K.pair x y z)

theorem def_rPair : Def E (fun v : Fin 3 → M => rPair K (v 0) (v 1) = v 2) := by
  apply def_congr (def_ex (def_and (def_pair K.pair K.ext (.var 0) (.var 1) (.var 3))
    (def_rel_apply (def_g K) (.var 3) (.var 2))))
  intro v
  change (∃ u, pair K.pair (v 0) (v 1) = u ∧ g K u = v 2) ↔ g K (pair K.pair (v 0) (v 1)) = v 2
  exact ⟨fun ⟨u,hu,hv⟩ => hu ▸ hv,fun h => ⟨_,rfl,h⟩⟩

theorem def_rOrdered : Def E (fun v : Fin 3 → M => rOrdered K (v 0) (v 1) = v 2) := by
  apply def_congr (def_ex (def_ex (def_and
    (def_subst (def_rPair K) ![.var 0,.var 0,.var 3])
    (def_and (def_subst (def_rPair K) ![.var 0,.var 1,.var 4])
      (def_subst (def_rPair K) ![.var 3,.var 4,.var 2])))))
  intro v
  change (∃ u t, rPair K (v 0) (v 0) = u ∧ rPair K (v 0) (v 1) = t ∧ rPair K u t = v 2) ↔ rOrdered K (v 0) (v 1) = v 2
  unfold rOrdered
  exact ⟨fun ⟨u,t,hu,ht,hv⟩ => hu ▸ ht ▸ hv,fun h => ⟨_,_,rfl,rfl,h⟩⟩

noncomputable def pGraphMap (a i : M) : M := by
  classical
  exact if hi : E i (w K) then rOrdered K i (PInternal K a ⟨i,hi⟩) else K.zero

theorem def_pGraphMap (a : M) : DefMap E (pGraphMap K a) := by
  apply def_congr (def_or (def_and (def_mem (.var 0) (.constant (w K))) (def_ex (def_ex (def_and
    (def_subst (K.def_recValue (def_tierStep K)) ![.constant (img K (baseMap K) (def_baseMap K) a),.var 0,.var 2])
    (def_and (def_rel_apply (def_g K) (.var 2) (.var 3))
      (def_subst (def_rOrdered K) ![.var 0,.var 3,.var 1]))))))
    (def_and (def_not (def_mem (.var 0) (.constant (w K)))) (def_eq (.constant K.zero) (.var 1))))
  intro v
  classical
  change ((E (v 0) (w K) ∧ ∃ t u, K.RecValue (TierStep K) (img K (baseMap K) (def_baseMap K) a) (v 0) t ∧ g K t = u ∧ rOrdered K (v 0) u = v 1) ∨ (¬ E (v 0) (w K) ∧ K.zero = v 1)) ↔ pGraphMap K a (v 0) = v 1
  by_cases hi : E (v 0) (w K)
  · simp only [pGraphMap,dif_pos hi,hi,not_true_eq_false,false_and,or_false,true_and]
    constructor
    · rintro ⟨t,u,ht,hu,hv⟩
      have ht' := (TInternal_iff K a ⟨v 0,hi⟩ t).1 ht
      exact congrArg (rOrdered K (v 0)) ((congrArg (g K) ht').trans hu) |>.trans hv
    · intro h
      exact ⟨_,_,TInternal_spec K a ⟨v 0,hi⟩,rfl,h⟩
  · simp [pGraphMap,hi]

/-- The tier sequence is a single R-set of R-Kuratowski pairs, not a
metatheoretic family of standard constants. -/
theorem internal_p_graph (a : M) : ∃ p, ∀ z, R K z p ↔
    ∃ i : Idx K, rOrdered K i.val (PInternal K a i) = z := by
  refine ⟨g K (img K (pGraphMap K a) (def_pGraphMap K a) (w K)),fun z => ?_⟩
  rw [r_represent,img_mem K (pGraphMap K a) (def_pGraphMap K a) (w K) z]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i,hi⟩,by simpa [pGraphMap,hi] using h⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.val,i.property,by simpa [pGraphMap,i.property] using hi⟩

noncomputable def eGraphMap (i : M) := rOrdered K (K.succ i) (emptyAt K i)

theorem def_eGraphMap : DefMap E (eGraphMap K) := by
  apply def_congr (def_ex (def_ex (def_and (K.def_succ (.var 0) (.var 2))
    (def_and (def_subst (def_code K) ![.var 0,.constant K.zero,.var 3])
      (def_subst (def_rOrdered K) ![.var 2,.var 3,.var 1])))))
  intro v
  change (∃ u t, K.succ (v 0) = u ∧ emptyAt K (v 0) = t ∧ rOrdered K u t = v 1) ↔ eGraphMap K (v 0) = v 1
  unfold eGraphMap
  exact ⟨fun ⟨u,t,hu,ht,hv⟩ => hu ▸ ht ▸ hv,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem internal_e_graph : ∃ p, ∀ z, R K z p ↔
    ∃ i : Idx K, rOrdered K (K.succ i.val) (emptyAt K i.val) = z := by
  refine ⟨g K (img K (eGraphMap K) (def_eGraphMap K) (w K)),fun z => ?_⟩
  rw [r_represent,img_mem K (eGraphMap K) (def_eGraphMap K) (w K) z]
  exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩⟩

end StrictHomogeneity.RealEmpty

#print axioms StrictHomogeneity.RealEmpty.internal_tier
#print axioms StrictHomogeneity.RealEmpty.internal_disjoint

#print axioms StrictHomogeneity.RealEmpty.internal_equino

#print axioms StrictHomogeneity.RealEmpty.internal_p_graph
#print axioms StrictHomogeneity.RealEmpty.internal_e_graph
