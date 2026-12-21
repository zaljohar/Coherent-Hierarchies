import StrictHomogeneity.EmptyRecoding

namespace StrictHomogeneity.RealEmpty
open DefinableMaps CoherentTagged Untagged Marked
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E)

theorem numeral_nat (n : ℕ) : E (numeral K n) (w K) := by
  induction n with
  | zero => exact K.natDomain.zero_mem
  | succ n ih => exact K.natDomain.succ_closed ih

noncomputable def e (n : ℕ) := code K (numeral K n) K.zero

theorem e_empty (n : ℕ) (x : M) : ¬ R K x (e K n) :=
  fun hx => K.zero_spec x (empty_code K (numeral_nat K n) ▸ hx)

theorem e_inj : Function.Injective (e K) :=
  fun _ _ hh => num_inj K (code_inj K (numeral_nat K _) K.natDomain.zero_mem hh).1

theorem e_ne_zero (n : ℕ) : e K n ≠ K.zero := code_ne_zero K _ _

noncomputable def baseTag (x : M) := pair K.pair K.zero (pair K.pair (buffer K) x)
noncomputable def baseMap (x : M) := g K (baseTag K x)

theorem baseInner_ne_zero (x : M) : pair K.pair (buffer K) x ≠ K.zero :=
  fun h => K.zero_spec _ (h ▸ (pair_mem K.pair _ _ _).2 (Or.inl rfl))

theorem fixed_pair_inj (b : M) : Function.Injective (pair K.pair b) := by
  intro x y h
  have hx := (pair_mem K.pair b y x).1 (h ▸ (pair_mem K.pair b x x).2 (Or.inr rfl))
  rcases hx with hx|hx
  · have hy := (pair_mem K.pair b x y).1 (h.symm ▸ (pair_mem K.pair b y y).2 (Or.inr rfl))
    rcases hy with hy|hy
    · exact hx.trans hy.symm
    · exact hy.symm
  · exact hx

theorem baseTag_inj : Function.Injective (baseTag K) :=
  (fixed_pair_inj K K.zero).comp (fixed_pair_inj K (buffer K))

theorem def_baseTag : DefMap E (baseTag K) := by
  apply def_congr (def_ex (def_and (def_pair K.pair K.ext (.constant (buffer K)) (.var 0) (.var 2))
    (def_pair K.pair K.ext (.constant K.zero) (.var 2) (.var 1))))
  intro v
  change (∃ z, pair K.pair (buffer K) (v 0) = z ∧ pair K.pair K.zero z = v 1) ↔ baseTag K (v 0) = v 1
  simp [baseTag]

theorem def_baseMap : DefMap E (baseMap K) := by
  apply def_congr (def_ex (def_and (def_rel_apply (def_baseTag K) (.var 0) (.var 2))
    (def_rel_apply (def_g K) (.var 2) (.var 1))))
  intro v
  change (∃ z, baseTag K (v 0) = z ∧ g K z = v 1) ↔ baseMap K (v 0) = v 1
  simp [baseMap]

theorem baseMap_inj : Function.Injective (baseMap K) := (g_inj K).comp (baseTag_inj K)
theorem baseMap_haszero (x : M) : R K K.zero (baseMap K x) :=
  (r_represent K _ _).2 ((pair_mem K.pair _ _ _).2 (Or.inl rfl))

noncomputable def nextMap (n : ℕ) (x : M) : M := by
  classical exact if x = K.zero then e K n else g K x

theorem def_nextMap (n : ℕ) : DefMap E (nextMap K n) := by
  apply def_congr (def_or (def_and (def_eq (.var 0) (.constant K.zero))
    (def_eq (.constant (e K n)) (.var 1)))
    (def_and (def_not (def_eq (.var 0) (.constant K.zero))) (def_g K)))
  intro v
  classical
  change ((v 0 = K.zero ∧ e K n = v 1) ∨ (v 0 ≠ K.zero ∧ g K (v 0) = v 1)) ↔ _
  by_cases hx : v 0 = K.zero <;> simp [nextMap,hx]

theorem nextMap_payload (n : ℕ) (x : M) : h K (nextMap K n x) = x := by
  classical
  by_cases hx : x = K.zero
  · simp [nextMap,hx,e,empty_code K (numeral_nat K n)]
  · simp [nextMap,hx,h_g]

theorem nextMap_inj (n : ℕ) : Function.Injective (nextMap K n) := by
  intro x y he
  have hh := congrArg (h K) he
  simpa only [nextMap_payload] using hh

noncomputable def T (a : M) : ℕ → M
  | 0 => img K (baseMap K) (def_baseMap K) a
  | n+1 => img K (nextMap K n) (def_nextMap K n) (full K (T a n))

noncomputable def P (a : M) (n : ℕ) := g K (T K a n)

theorem P_mem (a : M) (n : ℕ) (x : M) : R K x (P K a n) ↔ E x (T K a n) :=
  r_represent K _ _

theorem tier (a : M) (n : ℕ) (y : M) :
    R K y (P K a (n+1)) ↔
      ((∃ x, R K x y) ∧ ∀ x, R K x y → R K x (P K a n)) ∨ y = e K n := by
  rw [P_mem,T,img_mem K _ _ _ _]
  constructor
  · rintro ⟨z,hz,rfl⟩
    classical
    by_cases h0 : z = K.zero
    · exact Or.inr (by simp [nextMap,h0])
    · apply Or.inl
      have hn : ∃ x, E x z := by
        by_contra hh
        exact h0 (K.ext _ _ (fun x => iff_of_false (fun hx => hh ⟨x,hx⟩) (K.zero_spec x)))
      refine ⟨?_,fun x hx => (P_mem K _ _ _).2 ((full_spec K _ _).1 hz x ?_)⟩
      · obtain ⟨x,hx⟩ := hn
        exact ⟨x,by simpa [R,nextMap_payload] using hx⟩
      · simpa [R,nextMap_payload] using hx
  · rintro (⟨hn,hs⟩|rfl)
    · have h0 : h K y ≠ K.zero := fun he => hn.elim (fun x hx => K.zero_spec x (he ▸ hx))
      refine ⟨h K y,(full_spec K _ _).2 (fun x hx => (P_mem K _ _ _).1 (hs x hx)),?_⟩
      classical
      simpa [nextMap,h0] using g_h K h0
    · exact ⟨K.zero,(full_spec K _ _).2 (fun x hx => False.elim (K.zero_spec x hx)),by simp [nextMap]⟩

theorem base_has_zero {a y : M} (hy : R K y (P K a 0)) : R K K.zero y := by
  obtain ⟨x,hx,rfl⟩ := (img_mem K _ _ _ _).1 ((P_mem K _ _ _).1 hy)
  exact baseMap_haszero K x

theorem zero_not_tier (a : M) (n : ℕ) : ¬ R K K.zero (P K a n) := by
  intro hz
  cases n with
  | zero =>
    have hh : E K.zero (h K K.zero) := base_has_zero K hz
    rw [h_zero K] at hh
    exact K.zero_spec K.zero hh
  | succ n =>
    rcases (tier K _ _ _).1 hz with ⟨⟨x,hx⟩,_⟩|he
    · exact K.zero_spec x (h_zero K ▸ hx)
    · exact e_ne_zero K n he.symm

theorem disjoint (a : M) (i j : ℕ) (hij : i < j) :
    ∀ y, R K y (P K a i) → ¬ R K y (P K a j) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    intro y hy hz
    cases i with
    | zero =>
      rcases (tier K _ _ _).1 hz with ⟨_,hs⟩|he
      · exact zero_not_tier K a j (hs _ (base_has_zero K hy))
      · exact e_empty K j _ (he ▸ base_has_zero K hy)
    | succ i =>
      rcases (tier K _ _ _).1 hy with ⟨⟨x,hx⟩,hs⟩|he <;>
        rcases (tier K _ _ _).1 hz with ⟨⟨z,hz⟩,ht⟩|hf
      · exact ih i (by omega) x (hs x hx) (ht x hx)
      · exact e_empty K j x (hf ▸ hx)
      · exact e_empty K i z (he ▸ hz)
      · have heq := e_inj K (he.symm.trans hf)
        omega

variable (H : WeakBoffa.Ascending E)

noncomputable def recodes : (n : ℕ) → InternalBijection E (H.B n) (T K (H.B 0) n)
  | 0 => imgBij K _ _ _ (fun x y _ _ h => baseMap_inj K h)
  | n+1 => (WeakBoffa.powerLift K.ext K.sep (H.power n) (full_spec K _) (recodes n)).trans
    (imgBij K _ _ _ (fun x y _ _ h => nextMap_inj K n h))

theorem recodes_mem (n : ℕ) (x : H.Carrier n) (y : H.Carrier (n+1)) :
    R K ((recodes K H n).equiv x).val ((recodes K H (n+1)).equiv y).val ↔ E x.val y.val := by
  let J := WeakBoffa.powerLift K.ext K.sep (H.power n) (full_spec K _) (recodes K H n)
  change E ((recodes K H n).equiv x).val (h K (nextMap K n (J.equiv y).val)) ↔ _
  rw [nextMap_payload]
  exact WeakBoffa.powerLift_mem K.ext K.sep (H.power n) (full_spec K _) (recodes K H n) y x

def tierEquiv (n : ℕ) : {x // R K x (P K (H.B 0) n)} ≃ {x // E x (T K (H.B 0) n)} :=
  ⟨fun x => ⟨x.val,(P_mem K _ _ _).1 x.property⟩,fun x => ⟨x.val,(P_mem K _ _ _).2 x.property⟩,
    fun _ => rfl,fun _ => rfl⟩

noncomputable def rec (n : ℕ) : H.Carrier n ≃ {x // R K x (P K (H.B 0) n)} :=
  (recodes K H n).equiv.trans (tierEquiv K H n).symm

noncomputable def steps (n : ℕ) :
    {x // R K x (P K (H.B 0) n)} ≃ {x // R K x (P K (H.B 0) (n+1))} :=
  (rec K H n).symm.trans ((H.step n).trans (rec K H (n+1)))


theorem steps_coherent (n : ℕ) (x : {x // R K x (P K (H.B 0) n)})
    (y : {y // R K y (P K (H.B 0) (n+1))}) :
    R K (steps K H n x).val (steps K H (n+1) y).val ↔ R K x.val y.val := by
  obtain ⟨x,rfl⟩ := (rec K H n).surjective x
  obtain ⟨y,rfl⟩ := (rec K H (n+1)).surjective y
  simp only [steps,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact (recodes_mem K H (n+1) (H.step n x) (H.step (n+1) y)).trans
    ((H.coherent n x y).trans (recodes_mem K H n x y).symm)

noncomputable def singleF (x : M) : M := by
  classical
  if h : ∃ n, R K x (P K (H.B 0) n) then
    exact (steps K H (Classical.choose h) ⟨x,Classical.choose_spec h⟩).val
  else exact x

theorem singleF_step (n : ℕ) (x : {x // R K x (P K (H.B 0) n)}) :
    singleF K H x.val = (steps K H n x).val := by
  classical
  unfold singleF
  let hx : ∃ n, R K x.val (P K (H.B 0) n) := ⟨n,x.property⟩
  rw [dif_pos hx]
  have he : Classical.choose hx = n := by
    rcases lt_trichotomy (Classical.choose hx) n with hh|hh|hh
    · exact False.elim (disjoint K _ _ _ hh _ (Classical.choose_spec hx) x.property)
    · exact hh
    · exact False.elim (disjoint K _ _ _ hh _ x.property (Classical.choose_spec hx))
  have aux (m : ℕ) (hm : R K x.val (P K (H.B 0) m)) (hh : m = n) :
      (steps K H m ⟨x.val,hm⟩).val = (steps K H n x).val := by
    subst m
    rfl
  exact aux _ _ he

theorem coherence (n : ℕ) (y : M) (hy : R K y (P K (H.B 0) (n+1))) (u : M) :
    R K u (singleF K H y) ↔ ∃ x, R K x y ∧ singleF K H x = u := by
  rw [singleF_step K H (n+1) ⟨y,hy⟩]
  let Y := steps K H (n+1) ⟨y,hy⟩
  constructor
  · intro hu
    have hut : R K u (P K (H.B 0) (n+1)) := by
      rcases (tier K _ _ _).1 Y.property with ⟨_,ht⟩|he
      · exact ht u hu
      · exact False.elim (e_empty K _ _ (he ▸ hu))
    obtain ⟨x,hx⟩ := (steps K H n).surjective ⟨u,hut⟩
    refine ⟨x.val,(steps_coherent K H n x ⟨y,hy⟩).1 ?_,(singleF_step K H n x).trans (congrArg Subtype.val hx)⟩
    rw [hx]
    exact hu
  · rintro ⟨x,hx,he⟩
    have hxt : R K x (P K (H.B 0) n) := by
      rcases (tier K _ _ _).1 hy with ⟨_,ht⟩|hh
      · exact ht x hx
      · exact False.elim (e_empty K _ _ (hh ▸ hx))
    rw [singleF_step K H n ⟨x,hxt⟩] at he
    rw [← he]
    exact (steps_coherent K H n ⟨x,hxt⟩ ⟨y,hy⟩).2 hx

end StrictHomogeneity.RealEmpty
