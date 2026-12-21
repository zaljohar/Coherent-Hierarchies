import StrictHomogeneity.MarkedConstruction

namespace StrictHomogeneity.RealEmpty
open DefinableMaps CoherentTagged Untagged Marked
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E)

noncomputable def w := K.natDomain.w
/-- A transitive buffer enclosing the chosen source bound and all naturals. -/
noncomputable def buffer := Classical.choose (K.union (pair K.pair K.bound (w K)))
theorem buffer_mem (x : M) : E x (buffer K) ↔ E x K.bound ∨ E x (w K) := by
  rw [buffer,Classical.choose_spec (K.union (pair K.pair K.bound (w K))) x]
  constructor
  · rintro ⟨y,hy,hx⟩
    rcases (pair_mem K.pair _ _ y).1 hy with rfl|rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (h|h)
    · exact ⟨K.bound,(pair_mem K.pair _ _ _).2 (Or.inl rfl),h⟩
    · exact ⟨w K,(pair_mem K.pair _ _ _).2 (Or.inr rfl),h⟩

theorem trans_w {x y : M} (hx : E x (w K)) (hy : E y x) : E y (w K) :=
  K.natDomain.members_nat hx y hy
theorem buffer_trans {x y : M} (hx : E x (buffer K)) (hy : E y x) : E y (buffer K) :=
  (buffer_mem K y).2 (((buffer_mem K x).1 hx).elim
    (fun h => Or.inl (K.bound_trans x y h hy)) (fun h => Or.inr (trans_w K h hy)))

theorem trans_power {a : M} (ha : ∀ x y, E x a → E y x → E y a) :
    ∀ x y, E x (full K a) → E y x → E y (full K a) := by
  intro x y hx hy
  exact (full_spec K _ _).2 (fun z hz => ha y z ((full_spec K _ _).1 hx y hy) hz)

noncomputable def bufferPlus := K.succ (buffer K)
noncomputable def safe := full K (bufferPlus K)
noncomputable def L := full K (safe K)

theorem bufferPlus_trans : ∀ x y, E x (bufferPlus K) → E y x → E y (bufferPlus K) := by
  intro x y hx hy
  apply (K.succ_mem _ _).2
  rcases (K.succ_mem _ _).1 hx with h|rfl
  · exact Or.inl (buffer_trans K h hy)
  · exact Or.inl hy

theorem safe_trans : ∀ x y, E x (safe K) → E y x → E y (safe K) :=
  trans_power K (bufferPlus_trans K)
theorem L_trans : ∀ x y, E x (L K) → E y x → E y (L K) :=
  trans_power K (safe_trans K)

theorem nat_in_bufferPlus {x : M} (hx : E x (w K)) : E x (bufferPlus K) :=
  (K.succ_mem _ _).2 (Or.inl ((buffer_mem K x).2 (Or.inr hx)))
theorem safe_in_L {x : M} (hx : E x (safe K)) : E x (L K) :=
  (full_spec K _ _).2 (fun y hy => safe_trans K x y hx hy)
theorem bufferPlus_in_safe {x : M} (hx : E x (bufferPlus K)) : E x (safe K) :=
  (full_spec K _ _).2 (fun y hy => bufferPlus_trans K x y hx hy)
theorem w_in_L : E (w K) (L K) :=
  (full_spec K _ _).2 (fun x hx => bufferPlus_in_safe K (nat_in_bufferPlus K hx))
theorem nat_in_L {n : M} (hn : E n (w K)) : E n (L K) :=
  safe_in_L K (bufferPlus_in_safe K (nat_in_bufferPlus K hn))

theorem ord_in_L {n m : M} (hn : E n (w K)) (hm : E m (w K)) :
    E (ordered K.pair n m) (L K) := by
  apply (full_spec K _ _).2
  intro x hx
  rcases (pair_mem K.pair _ _ _).1 hx with h|h
  · rw [h]
    exact (full_spec K _ _).2 (fun y hy => ((sing_mem K.pair _ _).1 hy).symm ▸ nat_in_bufferPlus K hn)
  · rw [h]
    exact (full_spec K _ _).2 (fun y hy => ((pair_mem K.pair _ _ _).1 hy).elim
      (fun h => h.symm ▸ nat_in_bufferPlus K hn) (fun h => h.symm ▸ nat_in_bufferPlus K hm))

noncomputable def code (n m : M) := pair K.pair (L K) (ordered K.pair n m)

theorem code_ne_zero (n m : M) : code K n m ≠ K.zero :=
  by
  intro he
  have hm : E (L K) (code K n m) := (pair_mem K.pair _ _ _).2 (Or.inl rfl)
  exact K.zero_spec _ (he ▸ hm)

theorem code_out {n m : M} : ¬ E (code K n m) (L K) :=
  fun h => K.no_self _ (L_trans K _ _ h
    ((pair_mem K.pair _ _ _).2 (Or.inl rfl)))

theorem code_ne_L (n m : M) : code K n m ≠ L K :=
  by
  intro he
  have hm : E (L K) (code K n m) := (pair_mem K.pair _ _ _).2 (Or.inl rfl)
  exact K.no_self _ (he ▸ hm)

theorem code_inj {n m n' m' : M} (hn : E n (w K)) (hm : E m (w K))
    (h : code K n m = code K n' m') : n = n' ∧ m = m' := by
  have hm0 : E (ordered K.pair n m) (code K n m) := (pair_mem K.pair _ _ _).2 (Or.inr rfl)
  have hh := (pair_mem K.pair (L K) (ordered K.pair n' m') (ordered K.pair n m)).1
    (show E (ordered K.pair n m) (code K n' m') from h ▸ hm0)
  have he := hh.resolve_left (fun h => K.no_self _ (h ▸ ord_in_L K hn hm))
  have he' := ordered_injective K.pair (a₁ := (n,m)) (a₂ := (n',m')) he
  exact ⟨congrArg Prod.fst he',congrArg Prod.snd he'⟩

def C (x : M) : Prop := ∃ n, E n (w K) ∧ ∃ m, E m (w K) ∧ x = code K n m

def graph (x y : M) : Prop :=
  (∃ n, E n (w K) ∧ ∃ m, E m (w K) ∧ x = code K n m ∧ y = code K n (K.succ m)) ∨
    (¬ C K x ∧ y = x)

theorem graph_unique (x : M) : ∃! y, graph K x y := by
  classical
  by_cases hx : C K x
  · obtain ⟨n,hn,m,hm,rfl⟩ := hx
    refine ⟨code K n (K.succ m),Or.inl ⟨n,hn,m,hm,rfl,rfl⟩,?_⟩
    intro y hy
    rcases hy with ⟨a,ha,b,hb,he,rfl⟩|⟨hh,_⟩
    · obtain ⟨rfl,rfl⟩ := code_inj K hn hm he
      rfl
    · exact False.elim (hh ⟨n,hn,m,hm,rfl⟩)
  · refine ⟨x,Or.inr ⟨hx,rfl⟩,?_⟩
    intro y hy
    rcases hy with ⟨n,hn,m,hm,he,_⟩|⟨_,he⟩
    · exact False.elim (hx ⟨n,hn,m,hm,he⟩)
    · exact he

noncomputable def g (x : M) := Classical.choose (graph_unique K x)
theorem g_spec (x y : M) : g K x = y ↔ graph K x y := by
  have h := Classical.choose_spec (graph_unique K x)
  exact ⟨fun he => he ▸ h.1,fun hy => (h.2 y hy).symm⟩

theorem g_other {x : M} (hx : ¬ C K x) : g K x = x := (g_spec K _ _).2 (Or.inr ⟨hx,rfl⟩)
theorem g_code {n m : M} (hn : E n (w K)) (hm : E m (w K)) :
    g K (code K n m) = code K n (K.succ m) := (g_spec K _ _).2 (Or.inl ⟨n,hn,m,hm,rfl,rfl⟩)

theorem g_inj : Function.Injective (g K) := by
  intro x y h
  have hx := (g_spec K x _).1 rfl
  have hy := (g_spec K y _).1 rfl
  rw [h] at hx
  rcases hx with ⟨n,hn,m,hm,rfl,hx⟩|⟨hx,hx'⟩ <;>
    rcases hy with ⟨a,ha,b,hb,rfl,hy⟩|⟨hy,hy'⟩
  · obtain ⟨he,hf⟩ := code_inj K hn (K.natDomain.succ_closed hm) (hx.symm.trans hy)
    rw [he,K.succ_injective hf]
  · exact False.elim (hy ⟨n,hn,K.succ m,K.natDomain.succ_closed hm,hy'.symm.trans hx⟩)
  · exact False.elim (hx ⟨a,ha,K.succ b,K.natDomain.succ_closed hb,hx'.symm.trans hy⟩)
  · exact hx'.symm.trans hy'

noncomputable def h (y : M) : M := by
  classical
  exact if p : ∃ x, g K x = y then Classical.choose p else K.zero

theorem h_g (x : M) : h K (g K x) = x := by
  classical
  unfold h
  let hx : ∃ x', g K x' = g K x := ⟨x,rfl⟩
  rw [dif_pos hx]
  exact g_inj K (Classical.choose_spec hx)

theorem g_h {y : M} (hy : h K y ≠ K.zero) : g K (h K y) = y := by
  classical
  unfold h at *
  split at hy <;> rename_i hp
  · rw [dif_pos hp]
    exact Classical.choose_spec hp
  · exact False.elim (hy rfl)

theorem empty_code {n : M} (hn : E n (w K)) : h K (code K n K.zero) = K.zero := by
  classical
  unfold h
  apply dif_neg
  rintro ⟨x,hx⟩
  rcases (g_spec K _ _).1 hx with ⟨a,ha,b,hb,_,he⟩|⟨hh,he⟩
  · have hs := (code_inj K hn K.natDomain.zero_mem he).2
    exact K.succ_ne_zero b hs.symm
  · exact hh ⟨n,hn,K.zero,K.natDomain.zero_mem,he.symm⟩

theorem h_fixed {x : M} (hx : ¬ C K x) : h K x = x := by
  calc
    h K x = h K (g K x) := congrArg (h K) (g_other K hx).symm
    _ = x := h_g K x

def R (x y : M) : Prop := E x (h K y)

theorem r_ext (a b : M) (ha : ∃ x, R K x a) (hh : ∀ x, R K x a ↔ R K x b) : a = b := by
  have he := K.ext _ _ hh
  have hn : h K a ≠ K.zero := fun h => ha.elim (fun x hx => K.zero_spec x (h ▸ hx))
  have hn' : h K b ≠ K.zero := he ▸ hn
  exact (g_h K hn).symm.trans ((congrArg (g K) he).trans (g_h K hn'))

theorem r_represent (a : M) : ∀ x, R K x (g K a) ↔ E x a := by
  intro x
  simp [R,h_g]


theorem def_code : Def E (fun v : Fin 3 → M => code K (v 0) (v 1) = v 2) := by
  apply def_congr (def_ex (def_and (def_ordered K.pair K.ext (.var 0) (.var 1) (.var 3))
    (def_pair K.pair K.ext (.constant (L K)) (.var 3) (.var 2))))
  intro v
  change (∃ q, ordered K.pair (v 0) (v 1) = q ∧ pair K.pair (L K) q = v 2) ↔ _
  simp [code]

theorem def_C : Def E (fun v : Fin 1 → M => C K (v 0)) := by
  apply def_congr (def_ex (def_and (def_mem (.var 1) (.constant (w K)))
    (def_ex (def_and (def_mem (.var 2) (.constant (w K)))
      (def_subst (def_code K) ![.var 1,.var 2,.var 0])))))
  intro v
  change (∃ n, E n (w K) ∧ ∃ m, E m (w K) ∧ code K n m = v 0) ↔ _
  simp only [C,eq_comm]

theorem def_g : DefMap E (g K) := by
  apply def_congr (def_or
    (def_ex (def_and (def_mem (.var 2) (.constant (w K)))
      (def_ex (def_and (def_mem (.var 3) (.constant (w K))) (def_and
      (def_subst (def_code K) ![.var 2,.var 3,.var 0])
      (def_ex (def_and (K.def_succ (.var 3) (.var 4))
        (def_subst (def_code K) ![.var 2,.var 4,.var 1]))))))))
    (def_and (def_not (def_subst (def_C K) ![.var 0])) (def_eq (.var 1) (.var 0))))
  intro v
  change ((∃ n, E n (w K) ∧ ∃ m, E m (w K) ∧ code K n m = v 0 ∧
      ∃ q, K.succ m = q ∧ code K n q = v 1) ∨ (¬ C K (v 0) ∧ v 1 = v 0)) ↔ g K (v 0) = v 1
  rw [g_spec]
  simp [graph,eq_comm]

theorem def_h : DefMap E (h K) := by
  apply def_congr (def_or (def_rel_apply (def_g K) (.var 1) (.var 0))
    (def_and (def_eq (.var 1) (.constant K.zero))
      (def_not (def_ex (def_rel_apply (def_g K) (.var 2) (.var 0))))))
  intro v
  change (g K (v 1) = v 0 ∨ (v 1 = K.zero ∧ ¬ ∃ q, g K q = v 0)) ↔ h K (v 0) = v 1
  classical
  by_cases hx : ∃ q, g K q = v 0
  · obtain ⟨q,hq⟩ := hx
    rw [← hq,h_g]
    exact ⟨fun he => he.elim (fun hh => (g_inj K hh).symm) (fun hh => False.elim (hh.2 ⟨q,rfl⟩)),
      fun he => Or.inl (congrArg (g K) he.symm)⟩
  · unfold h
    rw [dif_neg hx]
    exact ⟨fun he => he.elim (fun hh => False.elim (hx ⟨_,hh⟩)) (fun hh => hh.1.symm),
      fun he => Or.inr ⟨he.symm,hx⟩⟩

theorem def_R : DefRel E (R K) := by
  apply def_congr (def_ex (def_and (def_rel_apply (def_h K) (.var 1) (.var 2))
    (def_mem (.var 0) (.var 2))))
  intro v
  change (∃ q, h K (v 1) = q ∧ E (v 0) q) ↔ R K (v 0) (v 1)
  simp [R]

theorem def_translate {n : ℕ} (φ : Fml M n) : Def E (fun v => φ.eval (R K) id v) := by
  induction φ with
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | equal a b => exact def_eq a b
  | mem a b => exact def_rel_apply (def_R K) a b
  | imp a b ia ib => exact def_imp ia ib
  | all a ia => exact def_all ia

theorem r_separate (φ : Fml M 1) (a : M) :
    ∃ b, ∀ x, R K x b ↔ R K x a ∧ φ.eval (R K) id ![x] := by
  have hd : Def E (fun v : Fin 1 → M => φ.eval (R K) id ![v 0]) := by
    apply def_congr (def_translate K φ)
    intro v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    exact congrArg (φ.eval (R K) id) hv |>.to_iff
  obtain ⟨p,hp⟩ := separate_def K.sep (p := fun x => φ.eval (R K) id ![x]) hd (h K a)
  exact ⟨g K p,fun x => (r_represent K p x).trans (hp x)⟩

theorem r_pair : HasPairs (R K) := by
  intro a b
  exact ⟨g K (pair K.pair a b),fun x => (r_represent K _ _).trans (pair_mem K.pair a b x)⟩

theorem r_union : HasUnions (R K) := by
  intro a
  obtain ⟨b,hb⟩ := image_exists K.rep (def_h K) (h K a)
  obtain ⟨c,hc⟩ := K.union b
  refine ⟨g K c,fun x => (r_represent K _ _).trans ?_⟩
  change E x c ↔ ∃ y, R K y a ∧ R K x y
  rw [hc]
  constructor
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨z,hz,rfl⟩ := (hb y).1 hy
    exact ⟨z,hz,hxy⟩
  · rintro ⟨y,hy,hxy⟩
    exact ⟨h K y,(hb _).2 ⟨y,hy,rfl⟩,hxy⟩


theorem h_zero : h K K.zero = K.zero := h_fixed K (fun ⟨n,hn,m,hm,he⟩ => code_ne_zero K n m he.symm)

theorem empty_iff (y : M) : h K y = K.zero ↔
    y = K.zero ∨ ∃ n, E n (w K) ∧ y = code K n K.zero := by
  classical
  constructor
  · intro hy
    by_cases hc : C K y
    · obtain ⟨n,hn,m,hm,rfl⟩ := hc
      rcases K.natDomain.cases_nat hm with rfl|⟨q,hq,rfl⟩
      · exact Or.inr ⟨n,hn,rfl⟩
      · rw [← g_code K hn hq,h_g] at hy
        exact False.elim (code_ne_zero K n q hy)
    · exact Or.inl ((h_fixed K hc).symm.trans hy)
  · rintro (rfl|⟨n,hn,rfl⟩)
    · exact h_zero K
    · exact empty_code K hn

theorem def_atomCode : DefMap E (fun n => code K n K.zero) :=
  def_subst (def_code K) ![.var 0,.constant K.zero,.var 1]

noncomputable def atoms := K.adj (img K _ (def_atomCode K) (w K)) K.zero

theorem atoms_mem (y : M) : E y (atoms K) ↔ h K y = K.zero := by
  rw [atoms,K.adj_mem,img_mem K _ _ _ _,empty_iff K]
  constructor
  · rintro (⟨n,hn,he⟩|rfl)
    · exact Or.inr ⟨n,hn,he.symm⟩
    · exact Or.inl rfl
  · rintro (rfl|⟨n,hn,he⟩)
    · exact Or.inr rfl
    · exact Or.inl ⟨n,hn,he.symm⟩

theorem r_power : HasPowerSets (R K) := by
  intro a
  let b := img K (g K) (def_g K) (full K (h K a))
  obtain ⟨c,hc⟩ := K.union (pair K.pair (atoms K) b)
  refine ⟨g K c,fun y => (r_represent K _ _).trans ?_⟩
  have hc' : E y c ↔ E y (atoms K) ∨ E y b := by
    rw [hc]
    exact ⟨fun ⟨v,hv,hy⟩ => ((pair_mem K.pair _ _ _).1 hv).elim
      (fun he => Or.inl (he ▸ hy)) (fun he => Or.inr (he ▸ hy)),
      fun h => h.elim (fun hy => ⟨_,(pair_mem K.pair _ _ _).2 (Or.inl rfl),hy⟩)
        (fun hy => ⟨_,(pair_mem K.pair _ _ _).2 (Or.inr rfl),hy⟩)⟩
  rw [hc',atoms_mem K y]
  change (h K y = K.zero ∨ E y b) ↔ ∀ x, E x (h K y) → E x (h K a)
  constructor
  · rintro (he|hy) x hx
    · exact False.elim (K.zero_spec x (he ▸ hx))
    · obtain ⟨z,hz,rfl⟩ := (img_mem K _ _ _ _).1 hy
      rw [h_g] at hx
      exact (full_spec K _ _).1 hz x hx
  · intro hy
    by_cases he : h K y = K.zero
    · exact Or.inl he
    · exact Or.inr ((img_mem K _ _ _ _).2 ⟨h K y,(full_spec K _ _).2 hy,g_h K he⟩)

noncomputable def lower := K.succ (L K)

theorem lower_noC {x : M} (hx : E x (lower K)) : ¬ C K x := by
  rintro ⟨n,hn,m,hm,rfl⟩
  exact ((K.succ_mem _ _).1 hx).elim (code_out K) (code_ne_L K _ _)

theorem lower_trans {x y : M} (hx : E x (lower K)) (hy : E y x) : E y (lower K) := by
  apply (K.succ_mem _ _).2
  rcases (K.succ_mem _ _).1 hx with hx|rfl
  · exact Or.inl (L_trans K _ _ hx hy)
  · exact Or.inl hy

theorem changed_lower {x y : M} (hx : h K x ≠ x) (hy : R K y x) : E y (lower K) := by
  classical
  have hc : C K x := by by_contra hn; exact hx (h_fixed K hn)
  obtain ⟨n,hn,m,hm,rfl⟩ := hc
  rcases K.natDomain.cases_nat hm with rfl|⟨q,hq,rfl⟩
  · exact False.elim (K.zero_spec y (empty_code K hn ▸ hy))
  · change E y (h K (code K n (K.succ q))) at hy
    rw [← g_code K hn hq,h_g] at hy
    rcases (pair_mem K.pair _ _ _).1 hy with rfl|rfl
    · exact (K.succ_mem _ _).2 (Or.inr rfl)
    · exact (K.succ_mem _ _).2 (Or.inl (ord_in_L K hn hq))

theorem r_foundation (a : M) (ha : ∃ x, R K x a) :
    ∃ y, R K y a ∧ ∀ x, R K x y → ¬ R K x a := by
  classical
  obtain ⟨b,hb⟩ := separate_def K.sep (p := fun x => E x (lower K))
    (def_mem (.var 0) (.constant (lower K))) (h K a)
  by_cases hne : ∃ x, E x b
  · obtain ⟨y,hy,hm⟩ := K.foundation b hne
    have hy' := (hb y).1 hy
    refine ⟨y,hy'.1,fun x hx hxa => ?_⟩
    change E x (h K y) at hx
    rw [h_fixed K (lower_noC K hy'.2)] at hx
    exact hm x hx ((hb x).2 ⟨hxa,lower_trans K hy'.2 hx⟩)
  · obtain ⟨y,hy,hm⟩ := K.foundation (h K a) ha
    refine ⟨y,hy,fun x hx hxa => ?_⟩
    by_cases he : h K y = y
    · exact hm x (he ▸ hx) hxa
    · exact hne ⟨x,(hb x).2 ⟨hxa,changed_lower K he hx⟩⟩

theorem r_infinity : ∃ a, (∃ e, (∀ x, ¬ R K x e) ∧ R K e a) ∧
    ∀ x, R K x a → ∃ y, R K y a ∧ Successor (R K) x y := by
  refine ⟨g K (w K),⟨K.zero,fun x hx => K.zero_spec x (h_zero K ▸ hx),
    (r_represent K _ _).2 K.natDomain.zero_mem⟩,?_⟩
  intro x hx
  have hx' := (r_represent K _ _).1 hx
  have hy := K.natDomain.succ_closed hx'
  refine ⟨K.succ x,(r_represent K _ _).2 hy,fun z => ?_⟩
  change E z (h K (K.succ x)) ↔ E z (h K x) ∨ z = x
  rw [h_fixed K (lower_noC K ((K.succ_mem _ _).2 (Or.inl (nat_in_L K hx')))),
      h_fixed K (lower_noC K ((K.succ_mem _ _).2 (Or.inl (nat_in_L K hy))))]
  exact K.succ_mem x z


theorem r_sep : PureSeparation (R K) := by
  intro n φ a v
  let ψ := φ.mapConsts (Empty.elim : Empty → M)
  let s : Fin (n+1) → Atom M 1 := Fin.lastCases (.var 0) (fun i => .constant (v i))
  obtain ⟨b,hb⟩ := r_separate K (substFml ψ s) a
  refine ⟨b,fun x => ?_⟩
  rw [hb x,eval_substFml,Fml.eval_mapConsts]
  have hw : (fun i => (s i).eval id ![x]) = Fin.snoc v x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [s,Atom.eval]
  rw [hw]
  rfl

theorem r_rep {k : ℕ} (φ : Fml Empty (k+2)) (p : Fin k → M) (a : M)
    (hf : ∀ x, R K x a → ∃! y, φ.eval (R K) Empty.elim (Fin.snoc (Fin.snoc p x) y)) :
    ∃ b, ∀ y, R K y b ↔ ∃ x, R K x a ∧ φ.eval (R K) Empty.elim (Fin.snoc (Fin.snoc p x) y) := by
  let ψ := φ.mapConsts (Empty.elim : Empty → M)
  let s : Fin (k+2) → Atom M 2 := Fin.lastCases (.var 1)
    (Fin.lastCases (.var 0) (fun i => .constant (p i)))
  have hd : Def E (fun v : Fin 2 → M => φ.eval (R K) Empty.elim (Fin.snoc (Fin.snoc p (v 0)) (v 1))) := by
    apply def_congr (def_subst (def_translate K ψ) s)
    intro v
    rw [Fml.eval_mapConsts]
    have hw : (fun i => (s i).eval id v) = Fin.snoc (Fin.snoc p (v 0)) (v 1) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [s,Atom.eval]
      · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [s,Atom.eval]
    rw [hw]
    rfl
  have hd' := def_or (def_and (def_mem (.var 0) (.constant (h K a))) hd)
    (def_and (def_not (def_mem (.var 0) (.constant (h K a)))) (def_eq (.var 1) (.constant K.zero)))
  obtain ⟨θ,hθ⟩ := hd'
  have hfun : ∀ x, ∃! y, θ.eval E id ![x,y] := by
    intro x
    classical
    by_cases hx : R K x a
    · obtain ⟨y,hy,hu⟩ := hf x hx
      exact ⟨y,(hθ _).2 (Or.inl ⟨hx,hy⟩),fun z hz =>
        ((hθ ![x,z]).1 hz).elim (fun hh => hu z hh.2) (fun hh => False.elim (hh.1 hx))⟩
    · exact ⟨K.zero,(hθ _).2 (Or.inr ⟨hx,rfl⟩),fun z hz =>
        ((hθ ![x,z]).1 hz).elim (fun hh => False.elim (hx hh.1)) And.right⟩
  obtain ⟨b,hb⟩ := K.rep θ hfun (h K a)
  refine ⟨g K b,fun y => (r_represent K _ _).trans ((hb y).trans ?_)⟩
  constructor
  · rintro ⟨x,hx,hxy⟩
    exact ⟨x,hx,((hθ ![x,y]).1 hxy).elim And.right (fun hh => False.elim (hh.1 hx))⟩
  · rintro ⟨x,hx,hxy⟩
    exact ⟨x,hx,(hθ ![x,y]).2 (Or.inl ⟨hx,hxy⟩)⟩

end StrictHomogeneity.RealEmpty
