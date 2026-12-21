import StrictHomogeneity.InternalTCConsistency
import StrictHomogeneity.Equivalence

namespace StrictHomogeneity.RealEmpty.IntegerHierarchy
open FirstOrder Language DefinableMaps ExactFO
open CoherentTagged (Successor NFModel)
open InternalTCObstruction (Desc descF eval_descF)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

inductive Name where
  | zero
  | tier : ℤ → Name
  | marker : ℤ → Name

abbrev L := ExactFO.lang Name
abbrev A (n : ℕ) := BF Name n
abbrev T (n : ℕ) := Tm Name n

def p {n : ℕ} (i : ℤ) : T n := c (.tier i)
def e {n : ℕ} (i : ℤ) : T n := c (.marker i)
def z {n : ℕ} : T n := c .zero

def nonemptyFO {n : ℕ} (x : T n) : A n := (mem (v (Fin.last n)) (wk x)).ex

inductive Clause where
  | ambient (φ : Fml Empty 0) (h : Exact.Ambient φ)
  | zero
  | ext
  | infinity
  | empty (i : ℤ)
  | marker (i : ℤ)
  | distinctZero (i : ℤ)
  | distinct (i j : ℤ) (h : i ≠ j)
  | power (i : ℤ)
  | zeroOutside (i : ℤ)
  | tc (i : ℤ)
  | disjoint (i j : ℤ) (h : i ≠ j)
  | shiftTier (i : ℤ)
  | range (i : ℤ)
  | inject (i : ℤ)
  | surject (i : ℤ)
  | coherence (i : ℤ)

def formula : Clause → A 0
  | .ambient φ _ => pure φ
  | .zero => (nonemptyFO z).not
  | .ext => .all (.all (.imp (nonemptyFO (v 0) ⊓ .all ((mem (v 2) (v 0)).iff (mem (v 2) (v 1)))) (eq (v 0) (v 1))))
  | .infinity => .ex (mem z (v 0) ⊓ (.all ((mem (v 1) (v 0)).imp (.ex (mem (v 2) (v 0) ⊓ successorFO (v 1) (v 2))))))
  | .empty i => (nonemptyFO (e i)).not
  | .marker i => mem (e i) (p i)
  | .distinctZero i => (eq (e i) z).not
  | .distinct i j _ => (eq (e i) (e j)).not
  | .power i => .all ((mem (v 0) (p (i+1))).iff ((nonemptyFO (v 0) ⊓ subFO (v 0) (p i)) ⊔ eq (v 0) (e (i+1))))
  | .zeroOutside i => (mem z (p i)).not
  | .tc i => .all (.all ((mem (v 0) (p i) ⊓ compileAt (descF (.var 1) (.var 0)) ![v 0,v 1]).imp (mem (v 1) (p i)).not))
  | .disjoint i j _ => .all ((mem (v 0) (p i)).imp (mem (v 0) (p j)).not)
  | .shiftTier i => eq (f (p i)) (p (i+1))
  | .range i => .all ((mem (v 0) (p i)).imp (mem (f (v 0)) (p (i+1))))
  | .inject i => .all (.all ((mem (v 0) (p i) ⊓ mem (v 1) (p i) ⊓ eq (f (v 0)) (f (v 1))).imp (eq (v 0) (v 1))))
  | .surject i => .all ((mem (v 0) (p (i+1))).imp (.ex (mem (v 1) (p i) ⊓ eq (f (v 1)) (v 0))))
  | .coherence i => .all ((mem (v 0) (p i)).imp (.all ((mem (v 1) (f (v 0))).iff (.ex (mem (v 2) (v 0) ⊓ eq (f (v 2)) (v 1))))))

def Core : L.Theory := Set.range formula

def bijFO : A 0 := (.all (.all ((eq (f (v 0)) (f (v 1))).imp (eq (v 0) (v 1))))) ⊓ (.all (.ex (eq (f (v 1)) (v 0))))

def Theory : L.Theory := Core ∪ {bijFO}

variable {M : Type}
def sem (R : M → M → Prop) (N : Name → M) (F : M → M) : Clause → Prop
  | .ambient φ _ => φ.eval R Empty.elim Fin.elim0
  | .zero => ¬ ∃ u, R u (N .zero)
  | .ext => ∀ x y, ((∃ u, R u x) ∧ ∀ u, R u x ↔ R u y) → x = y
  | .infinity => ∃ a, R (N .zero) a ∧ ∀ x, R x a → ∃ y, R y a ∧ Successor R x y
  | .empty i => ¬ ∃ u, R u (N (.marker i))
  | .marker i => R (N (.marker i)) (N (.tier i))
  | .distinctZero i => N (.marker i) ≠ N .zero
  | .distinct i j _ => N (.marker i) ≠ N (.marker j)
  | .power i => ∀ x, R x (N (.tier (i+1))) ↔ ((∃ u, R u x) ∧ ∀ u, R u x → R u (N (.tier i))) ∨ x = N (.marker (i+1))
  | .zeroOutside i => ¬ R (N .zero) (N (.tier i))
  | .tc i => ∀ x y, R x (N (.tier i)) ∧ Desc R y x → ¬ R y (N (.tier i))
  | .disjoint i j _ => ∀ x, R x (N (.tier i)) → ¬ R x (N (.tier j))
  | .shiftTier i => F (N (.tier i)) = N (.tier (i+1))
  | .range i => ∀ x, R x (N (.tier i)) → R (F x) (N (.tier (i+1)))
  | .inject i => ∀ x y, R x (N (.tier i)) ∧ R y (N (.tier i)) ∧ F x = F y → x = y
  | .surject i => ∀ y, R y (N (.tier (i+1))) → ∃ x, R x (N (.tier i)) ∧ F x = y
  | .coherence i => ∀ x, R x (N (.tier i)) → ∀ y, R y (F x) ↔ ∃ u, R u x ∧ F u = y

theorem eval_formula [L.Structure M] (a : Clause) :
    M ⊨ formula a ↔ sem (rel (C := Name) M) (name M) (shift (C := Name) M) a := by
  cases a with
  | ambient φ h => exact eval_pure φ
  | tc i =>
    rw [formula, sentence_eval]
    simp [sem,p,Fin.snoc,eval_compileAt,eval_descF,Atom.eval]
  | _ => simp [formula,sem,sentence_eval,nonemptyFO,p,e,z,Fin.snoc]

theorem eval_bij [L.Structure M] : M ⊨ bijFO ↔ Function.Bijective (shift (C := Name) M) := by
  simp [bijFO,sentence_eval,Function.Bijective,Function.Injective,Function.Surjective,Fin.snoc]

structure Tail (M : Type) where
  R : M → M → Prop
  z : M
  B : ℕ → M
  d : ℕ → M
  F : M → M
  ambient : ∀ φ, Exact.Ambient φ → φ.eval R Empty.elim Fin.elim0
  ext : ∀ x y, (∃ u, R u x) → (∀ u, R u x ↔ R u y) → x = y
  infinity : ∃ a, R z a ∧ ∀ x, R x a → ∃ y, R y a ∧ Successor R x y
  zero : ∀ u, ¬ R u z
  empty : ∀ i u, ¬ R u (d i)
  marker : ∀ i, R (d i) (B i)
  distinctZero : ∀ i, d i ≠ z
  distinct : Function.Injective d
  power : ∀ i x, R x (B (i+1)) ↔ ((∃ u, R u x) ∧ ∀ u, R u x → R u (B i)) ∨ x = d (i+1)
  zeroOutside : ∀ i, ¬ R z (B i)
  tc : ∀ i x y, R x (B i) → R y (B i) → ¬ Desc R y x
  disjoint : ∀ i j x, R x (B i) → R x (B j) → i = j
  shiftTier : ∀ i, F (B i) = B (i+1)
  range : ∀ i x, R x (B i) → R (F x) (B (i+1))
  inject : ∀ i x y, R x (B i) → R y (B i) → F x = F y → x = y
  surject : ∀ i y, R y (B (i+1)) → ∃ x, R x (B i) ∧ F x = y
  coherence : ∀ i x, R x (B i) → ∀ y, R y (F x) ↔ ∃ u, R u x ∧ F u = y


variable {M : Type}

def stdIdx (H : InternalHierarchy M) : ℕ → {i : M // H.mem i H.omega}
  | 0 => ⟨H.zero,H.omega_inductive.1⟩
  | n+1 => H.succ (stdIdx H n)

theorem stdIdx_injective (H : InternalHierarchy M) : Function.Injective (stdIdx H) := by
  intro i
  induction i with
  | zero =>
    intro j he
    cases j with
    | zero => rfl
    | succ j => exact False.elim (H.succ_nonzero _ (congrArg Subtype.val he.symm))
  | succ i ih =>
    intro j he
    cases j with
    | zero => exact False.elim (H.succ_nonzero _ (congrArg Subtype.val he))
    | succ j => exact congrArg Nat.succ (ih (H.succ_inj he))

def tailFromInternal (H : InternalHierarchy M)
    (htc : ∀ i x y, H.mem x (H.P i) → H.mem y (H.P i) → ¬ Desc H.mem y x)
    (hz : ∀ i, ¬ H.mem H.zero (H.P i)) : Tail M where
  R := H.mem
  z := H.zero
  B n := H.P (stdIdx H (n+1))
  d n := H.e (stdIdx H n)
  F := H.F
  ambient := H.ambient
  ext := H.ext
  infinity := ⟨H.omega,H.omega_inductive⟩
  zero := H.zero_empty
  empty n := H.empty (stdIdx H n)
  marker n := (H.power (stdIdx H n) _).2 (Or.inr rfl)
  distinctZero n he := hz (stdIdx H (n+1)) (he ▸ (H.power (stdIdx H n) _).2 (Or.inr rfl))
  distinct := fun _ _ he => stdIdx_injective H (H.empty_distinct he)
  power n := H.power (stdIdx H (n+1))
  zeroOutside n := hz (stdIdx H (n+1))
  tc n := htc (stdIdx H (n+1))
  disjoint i j x hi hj := Nat.succ.inj (stdIdx_injective H (H.disjoint _ _ x hi hj))
  shiftTier i := H.shift_tier (stdIdx H (i+1))
  range i := H.range (stdIdx H (i+1))
  inject i := H.injective (stdIdx H (i+1))
  surject i := H.surjective (stdIdx H (i+1))
  coherence i := H.coherence (stdIdx H i)

open InternalModelTheory InternalModelTheory.MonsterState Untagged Marked in
theorem boffa_to_tail (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    ∃ M : Type, Nonempty (Tail M) := by
  obtain ⟨N,hne,hstr,hsat,hbN⟩ := saturatedBoffa hb
  letI := hne
  letI := hstr
  obtain ⟨K,a,j,hj,ha⟩ := seed_in_model hbN
  obtain ⟨b,hb',ht⟩ := Marked.Rank.transitive_container K a
  let K' : ZFKit (ExactFO.rel (C := Empty) N) := { K with bound := b, bound_trans := fun x y hx hy => ht x hx y hy }
  have ha' : Equinumerous K'.pair (j a) (full K' a) := ha
  obtain ⟨Q⟩ := global_covered K' a rfl hsat j hj ha'
  let H := hierarchy_of_hull K' a Q
  refine ⟨FinalHull K' a Q,⟨tailFromInternal H ?_ ?_⟩⟩
  · intro i x y hx hy
    exact final_tc_exclusion K' a Q hb' ((finalIndexEquiv K' a Q).symm i) x y hx hy
  · intro i
    exact internal_zero_out K' a ((finalIndexEquiv K' a Q).symm i).val


def offset (k : ℕ) (i : ℤ) : ℕ := ((k : ℤ) + i).toNat

theorem offset_succ {k : ℕ} {i : ℤ} (h : 0 ≤ (k : ℤ) + i) :
    offset k (i+1) = offset k i + 1 := by unfold offset; omega

theorem offset_ne {k : ℕ} {i j : ℤ} (hi : 0 ≤ (k : ℤ) + i) (hj : 0 ≤ (k : ℤ) + j)
    (h : i ≠ j) : offset k i ≠ offset k j := by unfold offset; omega

def tailNames (D : Tail M) (k : ℕ) : Name → M
  | .zero => D.z
  | .tier i => D.B (offset k i)
  | .marker i => D.d (offset k i)

theorem eventually_clause (D : Tail M) (a : Clause) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → sem D.R (tailNames D n) D.F a := by
  cases a with
  | ambient φ h => exact ⟨0,fun _ _ => D.ambient φ h⟩
  | zero => exact ⟨0,fun _ _ ⟨u,hu⟩ => D.zero u hu⟩
  | ext => exact ⟨0,fun _ _ x y h => D.ext x y h.1 h.2⟩
  | infinity => exact ⟨0,fun _ _ => D.infinity⟩
  | empty i => exact ⟨0,fun n _ ⟨u,hu⟩ => D.empty (offset n i) u hu⟩
  | marker i => exact ⟨0,fun n _ => D.marker (offset n i)⟩
  | distinctZero i => exact ⟨0,fun n _ => D.distinctZero (offset n i)⟩
  | distinct i j hij =>
    refine ⟨max (-i).toNat (-j).toNat,fun n hn he => ?_⟩
    exact offset_ne (by omega) (by omega) hij (D.distinct he)
  | power i =>
    refine ⟨(-i).toNat,fun n hn => ?_⟩
    simp only [sem,tailNames,offset_succ (by omega : 0 ≤ (n : ℤ)+i)]
    exact D.power _
  | zeroOutside i => exact ⟨0,fun n _ => D.zeroOutside (offset n i)⟩
  | tc i => exact ⟨0,fun n _ x y h hy => D.tc (offset n i) x y h.1 hy h.2⟩
  | disjoint i j hij =>
    refine ⟨max (-i).toNat (-j).toNat,fun n hn x hx hy => ?_⟩
    exact offset_ne (by omega) (by omega) hij (D.disjoint _ _ x hx hy)
  | shiftTier i =>
    refine ⟨(-i).toNat,fun n hn => ?_⟩
    simp only [sem,tailNames,offset_succ (by omega : 0 ≤ (n : ℤ)+i)]
    exact D.shiftTier _
  | range i =>
    refine ⟨(-i).toNat,fun n hn => ?_⟩
    simp only [sem,tailNames,offset_succ (by omega : 0 ≤ (n : ℤ)+i)]
    exact D.range _
  | inject i => exact ⟨0,fun n _ x y h => D.inject (offset n i) x y h.1 h.2.1 h.2.2⟩
  | surject i =>
    refine ⟨(-i).toNat,fun n hn => ?_⟩
    simp only [sem,tailNames,offset_succ (by omega : 0 ≤ (n : ℤ)+i)]
    exact D.surject _
  | coherence i => exact ⟨0,fun n _ => D.coherence (offset n i)⟩

theorem core_satisfiable (D : Tail M) : Core.IsSatisfiable := by
  classical
  letI : Nonempty M := ⟨D.z⟩
  apply FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable.2
  intro Δ hΔ
  have hevent : ∀ σ ∈ Δ, ∃ k : ℕ, ∀ n, k ≤ n →
      ∃ a : Clause, formula a = σ ∧ sem D.R (tailNames D n) D.F a := by
    intro σ hσ
    obtain ⟨a,rfl⟩ := hΔ hσ
    obtain ⟨k,hk⟩ := eventually_clause D a
    exact ⟨k,fun n hn => ⟨a,rfl,hk n hn⟩⟩
  obtain ⟨k,hk⟩ := StrictHomogeneity.finite_uniform_bound Δ _ hevent
  letI := ExactFO.structureOn D.R (tailNames D k) D.F
  haveI : M ⊨ (Δ : L.Theory) := ⟨by
    intro σ hσ
    obtain ⟨a,rfl,ha⟩ := hk k le_rfl σ hσ
    exact (eval_formula a).2 ha⟩
  exact FirstOrder.Language.Theory.Model.isSatisfiable M


structure Data (M : Type) where
  R : M → M → Prop
  N : Name → M
  F : M → M
  holds : ∀ a, sem R N F a

def Data.H (D : Data M) (x : M) : Prop := ∃ i, D.R x (D.N (.tier i))

theorem Data.member_prior (D : Data M) {i : ℤ} {x u : M}
    (hx : D.R x (D.N (.tier i))) (hu : D.R u x) :
    D.R u (D.N (.tier (i-1))) := by
  have h := D.holds (.power (i-1)) x
  rw [show i-1+1 = i by omega] at h
  rcases h.1 hx with h|h
  · exact h.2 u hu
  · exact False.elim (D.holds (.empty i) ⟨u,h ▸ hu⟩)

theorem Data.tier_in_next (D : Data M) (i : ℤ) : D.R (D.N (.tier i)) (D.N (.tier (i+1))) :=
  (D.holds (.power i) _).2 (Or.inl ⟨⟨_,D.holds (.marker i)⟩,fun _ h => h⟩)

theorem Data.unique_tier (D : Data M) {i j : ℤ} {x : M}
    (hi : D.R x (D.N (.tier i))) (hj : D.R x (D.N (.tier j))) : i = j := by
  by_contra h
  exact D.holds (.disjoint i j h) x hi hj

noncomputable def Data.patch (D : Data M) (x : M) : M := by
  classical exact if D.H x then D.F x else x

theorem Data.patch_on (D : Data M) {x : M} (h : D.H x) : D.patch x = D.F x := by
  classical simp [Data.patch,h]

theorem Data.patch_off (D : Data M) {x : M} (h : ¬ D.H x) : D.patch x = x := by
  classical simp [Data.patch,h]

theorem Data.F_closed (D : Data M) {x : M} (hx : D.H x) : D.H (D.F x) := by
  obtain ⟨i,hi⟩ := hx
  exact ⟨i+1,D.holds (.range i) x hi⟩

theorem Data.patch_bijective (D : Data M) : Function.Bijective D.patch := by
  classical
  constructor
  · intro x y he
    by_cases hx : D.H x <;> by_cases hy : D.H y
    · obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hj⟩ := hy
      rw [D.patch_on ⟨i,hi⟩,D.patch_on ⟨j,hj⟩] at he
      have hij := D.unique_tier (D.holds (.range i) x hi) (he.symm ▸ D.holds (.range j) y hj)
      have h : i = j := by omega
      subst j
      exact D.holds (.inject i) x y ⟨hi,hj,he⟩
    · rw [D.patch_on hx,D.patch_off hy] at he
      exact False.elim (hy (he ▸ D.F_closed hx))
    · rw [D.patch_off hx,D.patch_on hy] at he
      exact False.elim (hx (he.symm ▸ D.F_closed hy))
    · simpa [D.patch_off hx,D.patch_off hy] using he
  · intro y
    by_cases hy : D.H y
    · obtain ⟨i,hi⟩ := hy
      have h := D.holds (.surject (i-1)) y
      rw [show i-1+1=i by omega] at h
      obtain ⟨x,hx,hxy⟩ := h hi
      exact ⟨x,(D.patch_on ⟨i-1,hx⟩).trans hxy⟩
    · exact ⟨y,D.patch_off hy⟩

theorem Data.patch_holds (D : Data M) (a : Clause) : sem D.R D.N D.patch a := by
  cases a with
  | shiftTier i => exact (D.patch_on ⟨i+1,D.tier_in_next i⟩).trans (D.holds (.shiftTier i))
  | range i =>
    intro x hx
    rw [D.patch_on ⟨i,hx⟩]
    exact D.holds (.range i) x hx
  | inject i =>
    rintro x y ⟨hx,hy,he⟩
    rw [D.patch_on ⟨i,hx⟩,D.patch_on ⟨i,hy⟩] at he
    exact D.holds (.inject i) x y ⟨hx,hy,he⟩
  | surject i =>
    intro y hy
    obtain ⟨x,hx,he⟩ := D.holds (.surject i) y hy
    exact ⟨x,hx,(D.patch_on ⟨i,hx⟩).trans he⟩
  | coherence i =>
    intro x hx y
    rw [D.patch_on ⟨i,hx⟩,D.holds (.coherence i) x hx y]
    exact exists_congr (fun u => ⟨fun ⟨hu,he⟩ => ⟨hu,(D.patch_on ⟨i-1,D.member_prior hx hu⟩).trans he⟩,
      fun ⟨hu,he⟩ => ⟨hu,(D.patch_on ⟨i-1,D.member_prior hx hu⟩).symm.trans he⟩⟩)
  | ambient φ h => exact D.holds (.ambient φ h)
  | zero => exact D.holds .zero
  | ext => exact D.holds .ext
  | infinity => exact D.holds .infinity
  | empty i => exact D.holds (.empty i)
  | marker i => exact D.holds (.marker i)
  | distinctZero i => exact D.holds (.distinctZero i)
  | distinct i j h => exact D.holds (.distinct i j h)
  | power i => exact D.holds (.power i)
  | zeroOutside i => exact D.holds (.zeroOutside i)
  | tc i => exact D.holds (.tc i)
  | disjoint i j h => exact D.holds (.disjoint i j h)

noncomputable def Data.patched (D : Data M) : Data M :=
  ⟨D.R,D.N,D.patch,D.patch_holds⟩

theorem Data.patch_model (D : Data M) :
    letI := ExactFO.structureOn D.R D.N D.patch
    M ⊨ Theory := by
  letI := ExactFO.structureOn D.R D.N D.patch
  constructor
  intro σ hs
  rcases hs with ⟨a,rfl⟩|h
  · exact (eval_formula a).2 (D.patch_holds a)
  · have he : σ = bijFO := h
    subst σ
    exact eval_bij.2 D.patch_bijective

theorem Data.patch_automorphism (D : Data M) {x y : M} (hx : D.H x) (hy : D.H y) :
    D.R (D.patch x) (D.patch y) ↔ D.R x y := by
  obtain ⟨i,hi⟩ := hy
  rw [D.patch_on hx,D.patch_on ⟨i,hi⟩,D.holds (.coherence i) y hi (D.F x)]
  constructor
  · rintro ⟨u,hu,he⟩
    have eu := D.patch_on ⟨i-1,D.member_prior hi hu⟩
    have h := D.patch_bijective.1 (eu.trans (he.trans (D.patch_on hx).symm))
    exact h ▸ hu
  · intro hr
    exact ⟨x,hr,rfl⟩

noncomputable def dataOfCore (M : Core.ModelType) : Data M :=
  ⟨rel (C := Name) M,name M,shift (C := Name) M,fun a =>
    (eval_formula a).1 (FirstOrder.Language.Theory.realize_sentence_of_mem (T := Core) ⟨a,rfl⟩)⟩

/-- The endpoint includes the external identity condition, rather than
silently treating that infinitary condition as a first-order axiom. -/
theorem boffa_to_integer (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    ∃ M : Type, ∃ D : Data M,
      Function.Bijective D.F ∧ (∀ x, ¬ D.H x → D.F x = x) ∧
      (letI := ExactFO.structureOn D.R D.N D.F; M ⊨ Theory) := by
  obtain ⟨M,⟨D⟩⟩ := boffa_to_tail hb
  obtain ⟨N⟩ := core_satisfiable D
  let J := dataOfCore N
  exact ⟨N,J.patched,J.patch_bijective,fun x h => J.patch_off h,J.patch_model⟩

theorem boffa_to_consistency (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    IntegerHierarchy.Theory.IsSatisfiable := by
  obtain ⟨M,D,hb',ho,ht⟩ := boffa_to_integer hb
  letI : Nonempty M := ⟨D.N .zero⟩
  letI := ExactFO.structureOn D.R D.N D.F
  letI : M ⊨ Theory := ht
  exact FirstOrder.Language.Theory.Model.isSatisfiable M


theorem Data.interprets_NF (D : Data M) :
    NFModel (fun x y : {x // D.R x (D.N (.tier 0))} => D.R x.val (D.F y.val)) := by
  let B : ℕ → M := fun i => D.N (.tier (i : ℤ))
  let d : ℕ → M := fun i => D.N (.marker ((i : ℤ)+1))
  have hs : PureSeparation D.R := by
    intro n φ a v
    have h := D.holds (.ambient (separationSentence φ) (.separation n φ))
    exact (eval_separationOpen φ v a).1 ((eval_closeAll _).1 h (Fin.snoc v a))
  exact InternalExact.interpret_semantic D.R B d D.F
    (fun i x h => D.holds (.empty ((i : ℤ)+1)) ⟨x,h⟩)
    (fun i x => by simpa [B,d] using D.holds (.power (i : ℤ)) x)
    (fun x y h => D.holds .ext x y h)
    (fun i x h => by simpa [B] using D.holds (.range (i : ℤ)) x h)
    (fun i x y h => D.holds (.inject (i : ℤ)) x y ⟨h.1.1,h.1.2,h.2⟩)
    (fun i y h => by simpa [B] using D.holds (.surject (i : ℤ)) y h)
    (fun i y h => D.holds (.coherence ((i : ℤ)+1)) y (by simpa [B] using h))
    hs

theorem boffa_to_integer_and_NF (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    ∃ M : Type, ∃ D : Data M,
      Function.Bijective D.F ∧ (∀ x, ¬ D.H x → D.F x = x) ∧
      (letI := ExactFO.structureOn D.R D.N D.F; M ⊨ Theory) ∧
      NFModel (fun x y : {x // D.R x (D.N (.tier 0))} => D.R x.val (D.F y.val)) := by
  obtain ⟨M,D,hb',ho,ht⟩ := boffa_to_integer hb
  exact ⟨M,D,hb',ho,ht,D.interprets_NF⟩

end StrictHomogeneity.RealEmpty.IntegerHierarchy

#print axioms StrictHomogeneity.RealEmpty.IntegerHierarchy.boffa_to_integer_and_NF
#print axioms StrictHomogeneity.RealEmpty.IntegerHierarchy.boffa_to_consistency
