import StrictHomogeneity.EmptyExact

/-! Uniform ambiguity on *all* internal naturals: the least disagreement
argument. No assumption that the automorphism fixes nonstandard naturals. -/
namespace StrictHomogeneity.Untagged.ZFKit
open DefinableMaps
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E)

def AltOK (n s : M) : Prop :=
  (∀ x, E x s → E x n) ∧
  ∀ x, E x n → (E x s ↔ ∃ y, E y x ∧ K.succ y = x ∧ ¬ E y s)

def Alt (n : M) : Prop :=
  ∃ s, K.AltOK (K.succ n) s ∧ E n s

theorem def_altOK {n} (a b : Atom M n) :
    Def E (fun v => K.AltOK (a.eval id v) (b.eval id v)) := by
  apply def_congr (def_and
    (def_all (def_imp (def_mem (.var (Fin.last n)) (b.rename Fin.castSucc))
      (def_mem (.var (Fin.last n)) (a.rename Fin.castSucc))))
    (def_all (def_imp (def_mem (.var (Fin.last n)) (a.rename Fin.castSucc))
      (def_iff (def_mem (.var (Fin.last n)) (b.rename Fin.castSucc))
        (def_ex (def_and (def_mem (.var (Fin.last (n+1))) (.var (Fin.last n).castSucc))
          (def_and (K.def_succ (.var (Fin.last (n+1))) (.var (Fin.last n).castSucc))
            (def_not (def_mem (.var (Fin.last (n+1))) ((b.rename Fin.castSucc).rename Fin.castSucc))))))))))
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  have hv2 (x y : M) : (Fin.snoc (Fin.snoc v x) y ∘ Fin.castSucc) ∘ Fin.castSucc = v := by
    funext i; simp
  simp only [AltOK,Atom.eval_rename,hv,hv2]
  simp only [show ∀ x : M, (Atom.var (Fin.last n) : Atom M (n+1)).eval id (Fin.snoc v x) = x from fun x => by simp [Atom.eval],
    show ∀ x y : M, (Atom.var (Fin.last n).castSucc : Atom M (n+2)).eval id (Fin.snoc (Fin.snoc v x) y) = x from fun x y => by simp [Atom.eval],
    show ∀ x y : M, (Atom.var (Fin.last (n+1)) : Atom M (n+2)).eval id (Fin.snoc (Fin.snoc v x) y) = y from fun x y => by simp [Atom.eval]]

namespace NatDomain
variable {K} (N : NatDomain K)

theorem alternating_exists {n : M} (hn : E n N.w) : ∃ s, K.AltOK n s := by
  classical
  apply N.induction (p := fun n => ∃ s, K.AltOK n s) _ _ _ n hn
  · apply def_congr (def_ex (K.def_altOK (.var 0) (.var 1)))
    intro v
    rfl
  · exact ⟨K.zero,fun x hx => hx,fun x hx => False.elim (K.zero_spec x hx)⟩
  · intro n hn ⟨s,hs⟩
    let r := ∃ y, E y n ∧ K.succ y = n ∧ ¬ E y s
    let t := if r then K.adj s n else s
    have hmem (x : M) : E x t ↔ E x s ∨ (x = n ∧ r) := by
      by_cases h : r <;> simp [t,h,K.adj_mem]
    have hsame (x : M) (hx : E x n) : E x t ↔ E x s := by
      rw [hmem]
      have hne : x ≠ n := fun h => K.no_self n (h ▸ hx)
      simp [hne]
    have hnew : E n t ↔ r := by
      rw [hmem]
      simp [show ¬ E n s from fun h => K.no_self n (hs.1 _ h)]
    refine ⟨t,?_,?_⟩
    · intro x hx
      apply (K.succ_mem _ _).2
      rcases (hmem _).1 hx with hh|⟨hh,_⟩
      · exact Or.inl (hs.1 _ hh)
      · exact Or.inr hh
    · intro x hx
      rcases (K.succ_mem _ _).1 hx with hx|rfl
      · rw [hsame _ hx,hs.2 _ hx]
        exact exists_congr (fun y => and_congr_right (fun hy =>
          and_congr_right (fun _ => not_congr (hsame _ (N.transitive_nat hn _ _ hx hy)).symm)))
      · rw [hnew]
        exact exists_congr (fun y => and_congr_right (fun hy =>
          and_congr_right (fun _ => not_congr (hsame _ hy).symm)))

theorem alternating_agrees {n m s t : M} (hn : E n N.w) (hm : E m N.w)
    (hs : K.AltOK n s) (ht : K.AltOK m t) :
    ∀ x, E x n → E x m → (E x s ↔ E x t) := by
  classical
  have hd : Def E (fun v : Fin 1 → M => E (v 0) m ∧ ¬ (E (v 0) s ↔ E (v 0) t)) :=
    def_and (def_mem (.var 0) (.constant m))
      (def_not (def_iff (def_mem (.var 0) (.constant s)) (def_mem (.var 0) (.constant t))))
  obtain ⟨d,hd'⟩ := separate_def K.sep (p := fun x => E x m ∧ ¬ (E x s ↔ E x t)) hd n
  intro x hxn hxm
  by_contra hh
  obtain ⟨z,hz,hmin⟩ := K.foundation d ⟨x,(hd' _).2 ⟨hxn,hxm,hh⟩⟩
  obtain ⟨hzn,hzm,hdiff⟩ := (hd' _).1 hz
  apply hdiff
  rw [hs.2 _ hzn,ht.2 _ hzm]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  apply and_congr_right
  intro _
  apply not_congr
  by_contra hh
  exact hmin y hy ((hd' _).2 ⟨N.transitive_nat hn _ _ hzn hy,N.transitive_nat hm _ _ hzm hy,hh⟩)

theorem alt_in_prefix {n m s : M} (hn : E n N.w) (hm : E m N.w)
    (hmem : E n m) (hs : K.AltOK m s) : K.Alt n ↔ E n s := by
  constructor
  · rintro ⟨t,ht,hnt⟩
    exact (N.alternating_agrees (N.succ_closed hn) hm ht hs n ((K.succ_mem _ _).2 (Or.inr rfl)) hmem).1 hnt
  · intro hns
    obtain ⟨t,ht⟩ := N.alternating_exists (N.succ_closed hn)
    exact ⟨t,ht,(N.alternating_agrees (N.succ_closed hn) hm ht hs n ((K.succ_mem _ _).2 (Or.inr rfl)) hmem).2 hns⟩

theorem alt_flips {n : M} (hn : E n N.w) : K.Alt (K.succ n) ↔ ¬ K.Alt n := by
  let m := K.succ n
  have hm := N.succ_closed hn
  have hnm : E n m := (K.succ_mem _ _).2 (Or.inr rfl)
  obtain ⟨s,hs⟩ := N.alternating_exists (N.succ_closed hm)
  have hms := N.alt_in_prefix hm (N.succ_closed hm) ((K.succ_mem _ _).2 (Or.inr rfl)) hs
  have hns := N.alt_in_prefix hn (N.succ_closed hm) ((K.succ_mem _ _).2 (Or.inl hnm)) hs
  change K.Alt m ↔ ¬ K.Alt n
  rw [hms,hns,hs.2 _ ((K.succ_mem _ _).2 (Or.inr rfl))]
  constructor
  · rintro ⟨y,hy,he,hnys⟩
    have hh : y = n := K.succ_injective he
    exact hh ▸ hnys
  · intro h
    exact ⟨n,hnm,rfl,h⟩

end NatDomain

variable (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
include hj

theorem auto_altOK (n s : M) : K.AltOK (j n) (j s) ↔ K.AltOK n s := by
  constructor
  · intro h
    refine ⟨fun x hx => (hj _ _).1 (h.1 _ ((hj _ _).2 hx)),?_⟩
    intro x hx
    rw [← hj x s,h.2 _ ((hj _ _).2 hx)]
    constructor
    · rintro ⟨y,hy,he,hn⟩
      obtain ⟨z,rfl⟩ := j.surjective y
      rw [← K.auto_succ j hj] at he
      exact ⟨z,(hj _ _).1 hy,j.injective he,fun hz => hn ((hj _ _).2 hz)⟩
    · rintro ⟨y,hy,he,hn⟩
      exact ⟨j y,(hj _ _).2 hy,(K.auto_succ j hj _).symm.trans (congrArg j he),fun hz => hn ((hj _ _).1 hz)⟩
  · intro h
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨u,rfl⟩ := j.surjective x
      exact (hj _ _).2 (h.1 _ ((hj _ _).1 hx))
    · intro x hx
      obtain ⟨u,rfl⟩ := j.surjective x
      rw [hj,h.2 _ ((hj _ _).1 hx)]
      constructor
      · rintro ⟨y,hy,he,hn⟩
        exact ⟨j y,(hj _ _).2 hy,(K.auto_succ j hj _).symm.trans (congrArg j he),fun hz => hn ((hj _ _).1 hz)⟩
      · rintro ⟨y,hy,he,hn⟩
        obtain ⟨z,rfl⟩ := j.surjective y
        rw [← K.auto_succ j hj] at he
        exact ⟨z,(hj _ _).1 hy,j.injective he,fun hz => hn ((hj _ _).2 hz)⟩

theorem auto_alt (n : M) : K.Alt (j n) ↔ K.Alt n := by
  constructor
  · rintro ⟨s,hs,hm⟩
    obtain ⟨t,rfl⟩ := j.surjective s
    rw [← K.auto_succ j hj] at hs
    exact ⟨t,(K.auto_altOK j hj _ _).1 hs,(hj _ _).1 hm⟩
  · rintro ⟨s,hs,hm⟩
    refine ⟨j s,?_,(hj _ _).2 hm⟩
    rw [← K.auto_succ j hj]
    exact (K.auto_altOK j hj _ _).2 hs

namespace NatDomain
variable {K} (N : NatDomain K)

theorem no_auto_successor {n : M} (hn : E n N.w) :
    K.succ (j n) ≠ n := by
  intro he
  have h1 := N.alt_flips (N.auto_mem j hj hn)
  rw [he,K.auto_alt j hj] at h1
  tauto

/-- Least disagreement cannot be shifted by a membership automorphism by
one successor. The predicate need only be pure definable with parameters. -/
theorem uniform_of_twisted_shift {p : M → Prop}
    (hd : Def E (fun v : Fin 1 → M => p (v 0)))
    (hs : ∀ n, E n N.w → (p n ↔ p (K.succ (j n)))) :
    ∀ n, E n N.w → (p n ↔ p K.zero) := by
  classical
  by_contra hh
  push_neg at hh
  obtain ⟨x,hx,hbad⟩ := hh
  have hdef : Def E (fun v : Fin 1 → M => ¬ (p (v 0) ↔ p K.zero)) := by
    by_cases hz : p K.zero
    · apply def_congr (def_not hd)
      intro v
      simp [hz]
    · apply def_congr hd
      intro v
      simp [hz]
  obtain ⟨a,ha⟩ := separate_def K.sep (p := fun x => ¬ (p x ↔ p K.zero)) hdef N.w
  obtain ⟨n,hn,hmin⟩ := K.foundation a ⟨x,(ha _).2 ⟨hx,by tauto⟩⟩
  obtain ⟨hnw,hndiff⟩ := (ha _).1 hn
  have hnotzero : n ≠ K.zero := fun he => hndiff (he ▸ Iff.rfl)
  have hbefore (z : M) (hz : E z n) : p z ↔ p K.zero := by
    by_contra h
    exact hmin z hz ((ha _).2 ⟨N.members_nat hnw _ hz,h⟩)
  obtain ⟨m,hm,he⟩ := (N.cases_nat hnw).resolve_left hnotzero
  have hpred : E m n := he.symm ▸ (K.succ_mem m m).2 (Or.inr rfl)
  have hjn := N.auto_mem j hj hnw
  have hjm := N.auto_mem j hj hm
  have hnat_inv {t : M} (ht : E t N.w) : E (j.symm t) N.w :=
    N.auto_mem j.symm (auto_inv j hj) ht
  have hv : ∀ z, E z N.w → (p z ↔ p (K.succ (j z))) := hs
  have hnm : K.succ (j n) = n := by
    rcases N.trichotomy (N.succ_closed hjn) hnw with he'|hl|hr
    · exact he'
    · exact False.elim (hndiff ((hv n hnw).trans (hbefore _ hl)))
    · -- n is a successor, so its predecessor is below j(n).
      have hmj : E m (j n) := by
        rcases (K.succ_mem (j n) n).1 hr with hr'|hr'
        · exact N.transitive_nat hjn _ _ hr' hpred
        · exact hr' ▸ hpred
      have hz : E (j.symm m) n := by
        have hh := (hj (j.symm m) n).1 (by simpa using hmj)
        exact hh
      have he'' : p (j.symm m) ↔ p n := by
        have h := hv (j.symm m) (hnat_inv hm)
        simpa [← he] using h
      exact False.elim (hndiff (he''.symm.trans (hbefore _ hz)))
  exact N.no_auto_successor j hj hnw hnm

end NatDomain
end StrictHomogeneity.Untagged.ZFKit

#print axioms StrictHomogeneity.Untagged.ZFKit.NatDomain.uniform_of_twisted_shift
