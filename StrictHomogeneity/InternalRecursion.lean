import StrictHomogeneity.InternalUniformity

namespace StrictHomogeneity.Untagged.ZFKit
open DefinableMaps
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E)

abbrev Edge (f i y : M) := E (ordered K.pair i y) f

/-- Finite histories have all their ordered-pair entries on the displayed
initial segment. This definition applies also to internally finite histories. -/
def History (D : M → M → M → Prop) (a n f : M) : Prop :=
  (∀ i y, K.Edge f i y → E i n) ∧
  (∀ i, E i n → ∃! y, K.Edge f i y) ∧
  (E K.zero n → K.Edge f K.zero a) ∧
  ∀ i t x y, E t n → K.succ i = t → K.Edge f i x → K.Edge f t y → D i x y

theorem def_history {D : M → M → M → Prop}
    (hd : Def E (fun v : Fin 3 → M => D (v 0) (v 1) (v 2))) :
    Def E (fun v : Fin 3 → M => K.History D (v 0) (v 1) (v 2)) := by
  apply def_congr (def_and
    (def_all (def_all (def_imp (K.def_edge (.var 3) (.var 4) (.var 2))
      (def_mem (.var 3) (.var 1)))))
    (def_and
      (def_all (def_imp (def_mem (.var 3) (.var 1))
        (def_ex (def_and (K.def_edge (.var 3) (.var 4) (.var 2))
          (def_all (def_imp (K.def_edge (.var 3) (.var 5) (.var 2)) (def_eq (.var 5) (.var 4))))))))
      (def_and
        (def_imp (def_mem (.constant K.zero) (.var 1)) (K.def_edge (.constant K.zero) (.var 0) (.var 2)))
        (def_all (def_all (def_all (def_all
          (def_imp (def_mem (.var 4) (.var 1))
            (def_imp (K.def_succ (.var 3) (.var 4))
              (def_imp (K.def_edge (.var 3) (.var 5) (.var 2))
                (def_imp (K.def_edge (.var 4) (.var 6) (.var 2))
                  (def_subst hd ![.var 3,.var 5,.var 6]))))))))))))
  intro v
  unfold History ExistsUnique
  rfl

theorem edge_adj (f i y k z : M) :
    K.Edge (K.adj f (ordered K.pair i y)) k z ↔ K.Edge f k z ∨ (k = i ∧ z = y) := by
  rw [Edge,K.adj_mem]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · have hh := ordered_injective K.pair (a₁ := (k,z)) (a₂ := (i,y)) h
      exact Or.inr ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  · rintro (h|⟨rfl,rfl⟩)
    · exact Or.inl h
    · exact Or.inr rfl

namespace NatDomain
variable {K} (N : NatDomain K)

theorem history_extend {D : M → M → M → Prop} (ht : ∀ i x, ∃! y, D i x y)
    {a n f : M} (hn : E n N.w) (hf : K.History D a n f) :
    ∃ g, K.History D a (K.succ n) g ∧ ∀ i y, E i n → (K.Edge g i y ↔ K.Edge f i y) := by
  classical
  have hnew : ∃ b, (n = K.zero → b = a) ∧
      (∀ i x, K.succ i = n → K.Edge f i x → D i x b) := by
    rcases N.cases_nat hn with rfl|⟨m,hm,he⟩
    · exact ⟨a,fun _ => rfl,fun i x hi _ => False.elim (K.succ_ne_zero i hi)⟩
    · have hmem : E m n := he.symm ▸ (K.succ_mem m m).2 (Or.inr rfl)
      obtain ⟨x,hx,hxu⟩ := hf.2.1 m hmem
      obtain ⟨b,hb,_⟩ := ht m x
      refine ⟨b,fun hh => False.elim (K.succ_ne_zero m (he.symm.trans hh)),?_⟩
      intro i z hi hz
      have him : i = m := K.succ_injective (hi.trans he)
      subst i
      exact (hxu z hz).symm ▸ hb
  obtain ⟨b,hb0,hb⟩ := hnew
  let g := K.adj f (ordered K.pair n b)
  have hmem (i y : M) : K.Edge g i y ↔ K.Edge f i y ∨ (i = n ∧ y = b) :=
    K.edge_adj f n b i y
  have hprev (i y : M) (hi : E i n) : K.Edge g i y ↔ K.Edge f i y := by
    rw [hmem]
    exact ⟨fun h => h.elim id (fun hh => False.elim (K.no_self n (hh.1 ▸ hi))),Or.inl⟩
  have hlast (y : M) : K.Edge g n y ↔ y = b := by
    rw [hmem]
    exact ⟨fun h => h.elim (fun hh => False.elim (K.no_self n (hf.1 _ _ hh))) And.right,
      fun h => Or.inr ⟨rfl,h⟩⟩
  refine ⟨g,⟨?_,?_,?_,?_⟩,hprev⟩
  · intro i y hy
    exact (K.succ_mem _ _).2 ((hmem _ _).1 hy |>.elim (fun h => Or.inl (hf.1 _ _ h)) (fun h => Or.inr h.1))
  · intro i hi
    rcases (K.succ_mem _ _).1 hi with hi|rfl
    · obtain ⟨y,hy,hu⟩ := hf.2.1 i hi
      exact ⟨y,(hprev _ _ hi).2 hy,fun z hz => hu z ((hprev _ _ hi).1 hz)⟩
    · exact ⟨b,(hlast _).2 rfl,fun z hz => (hlast _).1 hz⟩
  · intro hi
    rcases (K.succ_mem _ _).1 hi with hi|he
    · exact (hprev _ _ hi).2 (hf.2.2.1 hi)
    · have he' : n = K.zero := he.symm
      exact (hmem _ _).2 (Or.inr ⟨he,(hb0 he').symm⟩)
  · intro i t x y ht' he hx hy
    have hi : E i t := he ▸ (K.succ_mem i i).2 (Or.inr rfl)
    rcases (K.succ_mem _ _).1 ht' with ht'|rfl
    · have hii := N.transitive_nat hn _ _ ht' hi
      exact hf.2.2.2 i t x y ht' he ((hprev _ _ hii).1 hx) ((hprev _ _ ht').1 hy)
    · have hy' := (hlast _).1 hy
      exact hy'.symm ▸ hb i x he ((hprev _ _ hi).1 hx)

theorem history_exists {D : M → M → M → Prop}
    (hd : Def E (fun v : Fin 3 → M => D (v 0) (v 1) (v 2)))
    (ht : ∀ i x, ∃! y, D i x y) (a : M) {n : M} (hn : E n N.w) :
    ∃ f, K.History D a n f := by
  apply N.induction (p := fun n => ∃ f, K.History D a n f) _ _ _ n hn
  · apply def_congr (def_ex (def_subst (K.def_history hd) ![.constant a,.var 0,.var 1]))
    intro v
    rfl
  · refine ⟨K.zero,?_,?_,?_,?_⟩
    · intro i y h
      exact False.elim (K.zero_spec _ h)
    · intro i hi; exact False.elim (K.zero_spec i hi)
    · intro h; exact False.elim (K.zero_spec _ h)
    · intro i t x y h; exact False.elim (K.zero_spec _ h)
  · intro i hi ⟨f,hf⟩
    obtain ⟨g,hg,_⟩ := N.history_extend ht hi hf
    exact ⟨g,hg⟩

theorem history_agree {D : M → M → M → Prop}
    (ht : ∀ i x, ∃! y, D i x y) {a n m f g : M}
    (hn : E n N.w) (hm : E m N.w) (hf : K.History D a n f) (hg : K.History D a m g) :
    ∀ i x y, E i n → E i m → K.Edge f i x → K.Edge g i y → x = y := by
  classical
  have hdef : Def E (fun v : Fin 1 → M => E (v 0) m ∧ ∃ x y,
      K.Edge f (v 0) x ∧ K.Edge g (v 0) y ∧ x ≠ y) := by
    apply def_congr (def_and (def_mem (.var 0) (.constant m))
      (def_ex (def_ex (def_and (K.def_edge (.var 0) (.var 1) (.constant f))
        (def_and (K.def_edge (.var 0) (.var 2) (.constant g)) (def_not (def_eq (.var 1) (.var 2))))))))
    intro v; rfl
  obtain ⟨d,hd⟩ := separate_def K.sep (p := fun i => E i m ∧ ∃ x y, K.Edge f i x ∧ K.Edge g i y ∧ x ≠ y) hdef n
  intro i x y hin him hfx hgy
  by_contra hne
  obtain ⟨k,hk,hmin⟩ := K.foundation d ⟨i,(hd _).2 ⟨hin,him,x,y,hfx,hgy,hne⟩⟩
  obtain ⟨hkn,hkm,u,v,hfu,hgv,huv⟩ := (hd _).1 hk
  have hkw := N.members_nat hn _ hkn
  rcases N.cases_nat hkw with rfl|⟨l,hl,he⟩
  · have hu := (hf.2.1 K.zero hkn).unique hfu (hf.2.2.1 hkn)
    have hv := (hg.2.1 K.zero hkm).unique hgv (hg.2.2.1 hkm)
    exact huv (hu.trans hv.symm)
  · have hlk : E l k := he.symm ▸ (K.succ_mem l l).2 (Or.inr rfl)
    have hln := N.transitive_nat hn _ _ hkn hlk
    have hlm := N.transitive_nat hm _ _ hkm hlk
    obtain ⟨x,hx,_⟩ := hf.2.1 l hln
    obtain ⟨y,hy,_⟩ := hg.2.1 l hlm
    have hxy : x = y := by
      by_contra h
      exact hmin l hlk ((hd _).2 ⟨hln,hlm,x,y,hx,hy,h⟩)
    subst y
    exact huv ((ht l x).unique (hf.2.2.2 l k x u hkn he.symm hx hfu)
      (hg.2.2.2 l k x v hkm he.symm hy hgv))

end NatDomain

/-- Value of the internal recursion at an internal natural. -/
def RecValue (D : M → M → M → Prop) (a n y : M) : Prop :=
  ∃ s f, K.succ n = s ∧ K.History D a s f ∧ K.Edge f n y

theorem def_recValue {D : M → M → M → Prop}
    (hd : Def E (fun v : Fin 3 → M => D (v 0) (v 1) (v 2))) :
    Def E (fun v : Fin 3 → M => K.RecValue D (v 0) (v 1) (v 2)) := by
  apply def_congr (def_ex (def_ex (def_and (K.def_succ (.var 1) (.var 3))
    (def_and (def_subst (K.def_history hd) ![.var 0,.var 3,.var 4])
      (K.def_edge (.var 1) (.var 2) (.var 4))))))
  intro v; rfl

namespace NatDomain
variable {K} (N : NatDomain K)

theorem recValue_unique {D : M → M → M → Prop}
    (hd : Def E (fun v : Fin 3 → M => D (v 0) (v 1) (v 2)))
    (ht : ∀ i x, ∃! y, D i x y) (a : M) {n : M} (hn : E n N.w) :
    ∃! y, K.RecValue D a n y := by
  obtain ⟨f,hf⟩ := N.history_exists hd ht a (N.succ_closed hn)
  have hns : E n (K.succ n) := (K.succ_mem _ _).2 (Or.inr rfl)
  obtain ⟨x,hx,_⟩ := hf.2.1 n hns
  refine ⟨x,⟨K.succ n,f,rfl,hf,hx⟩,?_⟩
  rintro y ⟨s,g,rfl,hg,hy⟩
  exact N.history_agree ht (N.succ_closed hn) (N.succ_closed hn) hg hf n y x hns hns hy hx

theorem recValue_zero {D : M → M → M → Prop} (a : M) :
    ∀ y, K.RecValue D a K.zero y → y = a := by
  rintro y ⟨s,f,rfl,hf,hy⟩
  have hz : E K.zero (K.succ K.zero) := (K.succ_mem _ _).2 (Or.inr rfl)
  exact (hf.2.1 K.zero hz).unique hy (hf.2.2.1 hz)

theorem recValue_step {D : M → M → M → Prop} (ht : ∀ i x, ∃! y, D i x y)
    (a : M) {n x y : M} (hn : E n N.w)
    (hx : K.RecValue D a n x) (hy : K.RecValue D a (K.succ n) y) : D n x y := by
  obtain ⟨s,f,rfl,hf,hfx⟩ := hx
  obtain ⟨t,g,rfl,hg,hgy⟩ := hy
  have hns : E n (K.succ n) := (K.succ_mem _ _).2 (Or.inr rfl)
  have hnt : E n (K.succ (K.succ n)) := (K.succ_mem _ _).2 (Or.inl hns)
  obtain ⟨u,hu,_⟩ := hg.2.1 n hnt
  have he := N.history_agree ht (N.succ_closed hn) (N.succ_closed (N.succ_closed hn)) hf hg n x u hns hnt hfx hu
  exact he.symm ▸ hg.2.2.2 n (K.succ n) u y ((K.succ_mem _ _).2 (Or.inr rfl)) rfl hu hgy

end NatDomain
end StrictHomogeneity.Untagged.ZFKit

#print axioms StrictHomogeneity.Untagged.ZFKit.NatDomain.recValue_unique
#print axioms StrictHomogeneity.Untagged.ZFKit.NatDomain.recValue_step
