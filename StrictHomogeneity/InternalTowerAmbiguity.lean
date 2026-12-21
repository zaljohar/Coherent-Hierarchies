import StrictHomogeneity.InternalRecursion

namespace StrictHomogeneity.Untagged.ZFKit
open DefinableMaps
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E)

def PowerStep (_K : ZFKit E) (_i x y : M) : Prop := IsPowerSet E y x

theorem def_powerStep : Def E (fun v : Fin 3 → M => K.PowerStep (v 0) (v 1) (v 2)) :=
  K.def_power (.var 1) (.var 2)

theorem powerStep_unique (i x : M) : ∃! y, K.PowerStep i x y := by
  obtain ⟨p,hp⟩ := K.power x
  exact ⟨p,hp,fun y hy => K.ext _ _ (fun z => (hy z).trans (hp z).symm)⟩

namespace NatDomain
variable {K} (N : NatDomain K)

noncomputable def powAt (a : M) (n : {x // E x N.w}) : M :=
  Classical.choose (N.recValue_unique K.def_powerStep K.powerStep_unique a n.property)

theorem powAt_spec (a : M) (n : {x // E x N.w}) : K.RecValue K.PowerStep a n.val (N.powAt a n) :=
  (Classical.choose_spec (N.recValue_unique K.def_powerStep K.powerStep_unique a n.property)).1

theorem powAt_iff (a : M) (n : {x // E x N.w}) (y : M) :
    K.RecValue K.PowerStep a n.val y ↔ N.powAt a n = y := by
  have h := Classical.choose_spec (N.recValue_unique K.def_powerStep K.powerStep_unique a n.property)
  exact ⟨fun hy => (h.2 _ hy).symm,fun he => he ▸ h.1⟩

def zeroN : {x // E x N.w} := ⟨K.zero,N.zero_mem⟩
noncomputable def succN (n : {x // E x N.w}) : {x // E x N.w} := ⟨K.succ n.val,N.succ_closed n.property⟩

theorem powAt_zero (a : M) : N.powAt a N.zeroN = a :=
  recValue_zero a _ (N.powAt_spec a N.zeroN)

theorem powAt_power (a : M) (n : {x // E x N.w}) :
    IsPowerSet E (N.powAt a (N.succN n)) (N.powAt a n) :=
  N.recValue_step K.powerStep_unique a n.property (N.powAt_spec a n) (N.powAt_spec a (N.succN n))

/-- An internal collection of the graph of the whole powerset sequence. -/
theorem powAt_graph (a : M) :
    ∃ g, ∀ n y, E (ordered K.pair n y) g ↔ E n N.w ∧ K.RecValue K.PowerStep a n y := by
  let G (n z : M) := ∃ y, K.RecValue K.PowerStep a n y ∧ ordered K.pair n y = z
  have hd : Def E (fun v : Fin 2 → M => G (v 0) (v 1)) := by
    apply def_congr (def_ex (def_and
      (def_subst (K.def_recValue K.def_powerStep) ![.constant a,.var 0,.var 2])
      (def_ordered K.pair K.ext (.var 0) (.var 2) (.var 1))))
    intro v; rfl
  have hd' := def_or (def_and (def_mem (.var 0) (.constant N.w)) hd)
    (def_and (def_not (def_mem (.var 0) (.constant N.w))) (def_eq (.var 1) (.constant K.zero)))
  obtain ⟨φ,hφ⟩ := hd'
  have hfun (x : M) : ∃! z, φ.eval E id ![x,z] := by
    classical
    by_cases hx : E x N.w
    · obtain ⟨y,hy,hu⟩ := N.recValue_unique K.def_powerStep K.powerStep_unique a hx
      refine ⟨ordered K.pair x y,(hφ _).2 (Or.inl ⟨hx,y,hy,rfl⟩),?_⟩
      intro z hz
      rcases (hφ ![x,z]).1 hz with ⟨_,v,hv,he⟩|⟨h,_⟩
      · exact he.symm.trans (congrArg (ordered K.pair x) (hu v hv))
      · exact False.elim (h hx)
    · refine ⟨K.zero,(hφ _).2 (Or.inr ⟨hx,rfl⟩),?_⟩
      intro z hz
      exact ((hφ ![x,z]).1 hz).elim (fun h => False.elim (hx h.1)) And.right
  obtain ⟨g,hg⟩ := K.rep φ hfun N.w
  refine ⟨g,fun n y => ?_⟩
  rw [hg]
  constructor
  · rintro ⟨i,hi,h⟩
    rcases (hφ ![i,ordered K.pair n y]).1 h with ⟨_,u,hu,he⟩|⟨hh,_⟩
    · have he' := ordered_injective K.pair (a₁ := (i,u)) (a₂ := (n,y)) he
      have hi' : i = n := congrArg Prod.fst he'
      have hu' : u = y := congrArg Prod.snd he'
      exact ⟨hi' ▸ hi,hi' ▸ hu' ▸ hu⟩
    · exact False.elim (hh hi)
  · rintro ⟨hn,hy⟩
    exact ⟨n,hn,(hφ _).2 (Or.inl ⟨hn,y,hy,rfl⟩)⟩

/-- Internal induction lifts an initial internal bijection through *all*
internal powerset stages, not just standard iterations. -/
theorem powAt_equino {a b : M} (h : Equinumerous K.pair a b) :
    ∀ n : {x // E x N.w}, Equinumerous K.pair (N.powAt a n) (N.powAt b n) := by
  have hd : Def E (fun v : Fin 1 → M => ∃ x y,
      K.RecValue K.PowerStep a (v 0) x ∧ K.RecValue K.PowerStep b (v 0) y ∧ Equinumerous K.pair x y) := by
    apply def_congr (def_ex (def_ex (def_and
      (def_subst (K.def_recValue K.def_powerStep) ![.constant a,.var 0,.var 1])
      (def_and (def_subst (K.def_recValue K.def_powerStep) ![.constant b,.var 0,.var 2])
        (K.def_equino (.var 1) (.var 2))))))
    intro v; rfl
  have hforall := N.induction (p := fun n => ∃ x y, K.RecValue K.PowerStep a n x ∧
    K.RecValue K.PowerStep b n y ∧ Equinumerous K.pair x y) hd
    (by
      refine ⟨N.powAt a N.zeroN,N.powAt b N.zeroN,N.powAt_spec a N.zeroN,N.powAt_spec b N.zeroN,?_⟩
      rw [N.powAt_zero,N.powAt_zero]
      exact h)
    (by
      intro n hn ⟨x,y,hx,hy,he⟩
      let t : {x // E x N.w} := ⟨n,hn⟩
      have hx' := (N.powAt_iff a t x).1 hx
      have hy' := (N.powAt_iff b t y).1 hy
      rw [← hx',← hy'] at he
      obtain ⟨f⟩ := (K.equino_iff _ _).1 he
      let g := WeakBoffa.powerLift K.ext K.sep (N.powAt_power a t) (N.powAt_power b t) f
      exact ⟨_,_,N.powAt_spec a (N.succN t),N.powAt_spec b (N.succN t),K.equinoOfInternal g⟩)
  intro n
  obtain ⟨x,y,hx,hy,hq⟩ := hforall n.val n.property
  rw [(N.powAt_iff a n x).1 hx,(N.powAt_iff b n y).1 hy]
  exact hq

theorem powAt_shift (a : M) (n : {x // E x N.w}) :
    N.powAt (Marked.full K a) n = N.powAt a (N.succN n) := by
  have hd : Def E (fun v : Fin 1 → M => ∃ t x,
      K.succ (v 0) = t ∧ K.RecValue K.PowerStep (Marked.full K a) (v 0) x ∧
      K.RecValue K.PowerStep a t x) := by
    apply def_congr (def_ex (def_ex (def_and (K.def_succ (.var 0) (.var 1))
      (def_and (def_subst (K.def_recValue K.def_powerStep) ![.constant (Marked.full K a),.var 0,.var 2])
        (def_subst (K.def_recValue K.def_powerStep) ![.constant a,.var 1,.var 2])))))
    intro v; rfl
  have hh := N.induction (p := fun n => ∃ t x, K.succ n = t ∧
      K.RecValue K.PowerStep (Marked.full K a) n x ∧ K.RecValue K.PowerStep a t x) hd
    (by
      have h0 : N.powAt a (N.succN N.zeroN) = Marked.full K a := by
        apply K.ext
        intro x
        have h := N.powAt_power a N.zeroN
        rw [N.powAt_zero] at h
        exact (h x).trans ((Marked.full_spec K a) x).symm
      refine ⟨_,Marked.full K a,rfl,?_,?_⟩
      · have hz := N.powAt_spec (Marked.full K a) N.zeroN
        rw [N.powAt_zero] at hz
        exact hz
      · exact h0 ▸ N.powAt_spec a (N.succN N.zeroN))
    (by
      intro i hi ⟨t,x,ht,hx,hy⟩
      let n : {x // E x N.w} := ⟨i,hi⟩
      have hs : N.powAt (Marked.full K a) n = N.powAt a (N.succN n) := by
        rw [(N.powAt_iff _ n x).1 hx,(N.powAt_iff _ (N.succN n) x).1 (by change K.RecValue K.PowerStep a (K.succ _) x; rw [ht]; exact hy)]
      have hs' : N.powAt (Marked.full K a) (N.succN n) = N.powAt a (N.succN (N.succN n)) := by
        apply K.ext
        intro z
        rw [N.powAt_power (Marked.full K a) n,N.powAt_power a (N.succN n),hs]
      refine ⟨_,N.powAt a (N.succN (N.succN n)),rfl,?_,N.powAt_spec a (N.succN (N.succN n))⟩
      exact hs' ▸ N.powAt_spec (Marked.full K a) (N.succN n))
    n.val n.property
  obtain ⟨t,x,ht,hx,hy⟩ := hh
  exact ((N.powAt_iff _ n x).1 hx).trans ((N.powAt_iff _ (N.succN n) x).1 (by change K.RecValue K.PowerStep a (K.succ _) x; rw [ht]; exact hy)).symm

end NatDomain
end StrictHomogeneity.Untagged.ZFKit

#print axioms StrictHomogeneity.Untagged.ZFKit.NatDomain.powAt_graph
#print axioms StrictHomogeneity.Untagged.ZFKit.NatDomain.powAt_equino
#print axioms StrictHomogeneity.Untagged.ZFKit.NatDomain.powAt_shift
