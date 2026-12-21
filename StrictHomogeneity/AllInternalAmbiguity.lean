import StrictHomogeneity.InternalTowerAmbiguity

namespace StrictHomogeneity
open DefinableMaps Untagged

namespace ZFKitAux
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E)
variable (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
include hj

theorem auto_pair (a b : M) : j (pair K.pair a b) = pair K.pair (j a) (j b) := by
  apply K.ext
  intro z
  obtain ⟨u,rfl⟩ := j.surjective z
  rw [hj,pair_mem K.pair,pair_mem K.pair]
  simp

theorem auto_ordered (a b : M) :
    j (ordered K.pair a b) = ordered K.pair (j a) (j b) := by
  simp only [ordered,sing,auto_pair K j hj]

theorem auto_edge (f i y : M) :
    K.Edge (j f) (j i) (j y) ↔ K.Edge f i y := by
  change E (ordered K.pair (j i) (j y)) (j f) ↔ _
  rw [← auto_ordered K j hj,hj]

theorem auto_power_history {a n f : M} (h : K.History K.PowerStep a n f) :
    K.History K.PowerStep (j a) (j n) (j f) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i y he
    obtain ⟨i,rfl⟩ := j.surjective i
    obtain ⟨y,rfl⟩ := j.surjective y
    exact (hj _ _).2 (h.1 _ _ ((auto_edge K j hj _ _ _).1 he))
  · intro i hi
    obtain ⟨i,rfl⟩ := j.surjective i
    obtain ⟨y,hy,hu⟩ := h.2.1 i ((hj _ _).1 hi)
    refine ⟨j y,(auto_edge K j hj _ _ _).2 hy,?_⟩
    intro z hz
    obtain ⟨z,rfl⟩ := j.surjective z
    exact congrArg j (hu z ((auto_edge K j hj _ _ _).1 hz))
  · intro ho
    have ho' : E (j K.zero) (j n) := by rw [K.auto_zero j hj]; exact ho
    have he := (auto_edge K j hj f K.zero a).2 (h.2.2.1 ((hj _ _).1 ho'))
    rwa [K.auto_zero j hj] at he
  · intro i t x y ht hs hx hy
    obtain ⟨i,rfl⟩ := j.surjective i
    obtain ⟨t,rfl⟩ := j.surjective t
    obtain ⟨x,rfl⟩ := j.surjective x
    obtain ⟨y,rfl⟩ := j.surjective y
    rw [← K.auto_succ j hj] at hs
    exact WeakBoffa.auto_power j hj (h.2.2.2 i t x y ((hj _ _).1 ht)
      (j.injective hs) ((auto_edge K j hj _ _ _).1 hx) ((auto_edge K j hj _ _ _).1 hy))

theorem auto_recPower {a n y : M} (h : K.RecValue K.PowerStep a n y) :
    K.RecValue K.PowerStep (j a) (j n) (j y) := by
  obtain ⟨s,f,hs,hf,he⟩ := h
  refine ⟨j s,j f,?_,auto_power_history K j hj hf,(auto_edge K j hj _ _ _).2 he⟩
  rw [← K.auto_succ j hj,hs]

variable {K} (N : K.NatDomain)

def autoN (n : {x // E x N.w}) : {x // E x N.w} :=
  ⟨j n.val, N.auto_mem j hj n.property⟩

theorem auto_powAt (a : M) (n : {x // E x N.w}) :
    j (N.powAt a n) = N.powAt (j a) (autoN j hj N n) := by
  exact ((N.powAt_iff (j a) (autoN j hj N n) _).1
    (auto_recPower K j hj (N.powAt_spec a n))).symm

end ZFKitAux

namespace TypedFml
variable {M : Type} {E : M → M → Prop}

/-- The standard finite many-sorted truth transfer lemma. -/
theorem sat_iso {B C : ℕ → M} (f : ∀ i, InternalBijection E (B i) (C i))
    (hmem : ∀ i (x : {x // E x (B i)}) (y : {y // E y (B (i+1))}),
      E ((f i).equiv x).val ((f (i+1)).equiv y).val ↔ E x.val y.val)
    {n : ℕ} {ρ : Fin n → ℕ} (φ : TypedFml ρ) (v w : Fin n → M)
    (hv : ∀ i, (f (ρ i)).rel (v i) (w i)) :
    sat E B φ v ↔ sat E C φ w := by
  induction φ with
  | bot => rfl
  | @eq n ρ i j he =>
    simp only [sat]
    have hi := hv i
    have hj := hv j
    rw [← he] at hj
    obtain ⟨hi,hi'⟩ := hi
    obtain ⟨hj,hj'⟩ := hj
    rw [← hi',← hj']
    exact ⟨fun h => congrArg (fun x => ((f (ρ i)).equiv x).val) (Subtype.ext h),
      fun h => congrArg Subtype.val ((f (ρ i)).equiv.injective (Subtype.ext h))⟩
  | @mem n ρ i j he =>
    simp only [sat]
    have hi := hv i
    have hj := hv j
    rw [he] at hj
    obtain ⟨hi,hi'⟩ := hi
    obtain ⟨hj,hj'⟩ := hj
    rw [← hi',← hj']
    exact (hmem (ρ i) ⟨v i,hi⟩ ⟨v j,hj⟩).symm
  | imp p q ip iq => exact imp_congr (ip v w hv) (iq v w hv)
  | @all n ρ k φ ih =>
    simp only [sat]
    constructor
    · intro h y hy
      obtain ⟨x,hx⟩ := (f k).equiv.surjective ⟨y,hy⟩
      have hrel : ∀ i, (f (Fin.snoc (α := fun _ => ℕ) ρ k i)).rel (Fin.snoc (α := fun _ => M) v x.val i) (Fin.snoc (α := fun _ => M) w y i) := by
        intro i
        refine Fin.lastCases ?_ (fun a => ?_) i
        · simp only [Fin.snoc_last, Fin.snoc_last (α := fun _ => ℕ) k ρ]
          have hh : (f k).rel x.val y := ⟨x.property,congrArg Subtype.val hx⟩
          exact (congrArg (fun t => (f t).rel x.val y) (Fin.snoc_last (α := fun _ => ℕ) k ρ)).mpr hh
        · simp only [Fin.snoc_castSucc]
          exact (congrArg (fun t => (f t).rel (v a) (w a)) (Fin.snoc_castSucc (α := fun _ => ℕ) k ρ a)).mpr (hv a)
      exact (ih _ _ hrel).1 (h _ x.property)
    · intro h x hx
      let y := (f k).equiv ⟨x,hx⟩
      have hrel : ∀ i, (f (Fin.snoc (α := fun _ => ℕ) ρ k i)).rel (Fin.snoc (α := fun _ => M) v x i) (Fin.snoc (α := fun _ => M) w y.val i) := by
        intro i
        refine Fin.lastCases ?_ (fun a => ?_) i
        · simp only [Fin.snoc_last, Fin.snoc_last (α := fun _ => ℕ) k ρ]
          have hh : (f k).rel x y.val := ⟨hx,rfl⟩
          exact (congrArg (fun t => (f t).rel x y.val) (Fin.snoc_last (α := fun _ => ℕ) k ρ)).mpr hh
        · simp only [Fin.snoc_castSucc]
          exact (congrArg (fun t => (f t).rel (v a) (w a)) (Fin.snoc_castSucc (α := fun _ => ℕ) k ρ a)).mpr (hv a)
      exact (ih _ _ hrel).2 (h _ y.property)

variable [Nonempty M]

noncomputable def lifted (K : ZFKit E) {a b : M} (f : InternalBijection E a b) :
    ∀ n, InternalBijection E (WeakBoffa.tower K.power a n) (WeakBoffa.tower K.power b n)
  | 0 => f
  | n+1 => WeakBoffa.powerLift K.ext K.sep (WeakBoffa.tower_power K.power a n)
    (WeakBoffa.tower_power K.power b n) (lifted K f n)

theorem lifted_mem (K : ZFKit E) {a b : M} (f : InternalBijection E a b) (n : ℕ)
    (x : {x // E x (WeakBoffa.tower K.power a n)})
    (y : {y // E y (WeakBoffa.tower K.power a (n+1))}) :
    E ((lifted K f n).equiv x).val ((lifted K f (n+1)).equiv y).val ↔ E x.val y.val :=
  WeakBoffa.powerLift_mem K.ext K.sep (WeakBoffa.tower_power K.power a n)
    (WeakBoffa.tower_power K.power b n) (lifted K f n) y x

def sentenceAt (φ : TypedFml (Fin.elim0 : Fin 0 → ℕ)) (a : M) : Prop :=
  φ.relativize.eval E Empty.elim ![a]

theorem sentenceAt_equino (K : ZFKit E) {a b : M} (h : Equinumerous K.pair a b)
    (φ : TypedFml (Fin.elim0 : Fin 0 → ℕ)) :
    sentenceAt (E := E) φ a ↔ sentenceAt (E := E) φ b := by
  obtain ⟨f⟩ := (K.equino_iff _ _).1 h
  have hleft := φ.relativize_eval (WeakBoffa.tower K.power a)
    (WeakBoffa.tower_power K.power a) (Fin.elim0 : Fin 0 → M)
  have hright := φ.relativize_eval (WeakBoffa.tower K.power b)
    (WeakBoffa.tower_power K.power b) (Fin.elim0 : Fin 0 → M)
  have hh := sat_iso (lifted K f) (lifted_mem K f) φ Fin.elim0 Fin.elim0 (fun i => i.elim0)
  change φ.relativize.eval E Empty.elim ![a] ↔ φ.relativize.eval E Empty.elim ![b]
  have ha : Fin.cons (WeakBoffa.tower K.power a 0) (Fin.elim0 : Fin 0 → M) = ![a] := by
    funext i; fin_cases i; rfl
  have hb : Fin.cons (WeakBoffa.tower K.power b 0) (Fin.elim0 : Fin 0 → M) = ![b] := by
    funext i; fin_cases i; rfl
  rw [ha] at hleft
  rw [hb] at hright
  exact hleft.trans (hh.trans hright.symm)

theorem sentenceAt_auto (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (φ : TypedFml (Fin.elim0 : Fin 0 → ℕ)) (a : M) :
    sentenceAt (E := E) φ (j a) ↔ sentenceAt (E := E) φ a := by
  let ψ := φ.relativize.mapConsts (Empty.elim : Empty → M)
  have h := eval_auto j hj ψ ![a]
  have h' : j ∘ ![a] = ![j a] := by funext i; fin_cases i; rfl
  rw [h'] at h
  rw [Fml.eval_mapConsts,Fml.eval_mapConsts] at h
  simpa only [sentenceAt,show j ∘ (Empty.elim : Empty → M) = Empty.elim from Subsingleton.elim _ _,
    Function.id_comp] using h

end TypedFml

namespace Untagged.ZFKit.NatDomain
variable {M : Type} [Nonempty M] {E : M → M → Prop} {K : ZFKit E} (N : K.NatDomain)
variable (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)

include hj

/-- Uniform ambiguity at every internal natural, for each genuine finite
closed typed sentence; the index is not required to be standard. -/
theorem all_internal_ambiguity (a : M)
    (h : Equinumerous K.pair (j a) (Marked.full K a))
    (φ : TypedFml (Fin.elim0 : Fin 0 → ℕ)) (n : {x // E x N.w}) :
    TypedFml.sentenceAt (E := E) φ (N.powAt a n) ↔
      TypedFml.sentenceAt (E := E) φ a := by
  let p (n : M) := ∃ y, K.RecValue K.PowerStep a n y ∧ TypedFml.sentenceAt (E := E) φ y
  have hdef : Def E (fun v : Fin 1 → M => p (v 0)) := by
    let ψ := φ.relativize.mapConsts (Empty.elim : Empty → M)
    have hd : Def E (fun v : Fin 1 → M => TypedFml.sentenceAt (E := E) φ (v 0)) := by
      refine ⟨ψ,fun v => ?_⟩
      rw [Fml.eval_mapConsts]
      have hv : v = ![v 0] := by funext i; fin_cases i; rfl
      rw [hv]
      rfl
    apply def_congr (def_ex (def_and (def_subst (K.def_recValue K.def_powerStep) ![.constant a,.var 0,.var 1])
      (def_subst hd ![.var 1])))
    intro v; rfl
  have hp (n : {x // E x N.w}) : p n.val ↔ TypedFml.sentenceAt (E := E) φ (N.powAt a n) := by
    constructor
    · rintro ⟨y,hy,hφ⟩
      exact ((N.powAt_iff a n y).1 hy).symm ▸ hφ
    · intro hφ
      exact ⟨_,N.powAt_spec a n,hφ⟩
  have hs : ∀ n, E n N.w → (p n ↔ p (K.succ (j n))) := by
    intro t ht
    let n : {x // E x N.w} := ⟨t,ht⟩
    let u := ZFKitAux.autoN j hj N n
    have h0 := (TypedFml.sentenceAt_auto j hj φ (N.powAt a n)).symm
    rw [ZFKitAux.auto_powAt j hj N a n] at h0
    have h1 := TypedFml.sentenceAt_equino K (N.powAt_equino h u) φ
    rw [N.powAt_shift a u] at h1
    exact (hp n).trans (h0.trans (h1.trans (hp (N.succN u)).symm))
  have hh := N.uniform_of_twisted_shift j hj hdef hs n.val n.property
  have h0 := hp N.zeroN
  rw [N.powAt_zero] at h0
  exact (hp n).symm.trans (hh.trans h0)

end Untagged.ZFKit.NatDomain
end StrictHomogeneity

#print axioms StrictHomogeneity.Untagged.ZFKit.NatDomain.all_internal_ambiguity
