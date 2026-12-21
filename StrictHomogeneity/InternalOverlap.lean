import StrictHomogeneity.InternalSimpleFO
import StrictHomogeneity.RankSemantics

/-! Partial results for the proposed replacement of pairwise disjointness.
No statement of full disjointness from the new assumptions is claimed. -/
namespace StrictHomogeneity.RealEmpty.InternalOverlap
open FirstOrder Language DefinableMaps
open InternalReduced (Sub Edge)
open InternalSimple (tier_sub shift_coherence shift_empty)
variable {M I : Type} {R : M → M → Prop} {F : M → M}
variable {s : I → I} {P e : I → M} {zero : I}
variable (hp : HasPairs R)
variable (hemp : ∀ i x, ¬ R x (e i))
variable (hpow : ∀ i y, R y (P (s i)) ↔ ((∃ x, R x y) ∧ Sub R y (P i)) ∨ y = e i)
variable (hrange : ∀ i x, R x (P i) → R (F x) (P (s i)))
variable (hsurj : ∀ i y, R y (P (s i)) → ∃ x, R x (P i) ∧ F x = y)
variable (hadj : ∀ i x y, R x (P i) ∧ R y (P (s i)) → (R x y ↔ R (F x) (F y)))
variable (hexcl : ∀ i x y, R x (P i) → R y x → ¬ R y (P i))
variable (hedist : Function.Injective e)

/- Membership exclusion implies disjointness of every adjacent pair. -/
include hp hpow hexcl in
theorem adjacent_disjoint (i : I) (x : M) (hx : R x (P i))
    (hy : R x (P (s i))) : False := by
  have hsing : R (sing hp x) (P (s i)) :=
    (hpow i _).2 (Or.inl ⟨⟨x,(sing_mem hp x x).2 rfl⟩,
      fun v hv => (sing_mem hp x v).1 hv ▸ hx⟩)
  exact hexcl (s i) _ x hsing ((sing_mem hp x x).2 rfl) hy

/- With exhaustion, even the initial tier has no empty objects. -/
include hemp hpow hrange hsurj hadj hedist in
theorem base_nonempty_objects (hszero : ∀ i, s i ≠ zero)
    (hexhaust : ∀ x, (¬ ∃ y, R y x) → ∃ i, x = e i)
    (x : M) (hx : R x (P zero)) : ∃ y, R y x := by
  classical
  by_contra hn
  obtain ⟨i,rfl⟩ := hexhaust x hn
  have hF := shift_empty s P e hemp hpow hrange hsurj hadj i
  have hy : R (e (s i)) (P (s zero)) := hF ▸ hrange zero (e i) hx
  rcases (hpow zero _).1 hy with h|h
  · obtain ⟨v,hv⟩ := h.1
    exact hemp (s i) v hv
  · exact hszero i (hedist h)

/- The direct-image law transports a member of an overlapping base object
back INTO the base intersection, but only after applying the external F. -/
include hemp hpow hrange hsurj hadj in
theorem overlap_member_transport (i : I) (x y : M)
    (hx0 : R x (P zero)) (hxi : R x (P (s i))) (hy : R y x) :
    R (F y) (P zero) ∧ R (F y) (P (s i)) := by
  have h1 := (shift_coherence s P e hemp hpow hrange hsurj hadj i hxi (F y)).2 ⟨y,hy,rfl⟩
  exact ⟨tier_sub s P e hemp hpow zero (hrange zero x hx0) _ h1,
    hrange i y (tier_sub s P e hemp hpow i hxi _ hy)⟩

def Overlap (P : I → M) (R : M → M → Prop) (x : M) :=
  ∃ i j, i ≠ j ∧ R x (P i) ∧ R x (P j)

/- Internal Foundation, applied to an internal set containing EXACTLY the
overlap objects, proves that any overlap entails a base overlap. This uses
no external well-foundedness of R, nor any induction on external F. -/
include hemp hpow hedist in
theorem foundation_reduction
    (hpred : ∀ i, i ≠ zero → ∃ j, s j = i)
    (hf : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ v, R v y → ¬ R v a)
    (hset : ∃ a, ∀ x, R x a ↔ Overlap P R x)
    (hov : ∃ x, Overlap P R x) :
    ∃ i x, i ≠ zero ∧ R x (P zero) ∧ R x (P i) := by
  classical
  obtain ⟨a,ha⟩ := hset
  obtain ⟨x,hx,hmin⟩ := hf a ⟨hov.choose,(ha _).2 hov.choose_spec⟩
  obtain ⟨i,j,hij,hi,hj⟩ := (ha x).1 hx
  by_cases hi0 : i = zero
  · subst i; exact ⟨j,x,Ne.symm hij,hi,hj⟩
  by_cases hj0 : j = zero
  · subst j; exact ⟨i,x,hij,hj,hi⟩
  obtain ⟨k,rfl⟩ := hpred i hi0
  obtain ⟨l,rfl⟩ := hpred j hj0
  have hkl : k ≠ l := fun h => hij (congrArg s h)
  have hne : ∃ y, R y x := by
    by_contra h
    have hk : x = e k := ((hpow k x).1 hi).resolve_left (fun p => h p.1)
    have hl : x = e l := ((hpow l x).1 hj).resolve_left (fun p => h p.1)
    exact hkl (hedist (hk.symm.trans hl))
  obtain ⟨y,hy⟩ := hne
  exact False.elim (hmin y hy ((ha y).2
    ⟨k,l,hkl,tier_sub s P e hemp hpow k hi y hy,tier_sub s P e hemp hpow l hj y hy⟩))

/- The overlap set is internally available in the pure membership language.
The index set and tier graph are actual model objects. -/
theorem overlap_set_exists {w g : M} (hs : PureSeparation R)
    (hu : CoherentTagged.HasUnions R) (P : {i // R i w} → M)
    (hgraph : ∀ (i : {i // R i w}) p, Edge R g i.val p ↔ p = P i) :
    ∃ a, ∀ x, R x a ↔ Overlap P R x := by
  classical
  obtain ⟨u,hu₁⟩ := hu g
  obtain ⟨v,hu₂⟩ := hu u
  obtain ⟨b,hu₃⟩ := hu v
  have hb (i : {i // R i w}) (x : M) (hx : R x (P i)) : R x b := by
    obtain ⟨t,⟨a,c,_,hc,ht⟩,hg⟩ := (hgraph i (P i)).2 rfl
    exact (hu₃ x).2 ⟨P i,(hu₂ _).2 ⟨c,(hu₁ _).2 ⟨t,hg,(ht c).2 (Or.inr rfl)⟩,
      (hc (P i)).2 (Or.inr rfl)⟩,hx⟩
  let ψ : Fml Empty 7 :=
    (Fml.mem (.var 3) (.var 0)).conj
    ((Fml.mem (.var 4) (.var 0)).conj
    ((Fml.equal (.var 3) (.var 4)).neg.conj
    ((Marked.Rank.edgeF (.var 1) (.var 3) (.var 5)).conj
    ((Marked.Rank.edgeF (.var 1) (.var 4) (.var 6)).conj
    ((Fml.mem (.var 2) (.var 5)).conj (Fml.mem (.var 2) (.var 6)))))))
  let φ : Fml Empty 3 := ψ.ex.ex.ex.ex
  obtain ⟨a,ha⟩ := hs 2 φ b ![w,g]
  refine ⟨a,fun x => ?_⟩
  have hφ : φ.eval R Empty.elim (Fin.snoc ![w,g] x) ↔
      ∃ i j p q, R i w ∧ R j w ∧ i ≠ j ∧ Edge R g i p ∧ Edge R g j q ∧ R x p ∧ R x q := by
    simp [φ,ψ,Fml.eval_ex,Fml.eval_conj,Fml.eval,Atom.eval,Fin.snoc,Marked.Rank.eval_edgeF,
      Marked.Rank.Edge,Marked.Rank.IsOrdered,Marked.Rank.IsPair,
      InternalReduced.Edge,InternalReduced.Ord,InternalReduced.Pair]
  rw [ha x,hφ]
  constructor
  · rintro ⟨_,i,j,p,q,hi,hj,hij,hp,hq,hxp,hxq⟩
    exact ⟨⟨i,hi⟩,⟨j,hj⟩,fun h => hij (congrArg Subtype.val h),
      (hgraph ⟨i,hi⟩ p).1 hp ▸ hxp,(hgraph ⟨j,hj⟩ q).1 hq ▸ hxq⟩
  · rintro ⟨i,j,hij,hi,hj⟩
    exact ⟨hb i x hi,i.val,j.val,P i,P j,i.property,j.property,
      fun h => hij (Subtype.ext h),(hgraph i _).2 rfl,(hgraph j _).2 rfl,hi,hj⟩

/-- Complete internal version of the reduction; the representation of the
overlap set is derived, not an extra assumption. -/
theorem foundation_reduction_internal {w g : M} (hs : PureSeparation R)
    (hu : CoherentTagged.HasUnions R)
    (P : {i // R i w} → M)
    (hgraph : ∀ (i : {i // R i w}) p, Edge R g i.val p ↔ p = P i)
    (zero : {i // R i w}) (s : {i // R i w} → {i // R i w})
    (e : {i // R i w} → M)
    (hemp : ∀ i x, ¬ R x (e i))
    (hpow : ∀ i y, R y (P (s i)) ↔ ((∃ x, R x y) ∧ Sub R y (P i)) ∨ y = e i)
    (hedist : Function.Injective e)
    (hpred : ∀ i, i ≠ zero → ∃ j, s j = i)
    (hf : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ v, R v y → ¬ R v a)
    (hov : ∃ x, Overlap P R x) :
    ∃ i x, i ≠ zero ∧ R x (P zero) ∧ R x (P i) :=
  foundation_reduction hemp hpow hedist hpred hf
    (overlap_set_exists hs hu P hgraph) hov

/- An intersection of two distinct successor tiers consists of exactly
the nonempty subsets of the intersection of their preceding tiers. -/
include hemp hpow hedist in
theorem intersection_step {i j : I} (hij : i ≠ j) (x : M) :
    (R x (P (s i)) ∧ R x (P (s j))) ↔
    (∃ y, R y x) ∧ ∀ y, R y x → R y (P i) ∧ R y (P j) := by
  classical
  constructor
  · rintro ⟨hi,hj⟩
    have hne : ∃ y, R y x := by
      by_contra hn
      exact hij (hedist (((hpow i x).1 hi).resolve_left (fun h => hn h.1) |>.symm.trans
        (((hpow j x).1 hj).resolve_left (fun h => hn h.1))))
    exact ⟨hne,fun y hy => ⟨tier_sub s P e hemp hpow i hi y hy,
      tier_sub s P e hemp hpow j hj y hy⟩⟩
  · rintro ⟨hne,hsub⟩
    exact ⟨(hpow i x).2 (Or.inl ⟨hne,fun y hy => (hsub y hy).1⟩),
      (hpow j x).2 (Or.inl ⟨hne,fun y hy => (hsub y hy).2⟩)⟩

end StrictHomogeneity.RealEmpty.InternalOverlap
#print axioms StrictHomogeneity.RealEmpty.InternalOverlap.adjacent_disjoint
#print axioms StrictHomogeneity.RealEmpty.InternalOverlap.base_nonempty_objects
#print axioms StrictHomogeneity.RealEmpty.InternalOverlap.overlap_member_transport
#print axioms StrictHomogeneity.RealEmpty.InternalOverlap.foundation_reduction
#print axioms StrictHomogeneity.RealEmpty.InternalOverlap.overlap_set_exists
#print axioms StrictHomogeneity.RealEmpty.InternalOverlap.foundation_reduction_internal
#print axioms StrictHomogeneity.RealEmpty.InternalOverlap.intersection_step
