import StrictHomogeneity.InternalReducedFO
set_option linter.unnecessarySeqFocus false

namespace StrictHomogeneity.RealEmpty.InternalSimple
open FirstOrder Language DefinableMaps ExactFO
open InternalReduced (L A T Sub Pair Ord Edge edge)
open CoherentTagged (Successor)
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The common transition guard and the three elementary shift laws,
with the exact nonempty-power condition. No injectivity or direct-image
condition is postulated. -/
def guard : A 9 :=
  mem (v 4) (v 1) ⊓ (mem (v 5) (v 1) ⊓ (successorFO (v 4) (v 5) ⊓
    (edge (v 2) (v 4) (v 6) ⊓ (edge (v 2) (v 5) (v 7) ⊓ edge (v 3) (v 5) (v 8)))))

def powerClause : A 9 :=
  (.all ((mem (v 9) (v 7)).iff (((.ex (mem (v 10) (v 9))) ⊓ subFO (v 9) (v 6)) ⊔ eq (v 9) (v 8))))
def rangeClause : A 9 :=
  .all ((mem (v 9) (v 6)).imp (mem (f (v 9)) (v 7)))
def surjClause : A 9 :=
  .all ((mem (v 9) (v 7)).imp (.ex (mem (v 10) (v 6) ⊓ eq (f (v 10)) (v 9))))
def adjacentClause : A 9 :=
  .all (.all ((mem (v 9) (v 6) ⊓ mem (v 10) (v 7)).imp
      ((mem (v 9) (v 10)).iff (mem (f (v 9)) (f (v 10))))))
def transitionFO : A 4 :=
  (guard.imp (powerClause ⊓ (rangeClause ⊓ (surjClause ⊓ adjacentClause)))).all.all.all.all.all

def Transition {M : Type} (R : M → M → Prop) (F : M → M) (w gp ge : M) : Prop :=
  ∀ n m p q e, R n w ∧ R m w ∧ Successor R n m ∧ Edge R gp n p ∧ Edge R gp m q ∧ Edge R ge m e →
    (∀ y, R y q ↔ ((∃ v, R v y) ∧ InternalReduced.Sub R y p) ∨ y = e) ∧
    (∀ x, R x p → R (F x) q) ∧
    (∀ y, R y q → ∃ x, R x p ∧ F x = y) ∧
    (∀ x y, R x p ∧ R y q → (R x y ↔ R (F x) (F y)))

structure Core {M : Type} (R : M → M → Prop) (F : M → M) (z w gp ge : M) : Prop where
  zero : (¬ (∃ v, (R v z)))
  omega : ((R z w) ∧ (∀ i, ((R i w) → (∃ j, ((R j w) ∧ (Successor R i j))))))
  least : (∀ a, (((R z a) ∧ (∀ i, ((R i a) → (∃ j, ((R j a) ∧ (Successor R i j)))))) → (InternalReduced.Sub R w a)))
  pDomain : (∀ t, ((R t gp) → (∃ n, (∃ p, ((R n w) ∧ (Ord R t n p))))))
  eDomain : (∀ t, ((R t ge) → (∃ n, (∃ e, (((R n w) ∧ (¬ (n = z))) ∧ (Ord R t n e))))))
  pTotal : (∀ n, ((R n w) → (∃ v, ((Edge R gp n v) ∧ (∀ u, ((Edge R gp n u) → (u = v)))))))
  eTotal : (∀ n, (((R n w) ∧ (¬ (n = z))) → (∃ v, ((Edge R ge n v) ∧ (∀ u, ((Edge R ge n u) → (u = v)))))))
  empty : (∀ n, (∀ e, ((((R n w) ∧ (¬ (n = z))) ∧ (Edge R ge n e)) → (¬ (∃ v, (R v e))))))
  distinct : (∀ n, (∀ m, (∀ e, ((((R n w) ∧ (¬ (n = z))) ∧ (((R m w) ∧ (¬ (m = z))) ∧ ((Edge R ge n e) ∧ (Edge R ge m e)))) → (n = m)))))
  disjoint : (∀ n, (∀ m, (∀ p, (∀ q, (∀ x, (((R n w) ∧ ((R m w) ∧ ((Edge R gp n p) ∧ ((Edge R gp m q) ∧ ((R x p) ∧ (R x q)))))) → (n = m)))))))
  outside : (∀ x, ((¬ (∃ n, (∃ p, ((R n w) ∧ ((Edge R gp n p) ∧ (R x p)))))) → ((F x) = x)))
  transition : Transition R F w gp ge

variable {M : Type} [InternalReduced.L.Structure M]

@[simp] theorem eval_transition (z w gp ge : M) :
    sat transitionFO ![z,w,gp,ge] ↔ Transition (rel (C := Empty) M) (shift (C := Empty) M) w gp ge := by
  simp [transitionFO,guard,powerClause,rangeClause,surjClause,adjacentClause,Transition,InternalReduced.Sub,Fin.snoc] <;> rfl

def body : A 4 :=
  InternalReduced.zeroFO ⊓ (InternalReduced.omegaFO ⊓ (InternalReduced.leastFO ⊓
  (InternalReduced.pDomainFO ⊓ (InternalReduced.eDomainFO ⊓ (InternalReduced.pTotalFO ⊓
  (InternalReduced.eTotalFO ⊓ (InternalReduced.emptyFO ⊓ (InternalReduced.distinctFO ⊓
  (InternalReduced.disjointFO ⊓ (InternalReduced.outsideFO ⊓ transitionFO))))))))))

def hierarchyAx : A 0 := body.ex.ex.ex.ex

theorem eval_body (z w gp ge : M) :
    sat body ![z,w,gp,ge] ↔ Core (rel (C := Empty) M) (shift (C := Empty) M) z w gp ge := by
  simp only [body,sat_inf,InternalReduced.eval_zero,InternalReduced.eval_omega,
    InternalReduced.eval_least,InternalReduced.eval_pDomain,InternalReduced.eval_eDomain,
    InternalReduced.eval_pTotal,InternalReduced.eval_eTotal,InternalReduced.eval_empty,
    InternalReduced.eval_distinct,InternalReduced.eval_disjoint,InternalReduced.eval_outside,eval_transition]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
  · intro h
    exact ⟨h.zero,h.omega,h.least,h.pDomain,h.eDomain,h.pTotal,h.eTotal,h.empty,h.distinct,h.disjoint,h.outside,h.transition⟩

theorem eval_hierarchy :
    M ⊨ hierarchyAx ↔ ∃ z w gp ge : M,
      Core (rel (C := Empty) M) (shift (C := Empty) M) z w gp ge := by
  rw [sentence_eval]
  simp only [hierarchyAx,sat_ex]
  apply exists_congr; intro z
  apply exists_congr; intro w
  apply exists_congr; intro gp
  apply exists_congr; intro ge
  have h : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) z) w) gp) ge = ![z,w,gp,ge] := by
    funext i; fin_cases i <;> rfl
  rw [h,eval_body]

end StrictHomogeneity.RealEmpty.InternalSimple

namespace StrictHomogeneity.RealEmpty.InternalSimple
open FirstOrder Language DefinableMaps ExactFO
open InternalReduced (L A T Sub Pair Ord Edge)
open CoherentTagged (Successor)

section Semantic
variable {M : Type} {R : M → M → Prop} {F : M → M} {z w gp ge : M}

/-- Foundation on a pair excludes mutual membership, with no extensionality
assumption at empty objects. -/
theorem no_cycle (hp : HasPairs R)
    (hf : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ v, R v y → ¬ R v a)
    {a b : M} (hab : R a b) (hba : R b a) : False := by
  obtain ⟨y,hy,hmin⟩ := hf (pair hp a b) ⟨a,(pair_mem hp a b a).2 (Or.inl rfl)⟩
  rcases (pair_mem hp a b y).1 hy with h|h
  · rw [h] at hmin
    exact hmin b hba ((pair_mem hp a b b).2 (Or.inr rfl))
  · rw [h] at hmin
    exact hmin a hab ((pair_mem hp a b a).2 (Or.inl rfl))

theorem successor_inj (hp : HasPairs R)
    (hf : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ v, R v y → ¬ R v a)
    {n m k : M} (hn : Successor R n k) (hm : Successor R m k) : n = m := by
  rcases (hm n).1 ((hn n).2 (Or.inr rfl)) with h|h
  · rcases (hn m).1 ((hm m).2 (Or.inr rfl)) with h'|h'
    · exact False.elim (no_cycle hp hf h h')
    · exact h'.symm
  · exact h

/-- The nonzero members of the least inductive set are successors.
The subset used here is defined in the pure membership language. -/
theorem predecessor (C : Core R F z w gp ge) (hs : PureSeparation R) :
    ∀ m, R m w ∧ m ≠ z → ∃ n, R n w ∧ Successor R n m := by
  classical
  let φ : Fml Empty 3 := (Fml.equal (.var 2) (.var 0)).neg.imp
    (.ex ((Fml.mem (.var 3) (.var 1)).conj
      (.all ((Fml.mem (.var 4) (.var 2)).iff'
        ((Fml.mem (.var 4) (.var 3)).neg.imp (Fml.equal (.var 4) (.var 3)))))))
  obtain ⟨a,ha⟩ := hs 2 φ w ![z,w]
  have ha' (m : M) : R m a ↔ R m w ∧
      (m = z ∨ ∃ n, R n w ∧ Successor R n m) := by
    simp [φ,Fml.eval,Fml.eval_ex,Fml.eval_conj,Fml.eval_iff',Atom.eval,Fin.snoc] at ha
    rw [ha m]
    constructor
    · rintro ⟨hm,h⟩
      refine ⟨hm,?_⟩
      by_cases hz : m = z
      · exact Or.inl hz
      · obtain ⟨n,hn,hh⟩ := h hz
        exact Or.inr ⟨n,hn,fun x => (hh x).trans (by tauto)⟩
    · rintro ⟨hm,h|h⟩
      · exact ⟨hm,fun hn => False.elim (hn h)⟩
      · obtain ⟨n,hn,hh⟩ := h
        exact ⟨hm,fun _ => ⟨n,hn,fun x => (hh x).trans (by tauto)⟩⟩
  have hind : R z a ∧ ∀ n, R n a → ∃ m, R m a ∧ Successor R n m := by
    refine ⟨(ha' z).2 ⟨C.omega.1,Or.inl rfl⟩,?_⟩
    intro n hn
    have hn' := (ha' n).1 hn |>.1
    obtain ⟨m,hm,hsucc⟩ := C.omega.2 n hn'
    exact ⟨m,(ha' m).2 ⟨hm,Or.inr ⟨n,hn',hsucc⟩⟩,hsucc⟩
  intro m hm
  exact ((ha' m).1 (C.least a hind m hm.1)).2.resolve_left hm.2

/- Abstract adjacent tiers. All the following deductions are local;
the index type may be nonstandard and need not be externally well-founded. -/
section Chain
variable {I : Type} (s : I → I) (P e : I → M)
variable (he : ∀ a b, (∃ x, R x a) → (∀ x, R x a ↔ R x b) → a = b)
variable (hp : HasPairs R)
variable (hemp : ∀ i x, ¬ R x (e i))
variable (hpow : ∀ i y, R y (P (s i)) ↔ ((∃ x, R x y) ∧ InternalReduced.Sub R y (P i)) ∨ y = e i)
variable (hrange : ∀ i x, R x (P i) → R (F x) (P (s i)))
variable (hsurj : ∀ i y, R y (P (s i)) → ∃ x, R x (P i) ∧ F x = y)
variable (hadj : ∀ i x y, R x (P i) ∧ R y (P (s i)) → (R x y ↔ R (F x) (F y)))

include hemp hpow in
theorem tier_sub (i : I) {y : M} (hy : R y (P (s i))) : InternalReduced.Sub R y (P i) := by
  rcases (hpow i y).1 hy with h|rfl
  · exact h.2
  · intro x hx; exact False.elim (hemp i x hx)

include hp hpow hadj in
theorem shift_injective (i : I) {x y : M} (hx : R x (P i)) (hy : R y (P i))
    (h : F x = F y) : x = y := by
  let a := sing hp x
  have ha : R a (P (s i)) := (hpow i a).2 (Or.inl
    ⟨⟨x,(sing_mem hp x x).2 rfl⟩,fun t ht => (sing_mem hp x t).1 ht ▸ hx⟩)
  have hh := (hadj i x a ⟨hx,ha⟩).1 ((sing_mem hp x x).2 rfl)
  rw [h] at hh
  exact ((sing_mem hp x y).1 ((hadj i y a ⟨hy,ha⟩).2 hh)).symm

include hemp hpow hrange hsurj hadj in
theorem shift_coherence (i : I) {y : M} (hy : R y (P (s i))) :
    ∀ u, R u (F y) ↔ ∃ x, R x y ∧ F x = u := by
  intro u
  constructor
  · intro hu
    have hu' := tier_sub s P e hemp hpow (s i) (hrange (s i) y hy) u hu
    obtain ⟨x,hx,rfl⟩ := hsurj i u hu'
    exact ⟨x,(hadj i x y ⟨hx,hy⟩).2 hu,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (hadj i x y ⟨tier_sub s P e hemp hpow i hy x hx,hy⟩).1 hx

include hpow hsurj in
theorem tier_nonempty (i : I) : ∃ x, R x (P i) := by
  obtain ⟨x,hx,_⟩ := hsurj i (e i) ((hpow i _).2 (Or.inr rfl))
  exact ⟨x,hx⟩

include he hemp hpow hrange hsurj hadj in
theorem shift_tier (i : I) : F (P i) = P (s i) := by
  have hp' : R (P i) (P (s i)) := (hpow i _).2 (Or.inl
    ⟨tier_nonempty s P e hpow hsurj i,fun _ h => h⟩)
  have hx := shift_coherence s P e hemp hpow hrange hsurj hadj i hp'
  have hmem (u : M) : R u (F (P i)) ↔ R u (P (s i)) := by
    rw [hx]
    exact ⟨fun ⟨x,hx,h⟩ => h ▸ hrange i x hx,hsurj i u⟩
  obtain ⟨u,hu⟩ := tier_nonempty s P e hpow hsurj (s i)
  exact he _ _ ⟨u,(hmem u).2 hu⟩ hmem

include hemp hpow hrange hsurj hadj in
theorem shift_empty (i : I) : F (e i) = e (s i) := by
  have hy := (hpow i (e i)).2 (Or.inr rfl)
  have h := (hpow (s i) (F (e i))).1 (hrange (s i) _ hy)
  rcases h with ⟨⟨u,hu⟩,_⟩|h
  · obtain ⟨x,hx,_⟩ := (shift_coherence s P e hemp hpow hrange hsurj hadj i hy u).1 hu
    exact False.elim (hemp i x hx)
  · exact h
end Chain

/-- Recover every deleted clause, for the very same witnesses, relation
and external function. -/
theorem complete_core (C : Core R F z w gp ge)
    (he : ∀ a b, (∃ x, R x a) → (∀ x, R x a ↔ R x b) → a = b)
    (hp : HasPairs R) (hs : PureSeparation R)
    (hf : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ v, R v y → ¬ R v a) :
    InternalReduced.Core R F z w gp ge := by
  classical
  let I := {x // R x w}
  let s (i : I) : I := ⟨Classical.choose (C.omega.2 i.val i.property),
    (Classical.choose_spec (C.omega.2 i.val i.property)).1⟩
  have hspec (i : I) : Successor R i.val (s i).val :=
    (Classical.choose_spec (C.omega.2 i.val i.property)).2
  have hzero {n m : M} (h : Successor R n m) : m ≠ z :=
    fun hz => C.zero ⟨n,hz ▸ (h n).2 (Or.inr rfl)⟩
  let P (i : I) := Classical.choose (C.pTotal i.val i.property)
  have hP (i : I) : Edge R gp i.val (P i) :=
    (Classical.choose_spec (C.pTotal i.val i.property)).1
  have hPu (i : I) (v : M) (hv : Edge R gp i.val v) : v = P i :=
    (Classical.choose_spec (C.pTotal i.val i.property)).2 v hv
  let e (i : I) := Classical.choose (C.eTotal (s i).val ⟨(s i).property,hzero (hspec i)⟩)
  have hE (i : I) : Edge R ge (s i).val (e i) :=
    (Classical.choose_spec (C.eTotal (s i).val ⟨(s i).property,hzero (hspec i)⟩)).1
  have hEu (i : I) (v : M) (hv : Edge R ge (s i).val v) : v = e i :=
    (Classical.choose_spec (C.eTotal (s i).val ⟨(s i).property,hzero (hspec i)⟩)).2 v hv
  have tr (i : I) := C.transition i.val (s i).val (P i) (P (s i)) (e i)
    ⟨i.property,(s i).property,hspec i,hP i,hP (s i),hE i⟩
  have hemp (i : I) (x : M) : ¬ R x (e i) := fun hx =>
    C.empty (s i).val (e i) ⟨⟨(s i).property,hzero (hspec i)⟩,hE i⟩ ⟨x,hx⟩
  have hpow (i : I) := (tr i).1
  have hrange (i : I) := (tr i).2.1
  have hsurj (i : I) := (tr i).2.2.1
  have hadj (i : I) := (tr i).2.2.2
  have hinj (i : I) (x y : M) := @shift_injective M R F I s P e hp hpow hadj i x y
  have hcoh (i : I) (y : M) := @shift_coherence M R F I s P e hemp hpow hrange hsurj hadj i y
  have htier (i : I) := shift_tier s P e he hemp hpow hrange hsurj hadj i
  have heshift (i : I) := shift_empty s P e hemp hpow hrange hsurj hadj i
  refine ⟨C.zero,C.omega,C.least,C.omega.2,?_,?_,predecessor C hs,
    C.pDomain,C.eDomain,C.pTotal,C.eTotal,C.empty,C.distinct,C.disjoint,?_,C.outside,?_⟩
  · rintro n m k ⟨_,_,_,hn,hm⟩
    exact successor_inj hp hf hn hm
  · intro n _ hn
    exact hzero hn rfl
  · rintro n m p q d ⟨hn,hm,hsucc,hp',hq',hd⟩
    let i : I := ⟨n,hn⟩
    have hm' : (s i).val = m := InternalReduced.succ_unique he (hspec i) hsucc
    have hp'' := hPu i p hp'
    have hq'' := hPu (s i) q (hm'.symm ▸ hq')
    have hd' := hEu i d (hm'.symm ▸ hd)
    subst p q d
    exact ⟨hpow i,hrange i,fun x y h => hinj i x y h.1 h.2.1 h.2.2,hsurj i,
      fun y hy => hcoh i y hy,htier i⟩
  · rintro n m d v ⟨⟨hn,hnz⟩,⟨hm,_⟩,hsucc,hd,hv⟩
    obtain ⟨j,hj,hjn⟩ := predecessor C hs n ⟨hn,hnz⟩
    let i : I := ⟨j,hj⟩
    have hn' : (s i).val = n := InternalReduced.succ_unique he (hspec i) hjn
    have hm' : (s (s i)).val = m :=
      InternalReduced.succ_unique he (hspec (s i)) (hn'.symm ▸ hsucc)
    have hd' := hEu i d (hn'.symm ▸ hd)
    have hv' := hEu (s i) v (hm'.symm ▸ hv)
    rw [hd',hv']; exact heshift i

end Semantic
end StrictHomogeneity.RealEmpty.InternalSimple

namespace StrictHomogeneity.RealEmpty.InternalSimple
open FirstOrder Language DefinableMaps ExactFO
open InternalReduced (L A T Sub Pair Ord Edge)
open CoherentTagged (Successor)

/-- The old axioms imply the new adjacent-membership axiom on the same
carrier and with the same witnesses. -/
theorem simplify_core {M : Type} {R : M → M → Prop} {F : M → M} {z w gp ge : M}
    (C : InternalReduced.Core R F z w gp ge) : Core R F z w gp ge := by
  refine ⟨C.zero,C.omega,C.least,C.pDomain,C.eDomain,C.pTotal,C.eTotal,
    C.empty,C.distinct,C.disjoint,C.outside,?_⟩
  rintro n m p q e h
  obtain ⟨hpow,hrange,hinj,hsurj,hcoh,_⟩ := C.transition n m p q e h
  refine ⟨hpow,hrange,hsurj,?_⟩
  intro x y hxy
  have hsub : InternalReduced.Sub R y p := by
    rcases (hpow y).1 hxy.2 with h'|he
    · exact h'.2
    · intro t ht
      have hmz : m ≠ z := fun h' => C.succZero n h.1 (h' ▸ h.2.2.1)
      exact False.elim (C.empty m e ⟨⟨h.2.1,hmz⟩,h.2.2.2.2.2⟩ ⟨t,he ▸ ht⟩)
  constructor
  · intro hx
    exact (hcoh y hxy.2 (F x)).2 ⟨x,hx,rfl⟩
  · intro hx
    obtain ⟨t,ht,hft⟩ := (hcoh y hxy.2 (F x)).1 hx
    have he := hinj t x ⟨hsub t ht,hxy.1,hft⟩
    exact he ▸ ht

inductive Axiom : A 0 → Prop where
  | ambient {φ} : Exact.Ambient φ → Axiom (ExactFO.pure φ)
  | ext : Axiom InternalReduced.extFO
  | hierarchy : Axiom hierarchyAx

def Theory : InternalReduced.L.Theory := {σ | Axiom σ}

section Models
variable {M : Type} [InternalReduced.L.Structure M]

theorem simpler_to_old (hh : ∀ σ, Axiom σ → M ⊨ σ) :
    ∀ σ, InternalReduced.Axiom σ → M ⊨ σ := by
  intro σ hσ
  cases hσ with
  | ambient h => exact hh _ (.ambient h)
  | ext => exact hh _ .ext
  | hierarchy =>
    obtain ⟨z,w,gp,ge,C⟩ := eval_hierarchy.1 (hh _ .hierarchy)
    have hamb (φ : Fml Empty 0) (h : Exact.Ambient φ) :
        φ.eval (rel (C := Empty) M) Empty.elim Fin.elim0 :=
      (eval_pure φ).1 (hh _ (.ambient h))
    have hp := DefinableMaps.eval_pairingSentence.1 (hamb _ .pair)
    have hf := DefinableMaps.eval_foundationSentence.1 (hamb _ .foundation)
    have hs : PureSeparation (rel (C := Empty) M) := by
      intro n φ a p
      exact (eval_separationOpen φ p a).1 ((eval_closeAll _).1 (hamb _ (.separation n φ)) (Fin.snoc p a))
    exact InternalReduced.eval_hierarchy.2 ⟨z,w,gp,ge,
      complete_core C (InternalReduced.ext_eval.1 (hh _ .ext)) hp hs hf⟩

theorem old_to_simpler (hh : ∀ σ, InternalReduced.Axiom σ → M ⊨ σ) :
    ∀ σ, Axiom σ → M ⊨ σ := by
  intro σ hσ
  cases hσ with
  | ambient h => exact hh _ (.ambient h)
  | ext => exact hh _ .ext
  | hierarchy =>
    obtain ⟨z,w,gp,ge,C⟩ := InternalReduced.eval_hierarchy.1 (hh _ .hierarchy)
    exact eval_hierarchy.2 ⟨z,w,gp,ge,simplify_core C⟩

/-- Model-by-model logical equivalence in the identical first-order
language; stronger than an equivalence of satisfiability. -/
theorem models_iff : (M ⊨ Theory) ↔ (M ⊨ InternalReduced.Theory) := by
  constructor
  · intro h
    exact ⟨simpler_to_old (fun σ hσ => h.realize_of_mem σ hσ)⟩
  · intro h
    exact ⟨old_to_simpler (fun σ hσ => h.realize_of_mem σ hσ)⟩

theorem interprets_NF (hh : ∀ σ, Axiom σ → M ⊨ σ) :
    ∃ a : M, CoherentTagged.NFModel (fun x y : {x // rel (C := Empty) M x a} =>
      rel (C := Empty) M x.val (shift (C := Empty) M y.val)) :=
  InternalReduced.reduced_interprets_NF (simpler_to_old hh)

end Models

theorem satisfiable_iff : InternalSimple.Theory.IsSatisfiable ↔ InternalReduced.Theory.IsSatisfiable := by
  constructor
  · rintro ⟨M⟩
    letI : M ⊨ InternalReduced.Theory := models_iff.1 inferInstance
    exact FirstOrder.Language.Theory.Model.isSatisfiable M
  · rintro ⟨M⟩
    letI : M ⊨ Theory := models_iff.2 inferInstance
    exact FirstOrder.Language.Theory.Model.isSatisfiable M

theorem boffa_to_simple (h : Marked.Rank.BoffaZF.IsSatisfiable) : InternalSimple.Theory.IsSatisfiable :=
  satisfiable_iff.2 (InternalReduced.boffa_to_reduced h)

theorem simple_to_NF (h : InternalSimple.Theory.IsSatisfiable) : WeakBoffa.NFTheory.IsSatisfiable :=
  InternalReduced.reduced_to_NF (satisfiable_iff.1 h)

theorem end_to_end (h : Marked.Rank.BoffaZF.IsSatisfiable) :
    InternalSimple.Theory.IsSatisfiable ∧ WeakBoffa.NFTheory.IsSatisfiable :=
  ⟨boffa_to_simple h,simple_to_NF (boffa_to_simple h)⟩
end StrictHomogeneity.RealEmpty.InternalSimple
