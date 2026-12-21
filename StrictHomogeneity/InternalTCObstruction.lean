import StrictHomogeneity.InternalSimpleFO
import StrictHomogeneity.RankSemantics

/-! The proposed combination of empty exhaustion and transitive membership
exclusion is inconsistent. All induction below is pure-language induction on
the internally existing index set. No external well-foundedness is assumed. -/
namespace StrictHomogeneity.RealEmpty.InternalTCObstruction
set_option linter.unnecessarySeqFocus false
open FirstOrder Language DefinableMaps ExactFO
open InternalReduced (A Edge edge)
open CoherentTagged (Successor)
open InternalSimple (Transition)
variable {M : Type}

def Trans (R : M → M → Prop) (t : M) : Prop :=
  ∀ a b, R a t → R b a → R b t

/-- Strict descendants, defined without a new primitive: membership in every
transitive set containing all the elements of x. In the presence of a
transitive closure this is precisely its membership predicate. -/
def Desc (R : M → M → Prop) (d x : M) : Prop :=
  ∀ t, Trans R t → InternalReduced.Sub R x t → R d t

def Reach (R : M → M → Prop) (d x : M) : Prop := d = x ∨ Desc R d x

def descF {n : ℕ} (d x : Atom Empty n) : Fml Empty n :=
  .all (.imp ((Marked.Rank.transF Marked.Rank.last).conj
    (Marked.Rank.subF (Marked.Rank.wk x) Marked.Rank.last))
    (.mem (Marked.Rank.wk d) Marked.Rank.last))

-- The membership direction in the final atom is d ∈ the quantified t.
@[simp] theorem eval_descF {R : M → M → Prop} {n : ℕ} (d x : Atom Empty n) (v : Fin n → M) :
    (descF d x).eval R Empty.elim v ↔ Desc R (d.eval Empty.elim v) (x.eval Empty.elim v) := by
  simp only [descF,Fml.eval,Fml.eval_conj,Marked.Rank.eval_transF,Marked.Rank.eval_subF,
    Marked.Rank.wk_eval,Marked.Rank.last_eval,Marked.Rank.Trans,Marked.Rank.Sub,
    Desc,Trans,InternalReduced.Sub]
  constructor
  · intro h t ht hs; exact h t ⟨fun a ha b hb => ht a b ha hb,hs⟩
  · intro h t ⟨ht,hs⟩; exact h t (fun a b ha hb => ht a ha b hb) hs


-- The exact finite sentence in the same original signature.
def transFO {n : ℕ} (t : InternalReduced.T n) : A n :=
  .all ((mem (v (Fin.last n)) (wk t)).imp (subFO (v (Fin.last n)) (wk t)))

def descFO {n : ℕ} (d x : InternalReduced.T n) : A n :=
  .all ((transFO (v (Fin.last n)) ⊓ subFO (wk x) (v (Fin.last n))).imp
    (mem (wk d) (v (Fin.last n))))

def tcFO : A 4 :=
  (.all (.all (.all (.all
    ((mem (v 4) (v 1) ⊓ (edge (v 2) (v 4) (v 5) ⊓
      (mem (v 6) (v 5) ⊓ descFO (v 7) (v 6)))).imp
        (mem (v 7) (v 5)).not)))))

def exhaustFO : A 4 :=
  .all ((((mem (v 5) (v 4)).ex).not).imp
    (.ex ((mem (v 5) (v 1) ⊓ (eq (v 5) (v 0)).not) ⊓ edge (v 3) (v 5) (v 4))))

structure Core (R : M → M → Prop) (F : M → M) (z w gp ge : M) : Prop where
  zero : ¬ ∃ v, R v z
  omega : R z w ∧ ∀ i, R i w → ∃ j, R j w ∧ Successor R i j
  least : ∀ a, (R z a ∧ ∀ i, R i a → ∃ j, R j a ∧ Successor R i j) → InternalReduced.Sub R w a
  pDomain : ∀ t, R t gp → ∃ n p, R n w ∧ InternalReduced.Ord R t n p
  eDomain : ∀ t, R t ge → ∃ n e, (R n w ∧ n ≠ z) ∧ InternalReduced.Ord R t n e
  pTotal : ∀ n, R n w → ∃ p, Edge R gp n p ∧ ∀ u, Edge R gp n u → u = p
  eTotal : ∀ n, R n w ∧ n ≠ z → ∃ e, Edge R ge n e ∧ ∀ u, Edge R ge n u → u = e
  empty : ∀ n e, (R n w ∧ n ≠ z) ∧ Edge R ge n e → ¬ ∃ v, R v e
  distinct : ∀ n m e, (R n w ∧ n ≠ z) ∧ ((R m w ∧ m ≠ z) ∧ (Edge R ge n e ∧ Edge R ge m e)) → n = m
  exclusion : ∀ n p x y, R n w ∧ (Edge R gp n p ∧ (R x p ∧ Desc R y x)) → ¬ R y p
  exhaust : ∀ x, (¬ ∃ v, R v x) → ∃ n, (R n w ∧ n ≠ z) ∧ Edge R ge n x
  outside : ∀ x, (¬ ∃ n p, R n w ∧ Edge R gp n p ∧ R x p) → F x = x
  transition : Transition R F w gp ge

def body : A 4 :=
  InternalReduced.zeroFO ⊓ (InternalReduced.omegaFO ⊓ (InternalReduced.leastFO ⊓
  (InternalReduced.pDomainFO ⊓ (InternalReduced.eDomainFO ⊓ (InternalReduced.pTotalFO ⊓
  (InternalReduced.eTotalFO ⊓ (InternalReduced.emptyFO ⊓ (InternalReduced.distinctFO ⊓
  (tcFO ⊓ (exhaustFO ⊓ (InternalReduced.outsideFO ⊓ InternalSimple.transitionFO)))))))))))

def hierarchyAx : A 0 := body.ex.ex.ex.ex

section Syntax
variable [InternalReduced.L.Structure M]
@[simp] theorem sat_transFO {n} (t : InternalReduced.T n) (u : Fin n → M) :
    sat (transFO t) u ↔ Trans (rel (C := Empty) M) (val t u) := by
  simp [transFO,Trans,Fin.snoc]
  constructor
  · intro h a b ha hb; exact h a ha b hb
  · intro h a ha b hb; exact h a b ha hb
@[simp] theorem sat_descFO {n} (d x : InternalReduced.T n) (u : Fin n → M) :
    sat (descFO d x) u ↔ Desc (rel (C := Empty) M) (val d u) (val x u) := by
  simp [descFO,Desc,InternalReduced.Sub,Fin.snoc]
@[simp] theorem eval_tc (z w gp ge : M) :
    sat tcFO ![z,w,gp,ge] ↔
      ∀ n p x y, rel (C := Empty) M n w ∧ (Edge (rel (C := Empty) M) gp n p ∧
        (rel (C := Empty) M x p ∧ Desc (rel (C := Empty) M) y x)) → ¬ rel (C := Empty) M y p := by
  simp [tcFO,Fin.snoc] <;> rfl
@[simp] theorem eval_exhaust (z w gp ge : M) :
    sat exhaustFO ![z,w,gp,ge] ↔ ∀ x, (¬ ∃ v, rel (C := Empty) M v x) →
      ∃ n, (rel (C := Empty) M n w ∧ n ≠ z) ∧ Edge (rel (C := Empty) M) ge n x := by
  simp [exhaustFO,Fin.snoc] <;> rfl

theorem eval_body (z w gp ge : M) :
    sat body ![z,w,gp,ge] ↔ Core (rel (C := Empty) M) (shift (C := Empty) M) z w gp ge := by
  simp only [body,sat_inf,InternalReduced.eval_zero,InternalReduced.eval_omega,
    InternalReduced.eval_least,InternalReduced.eval_pDomain,InternalReduced.eval_eDomain,
    InternalReduced.eval_pTotal,InternalReduced.eval_eTotal,InternalReduced.eval_empty,
    InternalReduced.eval_distinct,eval_tc,eval_exhaust,InternalReduced.eval_outside,
    InternalSimple.eval_transition]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩
  · intro h
    exact ⟨h.zero,h.omega,h.least,h.pDomain,h.eDomain,h.pTotal,h.eTotal,h.empty,
      h.distinct,h.exclusion,h.exhaust,h.outside,h.transition⟩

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
end Syntax

section Semantics
variable {R : M → M → Prop} {F : M → M} {z w gp ge : M}

theorem desc_of_member {d x : M} (h : R d x) : Desc R d x :=
  fun _ _ hs => hs d h

theorem desc_trans_member {d x y : M} (h : Reach R d x) (hxy : R x y) : Desc R d y := by
  intro t ht hsub
  rcases h with rfl|hd
  · exact hsub _ hxy
  · exact hd t ht (fun v hv => ht x v (hsub x hxy) hv)

/-- Foundation forces an empty object in the reflexive closure. A bounding
transitive set follows already from exclusion of self-descendance, so no
extra closure axiom or full extensionality is used. -/
theorem empty_descendant (hs : PureSeparation R)
    (hf : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ v, R v y → ¬ R v a)
    (x : M) (hself : ¬ Desc R x x) :
    ∃ d, (¬ ∃ v, R v d) ∧ Reach R d x := by
  classical
  by_cases hn : ∃ y, R y x
  · have ht : ∃ t, Trans R t ∧ InternalReduced.Sub R x t := by
      by_contra h
      exact hself (fun t ht hsub => False.elim (h ⟨t,ht,hsub⟩))
    obtain ⟨t,ht,hsub⟩ := ht
    obtain ⟨a,ha⟩ := hs 1 (descF (.var 1) (.var 0)) t ![x]
    have ha' (v : M) : R v a ↔ Desc R v x := by
      have he := ha v
      rw [eval_descF] at he
      have he' : R v a ↔ R v t ∧ Desc R v x := by
        simpa [Atom.eval,Fin.snoc] using he
      exact he'.trans ⟨And.right,fun h => ⟨h t ht hsub,h⟩⟩
    obtain ⟨y,hy⟩ := hn
    obtain ⟨d,hd,hmin⟩ := hf a ⟨y,(ha' y).2 (desc_of_member hy)⟩
    refine ⟨d,?_,Or.inr ((ha' d).1 hd)⟩
    rintro ⟨v,hv⟩
    have hdesc : Desc R v x := fun u hu hs => hu d v ((ha' d).1 hd u hu hs) hv
    exact hmin v hv ((ha' v).2 hdesc)
  · exact ⟨x,hn,Or.inl rfl⟩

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
    obtain ⟨m,hm,hsucc⟩ := C.omega.2 n ((ha' n).1 hn).1
    exact ⟨m,(ha' m).2 ⟨hm,Or.inr ⟨n,((ha' n).1 hn).1,hsucc⟩⟩,hsucc⟩
  intro m hm
  exact ((ha' m).1 (C.least a hind m hm.1)).2.resolve_left hm.2

/-- The property of having a tier object above a fixed descendant is a
pure formula, so induction works on all internal indices. -/
theorem propagate (C : Core R F z w gp ge) (hp : HasPairs R) (hs : PureSeparation R)
    (d : M) (hbase : ∃ p x, Edge R gp z p ∧ R x p ∧ Reach R d x) :
    ∀ n, R n w → ∃ p x, Edge R gp n p ∧ R x p ∧ Reach R d x := by
  classical
  let ψ : Fml Empty 5 := (Marked.Rank.edgeF (.var 0) (.var 2) (.var 3)).conj
    ((Fml.mem (.var 4) (.var 3)).conj
    (Marked.Rank.disj (Fml.equal (.var 1) (.var 4)) (descF (.var 1) (.var 4))))
  let φ : Fml Empty 3 := ψ.ex.ex
  obtain ⟨a,ha⟩ := hs 2 φ w ![gp,d]
  have ha' (n : M) : R n a ↔ R n w ∧
      ∃ p x, Edge R gp n p ∧ R x p ∧ Reach R d x := by
    rw [ha n]
    simp [φ,ψ,Fml.eval_ex,Fml.eval_conj,Marked.Rank.eval_edgeF,Marked.Rank.eval_disj,
      eval_descF,Marked.Rank.Edge,Marked.Rank.IsOrdered,Marked.Rank.IsPair,
      InternalReduced.Edge,InternalReduced.Ord,InternalReduced.Pair,Reach,
      Fml.eval,Atom.eval,Fin.snoc]
  have hind : R z a ∧ ∀ n, R n a → ∃ m, R m a ∧ Successor R n m := by
    refine ⟨(ha' z).2 ⟨C.omega.1,hbase⟩,?_⟩
    intro n hn
    obtain ⟨hnw,p,x,hp',hx,hd⟩ := (ha' n).1 hn
    obtain ⟨m,hmw,hsm⟩ := C.omega.2 n hnw
    have hmz : m ≠ z := fun h => C.zero ⟨n,h ▸ (hsm n).2 (Or.inr rfl)⟩
    obtain ⟨q,hq,_⟩ := C.pTotal m hmw
    obtain ⟨e,he,_⟩ := C.eTotal m ⟨hmw,hmz⟩
    have hpow := (C.transition n m p q e ⟨hnw,hmw,hsm,hp',hq,he⟩).1
    let y := sing hp x
    have hy : R y q := (hpow y).2 (Or.inl ⟨⟨x,(sing_mem hp x x).2 rfl⟩,
      fun v hv => (sing_mem hp x v).1 hv ▸ hx⟩)
    exact ⟨m,(ha' m).2 ⟨hmw,q,y,hq,hy,Or.inr (desc_trans_member hd ((sing_mem hp x x).2 rfl))⟩,hsm⟩
  intro n hn
  exact ((ha' n).1 (C.least a hind n hn)).2

theorem inconsistent_core (C : Core R F z w gp ge)
    (hp : HasPairs R) (hs : PureSeparation R)
    (hf : ∀ a, (∃ x, R x a) → ∃ y, R y a ∧ ∀ v, R v y → ¬ R v a) : False := by
  obtain ⟨p,hp',_⟩ := C.pTotal z C.omega.1
  obtain ⟨m,hm,hsm⟩ := C.omega.2 z C.omega.1
  have hmz : m ≠ z := fun h => C.zero ⟨z,h ▸ (hsm z).2 (Or.inr rfl)⟩
  obtain ⟨q,hq,_⟩ := C.pTotal m hm
  obtain ⟨e,he,_⟩ := C.eTotal m ⟨hm,hmz⟩
  have tr := C.transition z m p q e ⟨C.omega.1,hm,hsm,hp',hq,he⟩
  obtain ⟨x,hx,_⟩ := tr.2.2.1 e ((tr.1 e).2 (Or.inr rfl))
  have hself : ¬ Desc R x x := fun h => C.exclusion z p x x ⟨C.omega.1,hp',hx,h⟩ hx
  obtain ⟨d,hd,hreach⟩ := empty_descendant hs hf x hself
  obtain ⟨i,⟨hi,hiz⟩,hed⟩ := C.exhaust d hd
  obtain ⟨j,hj,hsj⟩ := predecessor C hs i ⟨hi,hiz⟩
  -- First get the witness one tier BELOW i, then take its singleton.
  -- This guarantees STRICT descendancy even when d was the original object.
  obtain ⟨r,y,hr,hy,hdy⟩ := propagate C hp hs d ⟨p,x,hp',hx,hreach⟩ j hj
  obtain ⟨t,ht,_⟩ := C.pTotal i hi
  have hpow := (C.transition j i r t d ⟨hj,hi,hsj,hr,ht,hed⟩).1
  have hdt : R d t := (hpow d).2 (Or.inr rfl)
  let u := sing hp y
  have hu : R u t := (hpow u).2 (Or.inl ⟨⟨y,(sing_mem hp y y).2 rfl⟩,
    fun v hv => (sing_mem hp y v).1 hv ▸ hy⟩)
  have hdu : Desc R d u := desc_trans_member hdy ((sing_mem hp y y).2 rfl)
  exact C.exclusion i t u d ⟨hi,ht,hu,hdu⟩ hdt
end Semantics

inductive Axiom : A 0 → Prop where
  | ambient {φ} : Exact.Ambient φ → Axiom (ExactFO.pure φ)
  | ext : Axiom InternalReduced.extFO
  | hierarchy : Axiom hierarchyAx

def Theory : InternalReduced.L.Theory := {σ | Axiom σ}

theorem no_model [InternalReduced.L.Structure M] (hh : ∀ σ, Axiom σ → M ⊨ σ) : False := by
  obtain ⟨z,w,gp,ge,C⟩ := eval_hierarchy.1 (hh _ .hierarchy)
  have hamb (φ : Fml Empty 0) (h : Exact.Ambient φ) :
      φ.eval (rel (C := Empty) M) Empty.elim Fin.elim0 :=
    (eval_pure φ).1 (hh _ (.ambient h))
  have hp := DefinableMaps.eval_pairingSentence.1 (hamb _ .pair)
  have hf := DefinableMaps.eval_foundationSentence.1 (hamb _ .foundation)
  have hs : PureSeparation (rel (C := Empty) M) := by
    intro n φ a p
    exact (eval_separationOpen φ p a).1 ((eval_closeAll _).1 (hamb _ (.separation n φ)) (Fin.snoc p a))
  exact inconsistent_core C hp hs hf

theorem unsatisfiable : ¬ InternalTCObstruction.Theory.IsSatisfiable := by
  rintro ⟨N⟩
  exact no_model (M := N) (fun σ hσ => (inferInstance : N ⊨ Theory).realize_of_mem σ hσ)

end StrictHomogeneity.RealEmpty.InternalTCObstruction
#print axioms StrictHomogeneity.RealEmpty.InternalTCObstruction.empty_descendant
#print axioms StrictHomogeneity.RealEmpty.InternalTCObstruction.propagate
#print axioms StrictHomogeneity.RealEmpty.InternalTCObstruction.inconsistent_core
#print axioms StrictHomogeneity.RealEmpty.InternalTCObstruction.unsatisfiable
