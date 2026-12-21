import StrictHomogeneity.InternalInterpretation

namespace StrictHomogeneity.RealEmpty.InternalReduced
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open FirstOrder Language DefinableMaps
open CoherentTagged (Successor)
open ExactFO

abbrev L := lang Empty
abbrev T (n : ℕ) := Tm Empty n
abbrev A (n : ℕ) := BF Empty n

def Sub {M : Type} (R : M → M → Prop) (x y : M) := ∀ a, R a x → R a y
def Pair {M : Type} (R : M → M → Prop) (p x y : M) := ∀ a, R a p ↔ a = x ∨ a = y
def Ord {M : Type} (R : M → M → Prop) (p x y : M) :=
  ∃ a b, Pair R a x x ∧ Pair R b x y ∧ Pair R p a b
def Edge {M : Type} (R : M → M → Prop) (g x y : M) :=
  ∃ t, Ord R t x y ∧ R t g

def edge {n} (g x y : T n) : A n := .ex (orderedFO (v (Fin.last n)) (wk x) (wk y) ⊓ mem (v (Fin.last n)) (wk g))

variable {M : Type} [L.Structure M]

@[simp] theorem sat_ord {n} (t x y : T n) (w : Fin n → M) :
    sat (orderedFO t x y) w ↔ Ord (rel (C := Empty) M) (val t w) (val x w) (val y w) := by
  simp [orderedFO,Ord,Pair]

@[simp] theorem sat_edge {n} (g x y : T n) (w : Fin n → M) :
    sat (edge g x y) w ↔ Edge (rel (C := Empty) M) (val g w) (val x w) (val y w) := by
  simp [edge,Edge]

def zeroFO : A 4 := (((mem (v 4) (v 0)).ex).not)
def omegaFO : A 4 := ((mem (v 0) (v 1)) ⊓ (((mem (v 4) (v 1)).imp (((mem (v 5) (v 1)) ⊓ (successorFO (v 4) (v 5))).ex)).all))
def leastFO : A 4 := ((((mem (v 0) (v 4)) ⊓ (((mem (v 5) (v 4)).imp (((mem (v 6) (v 4)) ⊓ (successorFO (v 5) (v 6))).ex)).all)).imp (subFO (v 1) (v 4))).all)
def succFO : A 4 := (((mem (v 4) (v 1)).imp (((mem (v 5) (v 1)) ⊓ (successorFO (v 4) (v 5))).ex)).all)
def succInjFO : A 4 := ((((((mem (v 4) (v 1)) ⊓ ((mem (v 5) (v 1)) ⊓ ((mem (v 6) (v 1)) ⊓ ((successorFO (v 4) (v 6)) ⊓ (successorFO (v 5) (v 6)))))).imp (eq (v 4) (v 5))).all).all).all)
def succZeroFO : A 4 := (((mem (v 4) (v 1)).imp ((successorFO (v 4) (v 0)).not)).all)
def predFO : A 4 := ((((mem (v 4) (v 1)) ⊓ ((eq (v 4) (v 0)).not)).imp (((mem (v 5) (v 1)) ⊓ (successorFO (v 5) (v 4))).ex)).all)
def pDomainFO : A 4 := (((mem (v 4) (v 2)).imp ((((mem (v 5) (v 1)) ⊓ (orderedFO (v 4) (v 5) (v 6))).ex).ex)).all)
def eDomainFO : A 4 := (((mem (v 4) (v 3)).imp (((((mem (v 5) (v 1)) ⊓ ((eq (v 5) (v 0)).not)) ⊓ (orderedFO (v 4) (v 5) (v 6))).ex).ex)).all)
def pTotalFO : A 4 := (((mem (v 4) (v 1)).imp (((edge (v 2) (v 4) (v 5)) ⊓ (((edge (v 2) (v 4) (v 6)).imp (eq (v 6) (v 5))).all)).ex)).all)
def eTotalFO : A 4 := ((((mem (v 4) (v 1)) ⊓ ((eq (v 4) (v 0)).not)).imp (((edge (v 3) (v 4) (v 5)) ⊓ (((edge (v 3) (v 4) (v 6)).imp (eq (v 6) (v 5))).all)).ex)).all)
def emptyFO : A 4 := ((((((mem (v 4) (v 1)) ⊓ ((eq (v 4) (v 0)).not)) ⊓ (edge (v 3) (v 4) (v 5))).imp (((mem (v 6) (v 5)).ex).not)).all).all)
def distinctFO : A 4 := (((((((mem (v 4) (v 1)) ⊓ ((eq (v 4) (v 0)).not)) ⊓ (((mem (v 5) (v 1)) ⊓ ((eq (v 5) (v 0)).not)) ⊓ ((edge (v 3) (v 4) (v 6)) ⊓ (edge (v 3) (v 5) (v 6))))).imp (eq (v 4) (v 5))).all).all).all)
def disjointFO : A 4 := ((((((((mem (v 4) (v 1)) ⊓ ((mem (v 5) (v 1)) ⊓ ((edge (v 2) (v 4) (v 6)) ⊓ ((edge (v 2) (v 5) (v 7)) ⊓ ((mem (v 8) (v 6)) ⊓ (mem (v 8) (v 7))))))).imp (eq (v 4) (v 5))).all).all).all).all).all)
def transitionFO : A 4 := ((((((((mem (v 4) (v 1)) ⊓ ((mem (v 5) (v 1)) ⊓ ((successorFO (v 4) (v 5)) ⊓ ((edge (v 2) (v 4) (v 6)) ⊓ ((edge (v 2) (v 5) (v 7)) ⊓ (edge (v 3) (v 5) (v 8))))))).imp ((((mem (v 9) (v 7)).iff ((((mem (v 10) (v 9)).ex) ⊓ (subFO (v 9) (v 6))) ⊔ (eq (v 9) (v 8)))).all) ⊓ ((((mem (v 9) (v 6)).imp (mem (f (v 9)) (v 7))).all) ⊓ ((((((mem (v 9) (v 6)) ⊓ ((mem (v 10) (v 6)) ⊓ (eq (f (v 9)) (f (v 10))))).imp (eq (v 9) (v 10))).all).all) ⊓ ((((mem (v 9) (v 7)).imp (((mem (v 10) (v 6)) ⊓ (eq (f (v 10)) (v 9))).ex)).all) ⊓ ((((mem (v 9) (v 7)).imp (((mem (v 10) (f (v 9))).iff (((mem (v 11) (v 9)) ⊓ (eq (f (v 11)) (v 10))).ex)).all)).all) ⊓ (eq (f (v 6)) (v 7)))))))).all).all).all).all).all)
def outsideFO : A 4 := (((((((mem (v 5) (v 1)) ⊓ ((edge (v 2) (v 5) (v 6)) ⊓ (mem (v 4) (v 6)))).ex).ex).not).imp (eq (f (v 4)) (v 4))).all)
def emptyShiftFO : A 4 := ((((((((mem (v 4) (v 1)) ⊓ ((eq (v 4) (v 0)).not)) ⊓ (((mem (v 5) (v 1)) ⊓ ((eq (v 5) (v 0)).not)) ⊓ ((successorFO (v 4) (v 5)) ⊓ ((edge (v 3) (v 4) (v 6)) ⊓ (edge (v 3) (v 5) (v 7)))))).imp (eq (f (v 6)) (v 7))).all).all).all).all)

structure Core {M : Type} (R : M → M → Prop) (F : M → M) (z w gp ge : M) : Prop where
  zero : (¬ (∃ v, (R v z)))
  omega : ((R z w) ∧ (∀ i, ((R i w) → (∃ j, ((R j w) ∧ (Successor R i j))))))
  least : (∀ a, (((R z a) ∧ (∀ i, ((R i a) → (∃ j, ((R j a) ∧ (Successor R i j)))))) → (Sub R w a)))
  succ : (∀ n, ((R n w) → (∃ m, ((R m w) ∧ (Successor R n m)))))
  succInj : (∀ n, (∀ m, (∀ k, (((R n w) ∧ ((R m w) ∧ ((R k w) ∧ ((Successor R n k) ∧ (Successor R m k))))) → (n = m)))))
  succZero : (∀ n, ((R n w) → (¬ (Successor R n z))))
  pred : (∀ m, (((R m w) ∧ (¬ (m = z))) → (∃ n, ((R n w) ∧ (Successor R n m)))))
  pDomain : (∀ t, ((R t gp) → (∃ n, (∃ p, ((R n w) ∧ (Ord R t n p))))))
  eDomain : (∀ t, ((R t ge) → (∃ n, (∃ e, (((R n w) ∧ (¬ (n = z))) ∧ (Ord R t n e))))))
  pTotal : (∀ n, ((R n w) → (∃ v, ((Edge R gp n v) ∧ (∀ u, ((Edge R gp n u) → (u = v)))))))
  eTotal : (∀ n, (((R n w) ∧ (¬ (n = z))) → (∃ v, ((Edge R ge n v) ∧ (∀ u, ((Edge R ge n u) → (u = v)))))))
  empty : (∀ n, (∀ e, ((((R n w) ∧ (¬ (n = z))) ∧ (Edge R ge n e)) → (¬ (∃ v, (R v e))))))
  distinct : (∀ n, (∀ m, (∀ e, ((((R n w) ∧ (¬ (n = z))) ∧ (((R m w) ∧ (¬ (m = z))) ∧ ((Edge R ge n e) ∧ (Edge R ge m e)))) → (n = m)))))
  disjoint : (∀ n, (∀ m, (∀ p, (∀ q, (∀ x, (((R n w) ∧ ((R m w) ∧ ((Edge R gp n p) ∧ ((Edge R gp m q) ∧ ((R x p) ∧ (R x q)))))) → (n = m)))))))
  transition : (∀ n, (∀ m, (∀ p, (∀ q, (∀ e, (((R n w) ∧ ((R m w) ∧ ((Successor R n m) ∧ ((Edge R gp n p) ∧ ((Edge R gp m q) ∧ (Edge R ge m e)))))) → ((∀ y, ((R y q) ↔ (((∃ v, (R v y)) ∧ (Sub R y p)) ∨ (y = e)))) ∧ ((∀ x, ((R x p) → (R (F x) q))) ∧ ((∀ x, (∀ y, (((R x p) ∧ ((R y p) ∧ ((F x) = (F y)))) → (x = y)))) ∧ ((∀ y, ((R y q) → (∃ x, ((R x p) ∧ ((F x) = y))))) ∧ ((∀ y, ((R y q) → (∀ u, ((R u (F y)) ↔ (∃ x, ((R x y) ∧ ((F x) = u))))))) ∧ ((F p) = q))))))))))))
  outside : (∀ x, ((¬ (∃ n, (∃ p, ((R n w) ∧ ((Edge R gp n p) ∧ (R x p)))))) → ((F x) = x)))
  emptyShift : (∀ n, (∀ m, (∀ e, (∀ d, ((((R n w) ∧ (¬ (n = z))) ∧ (((R m w) ∧ (¬ (m = z))) ∧ ((Successor R n m) ∧ ((Edge R ge n e) ∧ (Edge R ge m d))))) → ((F e) = d))))))

@[simp] theorem eval_zero (z w gp ge : M) :
    sat zeroFO ![z,w,gp,ge] ↔ (¬ (∃ v, ((rel (C := Empty) M) v z))) := by
  simp [zeroFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_omega (z w gp ge : M) :
    sat omegaFO ![z,w,gp,ge] ↔ (((rel (C := Empty) M) z w) ∧ (∀ i, (((rel (C := Empty) M) i w) → (∃ j, (((rel (C := Empty) M) j w) ∧ (Successor (rel (C := Empty) M) i j)))))) := by
  simp [omegaFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_least (z w gp ge : M) :
    sat leastFO ![z,w,gp,ge] ↔ (∀ a, ((((rel (C := Empty) M) z a) ∧ (∀ i, (((rel (C := Empty) M) i a) → (∃ j, (((rel (C := Empty) M) j a) ∧ (Successor (rel (C := Empty) M) i j)))))) → (Sub (rel (C := Empty) M) w a))) := by
  simp [leastFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_succ (z w gp ge : M) :
    sat succFO ![z,w,gp,ge] ↔ (∀ n, (((rel (C := Empty) M) n w) → (∃ m, (((rel (C := Empty) M) m w) ∧ (Successor (rel (C := Empty) M) n m))))) := by
  simp [succFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_succInj (z w gp ge : M) :
    sat succInjFO ![z,w,gp,ge] ↔ (∀ n, (∀ m, (∀ k, ((((rel (C := Empty) M) n w) ∧ (((rel (C := Empty) M) m w) ∧ (((rel (C := Empty) M) k w) ∧ ((Successor (rel (C := Empty) M) n k) ∧ (Successor (rel (C := Empty) M) m k))))) → (n = m))))) := by
  simp [succInjFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_succZero (z w gp ge : M) :
    sat succZeroFO ![z,w,gp,ge] ↔ (∀ n, (((rel (C := Empty) M) n w) → (¬ (Successor (rel (C := Empty) M) n z)))) := by
  simp [succZeroFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_pred (z w gp ge : M) :
    sat predFO ![z,w,gp,ge] ↔ (∀ m, ((((rel (C := Empty) M) m w) ∧ (¬ (m = z))) → (∃ n, (((rel (C := Empty) M) n w) ∧ (Successor (rel (C := Empty) M) n m))))) := by
  simp [predFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_pDomain (z w gp ge : M) :
    sat pDomainFO ![z,w,gp,ge] ↔ (∀ t, (((rel (C := Empty) M) t gp) → (∃ n, (∃ p, (((rel (C := Empty) M) n w) ∧ (Ord (rel (C := Empty) M) t n p)))))) := by
  simp [pDomainFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_eDomain (z w gp ge : M) :
    sat eDomainFO ![z,w,gp,ge] ↔ (∀ t, (((rel (C := Empty) M) t ge) → (∃ n, (∃ e, ((((rel (C := Empty) M) n w) ∧ (¬ (n = z))) ∧ (Ord (rel (C := Empty) M) t n e)))))) := by
  simp [eDomainFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_pTotal (z w gp ge : M) :
    sat pTotalFO ![z,w,gp,ge] ↔ (∀ n, (((rel (C := Empty) M) n w) → (∃ v, ((Edge (rel (C := Empty) M) gp n v) ∧ (∀ u, ((Edge (rel (C := Empty) M) gp n u) → (u = v))))))) := by
  simp [pTotalFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_eTotal (z w gp ge : M) :
    sat eTotalFO ![z,w,gp,ge] ↔ (∀ n, ((((rel (C := Empty) M) n w) ∧ (¬ (n = z))) → (∃ v, ((Edge (rel (C := Empty) M) ge n v) ∧ (∀ u, ((Edge (rel (C := Empty) M) ge n u) → (u = v))))))) := by
  simp [eTotalFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_empty (z w gp ge : M) :
    sat emptyFO ![z,w,gp,ge] ↔ (∀ n, (∀ e, (((((rel (C := Empty) M) n w) ∧ (¬ (n = z))) ∧ (Edge (rel (C := Empty) M) ge n e)) → (¬ (∃ v, ((rel (C := Empty) M) v e)))))) := by
  simp [emptyFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_distinct (z w gp ge : M) :
    sat distinctFO ![z,w,gp,ge] ↔ (∀ n, (∀ m, (∀ e, (((((rel (C := Empty) M) n w) ∧ (¬ (n = z))) ∧ ((((rel (C := Empty) M) m w) ∧ (¬ (m = z))) ∧ ((Edge (rel (C := Empty) M) ge n e) ∧ (Edge (rel (C := Empty) M) ge m e)))) → (n = m))))) := by
  simp [distinctFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_disjoint (z w gp ge : M) :
    sat disjointFO ![z,w,gp,ge] ↔ (∀ n, (∀ m, (∀ p, (∀ q, (∀ x, ((((rel (C := Empty) M) n w) ∧ (((rel (C := Empty) M) m w) ∧ ((Edge (rel (C := Empty) M) gp n p) ∧ ((Edge (rel (C := Empty) M) gp m q) ∧ (((rel (C := Empty) M) x p) ∧ ((rel (C := Empty) M) x q)))))) → (n = m))))))) := by
  simp [disjointFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_transition (z w gp ge : M) :
    sat transitionFO ![z,w,gp,ge] ↔ (∀ n, (∀ m, (∀ p, (∀ q, (∀ e, ((((rel (C := Empty) M) n w) ∧ (((rel (C := Empty) M) m w) ∧ ((Successor (rel (C := Empty) M) n m) ∧ ((Edge (rel (C := Empty) M) gp n p) ∧ ((Edge (rel (C := Empty) M) gp m q) ∧ (Edge (rel (C := Empty) M) ge m e)))))) → ((∀ y, (((rel (C := Empty) M) y q) ↔ (((∃ v, ((rel (C := Empty) M) v y)) ∧ (Sub (rel (C := Empty) M) y p)) ∨ (y = e)))) ∧ ((∀ x, (((rel (C := Empty) M) x p) → ((rel (C := Empty) M) ((shift (C := Empty) M) x) q))) ∧ ((∀ x, (∀ y, ((((rel (C := Empty) M) x p) ∧ (((rel (C := Empty) M) y p) ∧ (((shift (C := Empty) M) x) = ((shift (C := Empty) M) y)))) → (x = y)))) ∧ ((∀ y, (((rel (C := Empty) M) y q) → (∃ x, (((rel (C := Empty) M) x p) ∧ (((shift (C := Empty) M) x) = y))))) ∧ ((∀ y, (((rel (C := Empty) M) y q) → (∀ u, (((rel (C := Empty) M) u ((shift (C := Empty) M) y)) ↔ (∃ x, (((rel (C := Empty) M) x y) ∧ (((shift (C := Empty) M) x) = u))))))) ∧ (((shift (C := Empty) M) p) = q)))))))))))) := by
  simp [transitionFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_outside (z w gp ge : M) :
    sat outsideFO ![z,w,gp,ge] ↔ (∀ x, ((¬ (∃ n, (∃ p, (((rel (C := Empty) M) n w) ∧ ((Edge (rel (C := Empty) M) gp n p) ∧ ((rel (C := Empty) M) x p)))))) → (((shift (C := Empty) M) x) = x))) := by
  simp [outsideFO,Sub,Fin.snoc] <;> rfl

@[simp] theorem eval_emptyShift (z w gp ge : M) :
    sat emptyShiftFO ![z,w,gp,ge] ↔ (∀ n, (∀ m, (∀ e, (∀ d, (((((rel (C := Empty) M) n w) ∧ (¬ (n = z))) ∧ ((((rel (C := Empty) M) m w) ∧ (¬ (m = z))) ∧ ((Successor (rel (C := Empty) M) n m) ∧ ((Edge (rel (C := Empty) M) ge n e) ∧ (Edge (rel (C := Empty) M) ge m d))))) → (((shift (C := Empty) M) e) = d)))))) := by
  simp [emptyShiftFO,Sub,Fin.snoc] <;> rfl

def body : A 4 := zeroFO ⊓ (omegaFO ⊓ (leastFO ⊓ (succFO ⊓ (succInjFO ⊓ (succZeroFO ⊓ (predFO ⊓ (pDomainFO ⊓ (eDomainFO ⊓ (pTotalFO ⊓ (eTotalFO ⊓ (emptyFO ⊓ (distinctFO ⊓ (disjointFO ⊓ (transitionFO ⊓ (outsideFO ⊓ (emptyShiftFO))))))))))))))))
def hierarchyAx : A 0 := body.ex.ex.ex.ex

theorem eval_body (z w gp ge : M) :
    sat body ![z,w,gp,ge] ↔ Core (rel (C := Empty) M) (shift (C := Empty) M) z w gp ge := by
  simp only [body,sat_inf,eval_zero,eval_omega,eval_least,eval_succ,eval_succInj,eval_succZero,eval_pred,eval_pDomain,eval_eDomain,eval_pTotal,eval_eTotal,eval_empty,eval_distinct,eval_disjoint,eval_transition,eval_outside,eval_emptyShift]
  constructor
  · rintro ⟨zero,omega,least,succ,succInj,succZero,pred,pDomain,eDomain,pTotal,eTotal,empty,distinct,disjoint,transition,outside,emptyShift⟩
    exact ⟨zero,omega,least,succ,succInj,succZero,pred,pDomain,eDomain,pTotal,eTotal,empty,distinct,disjoint,transition,outside,emptyShift⟩
  · intro h
    exact ⟨h.zero,h.omega,h.least,h.succ,h.succInj,h.succZero,h.pred,h.pDomain,h.eDomain,h.pTotal,h.eTotal,h.empty,h.distinct,h.disjoint,h.transition,h.outside,h.emptyShift⟩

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

end StrictHomogeneity.RealEmpty.InternalReduced

namespace StrictHomogeneity.RealEmpty.InternalReduced
open FirstOrder Language DefinableMaps
open CoherentTagged (Successor)
open ExactFO
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- Unique nonempty extensions suffice for the usual relational pair formula. -/
theorem pair_iff {M : Type} {R : M → M → Prop}
    (he : ∀ a b, (∃ x, R x a) → (∀ x, R x a ↔ R x b) → a = b)
    {b : M → M → M} (hb : ∀ x y, Pair R (b x y) x y) (t x y : M) :
    Pair R t x y ↔ b x y = t := by
  constructor
  · intro ht
    exact he _ _ ⟨x,(hb x y x).2 (Or.inl rfl)⟩ (fun a => (hb x y a).trans (ht a).symm)
  · rintro rfl
    exact hb x y

theorem ord_iff {M : Type} {R : M → M → Prop}
    (he : ∀ a b, (∃ x, R x a) → (∀ x, R x a ↔ R x b) → a = b)
    {b : M → M → M} (hb : ∀ x y, Pair R (b x y) x y) (t x y : M) :
    Ord R t x y ↔ b (b x x) (b x y) = t := by
  simp only [Ord,pair_iff he hb]
  constructor
  · rintro ⟨a,c,ha,hc,ht⟩
    subst a c
    exact ht
  · intro ht
    exact ⟨_,_,rfl,rfl,ht⟩

theorem ord_inj {M : Type} {R : M → M → Prop}
    (he : ∀ a b, (∃ x, R x a) → (∀ x, R x a ↔ R x b) → a = b)
    {b : M → M → M} (hb : ∀ x y, Pair R (b x y) x y) :
    Function.Injective (fun p : M × M => b (b p.1 p.1) (b p.1 p.2)) := by
  let hp : HasPairs R := fun x y => ⟨b x y,hb x y⟩
  have hpair (x y : M) : pair hp x y = b x y :=
    (pair_iff he hb _ _ _).1 (pair_mem hp x y) |>.symm
  have ho (x y : M) : ordered hp x y = b (b x x) (b x y) := by simp [ordered,sing,hpair]
  intro x y h
  apply ordered_injective hp
  simp only [ho]
  exact h

theorem succ_unique {M : Type} {R : M → M → Prop}
    (he : ∀ a b, (∃ x, R x a) → (∀ x, R x a ↔ R x b) → a = b)
    {i a b : M} (ha : Successor R i a) (hb : Successor R i b) : a = b :=
  he _ _ ⟨i,(ha i).2 (Or.inr rfl)⟩ (fun x => (ha x).trans (hb x).symm)

section Forward
variable {M : Type} (H : InternalHierarchy M)

theorem pEdge (n p : M) :
    Edge H.mem H.pGraph n p ↔ ∃ i, i.val = n ∧ H.P i = p := by
  simp only [Edge,ord_iff H.ext H.pair_spec,H.pGraph_spec]
  constructor
  · rintro ⟨t,ht,i,hi⟩
    have hh := ord_inj H.ext H.pair_spec (a₁ := (i.val,H.P i)) (a₂ := (n,p)) (hi.trans ht.symm)
    exact ⟨i,congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨_,rfl,i,rfl⟩

theorem eEdge (n e : M) :
    Edge H.mem H.eGraph n e ↔ ∃ i, (H.succ i).val = n ∧ H.e i = e := by
  simp only [Edge,ord_iff H.ext H.pair_spec,H.eGraph_spec]
  constructor
  · rintro ⟨t,ht,i,hi⟩
    have hh := ord_inj H.ext H.pair_spec (a₁ := ((H.succ i).val,H.e i)) (a₂ := (n,e)) (hi.trans ht.symm)
    exact ⟨i,congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨_,rfl,i,rfl⟩

theorem pEval (i : {x // H.mem x H.omega}) (p : M) :
    Edge H.mem H.pGraph i.val p ↔ p = H.P i := by
  rw [pEdge]
  constructor
  · rintro ⟨j,hj,hp⟩
    have he : j = i := Subtype.ext hj
    subst j
    exact hp.symm
  · rintro rfl
    exact ⟨i,rfl,rfl⟩

theorem eEval (i : {x // H.mem x H.omega}) (e : M) :
    Edge H.mem H.eGraph (H.succ i).val e ↔ e = H.e i := by
  rw [eEdge]
  constructor
  · rintro ⟨j,hj,he⟩
    have hj' : j = i := H.succ_inj (Subtype.ext hj)
    subst j
    exact he.symm
  · rintro rfl
    exact ⟨i,rfl,rfl⟩

theorem succEval (i : {x // H.mem x H.omega}) (m : M)
    (hm : Successor H.mem i.val m) : (H.succ i).val = m :=
  succ_unique H.ext (H.succ_spec i) hm

theorem core_of_hierarchy : Core H.mem H.F H.zero H.omega H.pGraph H.eGraph := by
  refine {
    zero := fun ⟨x,hx⟩ => H.zero_empty x hx
    omega := H.omega_inductive
    least := H.omega_least
    succ := fun n hn => ⟨(H.succ ⟨n,hn⟩).val,(H.succ ⟨n,hn⟩).property,H.succ_spec ⟨n,hn⟩⟩
    succInj := ?_
    succZero := ?_
    pred := ?_
    pDomain := ?_
    eDomain := ?_
    pTotal := ?_
    eTotal := ?_
    empty := ?_
    distinct := ?_
    disjoint := ?_
    transition := ?_
    outside := ?_
    emptyShift := ?_ }
  · rintro n m k ⟨hn,hm,_,h₁,h₂⟩
    exact congrArg Subtype.val (H.succ_inj (Subtype.ext ((succEval H ⟨n,hn⟩ k h₁).trans (succEval H ⟨m,hm⟩ k h₂).symm)))
  · intro n hn hh
    exact H.succ_nonzero ⟨n,hn⟩ (succEval H ⟨n,hn⟩ _ hh)
  · rintro m ⟨hm,hne⟩
    obtain ⟨i,hi⟩ := H.pred ⟨m,hm⟩ hne
    exact ⟨i.val,i.property, (by rw [← show (H.succ i).val = m from congrArg Subtype.val hi]; exact H.succ_spec i)⟩
  · intro t ht
    obtain ⟨i,hi⟩ := (H.pGraph_spec t).1 ht
    exact ⟨i.val,H.P i,i.property,(ord_iff H.ext H.pair_spec _ _ _).2 hi⟩
  · intro t ht
    obtain ⟨i,hi⟩ := (H.eGraph_spec t).1 ht
    exact ⟨(H.succ i).val,H.e i,⟨(H.succ i).property,H.succ_nonzero i⟩,(ord_iff H.ext H.pair_spec _ _ _).2 hi⟩
  · intro n hn
    exact ⟨H.P ⟨n,hn⟩,(pEval H ⟨n,hn⟩ _).2 rfl,fun u hu => (pEval H ⟨n,hn⟩ _).1 hu⟩
  · rintro n ⟨hn,hne⟩
    obtain ⟨i,hi⟩ := H.pred ⟨n,hn⟩ hne
    have hv : (H.succ i).val = n := congrArg Subtype.val hi
    rw [← hv]
    exact ⟨H.e i,(eEval H i _).2 rfl,fun u hu => (eEval H i _).1 hu⟩
  · rintro n e ⟨_,he⟩ ⟨x,hx⟩
    obtain ⟨i,_,hi⟩ := (eEdge H n e).1 he
    exact H.empty i x (hi ▸ hx)
  · rintro n m e ⟨_,_,he,hf⟩
    obtain ⟨i,hi,hie⟩ := (eEdge H n e).1 he
    obtain ⟨j,hj,hje⟩ := (eEdge H m e).1 hf
    have h : i = j := H.empty_distinct (hie.trans hje.symm)
    subst j
    exact hi.symm.trans hj
  · rintro n m p q x ⟨hn,hm,hp,hq,hxp,hxq⟩
    have hp' := (pEval H ⟨n,hn⟩ p).1 hp
    have hq' := (pEval H ⟨m,hm⟩ q).1 hq
    exact congrArg Subtype.val (H.disjoint ⟨n,hn⟩ ⟨m,hm⟩ x (hp' ▸ hxp) (hq' ▸ hxq))
  · rintro n m p q e ⟨hn,hm,hs,hp,hq,he⟩
    let i : {x // H.mem x H.omega} := ⟨n,hn⟩
    have hs' : H.succ i = ⟨m,hm⟩ := Subtype.ext (succEval H i m hs)
    have hp' := (pEval H i p).1 hp
    have hq' : q = H.P (H.succ i) := (pEval H ⟨m,hm⟩ q).1 hq |>.trans (congrArg H.P hs'.symm)
    have he' : e = H.e i := (eEval H i e).1 (by rw [hs']; exact he)
    subst p q e
    exact ⟨H.power i,H.range i,fun x y ⟨hx,hy,hxy⟩ => H.injective i x y hx hy hxy,H.surjective i,H.coherence i,H.shift_tier i⟩
  · intro x hx
    apply H.outside x
    rintro ⟨i,hi⟩
    exact hx ⟨i.val,H.P i,i.property,(pEval H i _).2 rfl,hi⟩
  · rintro n m e d ⟨⟨hn,hne⟩,⟨hm,_⟩,hs,he,hd⟩
    obtain ⟨i,hi⟩ := H.pred ⟨n,hn⟩ hne
    have hs' : (H.succ (H.succ i)).val = m := by
      apply succEval H (H.succ i)
      rw [hi]
      exact hs
    have he' : e = H.e i := (eEval H i e).1 (by rw [hi]; exact he)
    have hd' : d = H.e (H.succ i) := (eEval H (H.succ i) d).1  (by rw [hs']; exact hd)
    rw [he',hd']; exact H.shift_empty i
end Forward


def extFO : A 0 :=
  .all (.all (.imp ((.ex (mem (v 2) (v 0))) ⊓ .all ((mem (v 2) (v 0)).iff (mem (v 2) (v 1)))) (eq (v 0) (v 1))))

inductive Axiom : A 0 → Prop where
  | ambient {φ} : Exact.Ambient φ → Axiom (ExactFO.pure φ)
  | ext : Axiom extFO
  | hierarchy : Axiom hierarchyAx

def Theory : L.Theory := {σ | Axiom σ}

theorem ext_eval {M : Type} [L.Structure M] :
    M ⊨ extFO ↔ ∀ a b : M, (∃ x, rel (C := Empty) M x a) →
      (∀ x, rel (C := Empty) M x a ↔ rel (C := Empty) M x b) → a = b := by
  simp [ExactFO.sentence_eval,extFO,Fin.snoc]

theorem reduced_model {M : Type} (H : InternalHierarchy M) :
    letI := ExactFO.structureOn H.mem (Empty.elim : Empty → M) H.F
    ∀ σ, Axiom σ → M ⊨ σ := by
  letI := ExactFO.structureOn H.mem (Empty.elim : Empty → M) H.F
  have hr : rel (C := Empty) M = H.mem := rfl
  have hf : shift (C := Empty) M = H.F := rfl
  intro σ hσ
  cases hσ with
  | ambient h => exact (eval_pure _).2 (by rw [hr]; exact H.ambient _ h)
  | ext => exact ext_eval.2 (by rw [hr]; exact H.ext)
  | hierarchy => exact eval_hierarchy.2 (by rw [hr,hf]; exact ⟨_,_,_,_,core_of_hierarchy H⟩)

theorem boffa_to_reduced (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    InternalReduced.Theory.IsSatisfiable := by
  obtain ⟨M,⟨H⟩⟩ := boffa_to_internal_hierarchy hb
  letI : Nonempty M := ⟨H.zero⟩
  letI := ExactFO.structureOn H.mem (Empty.elim : Empty → M) H.F
  letI : M ⊨ InternalReduced.Theory := ⟨fun σ h => reduced_model H σ h⟩
  exact FirstOrder.Language.Theory.Model.isSatisfiable M

section Reverse
variable {M : Type} [L.Structure M]
variable (hh : ∀ σ, Axiom σ → M ⊨ σ)

include hh in
theorem reduced_ambient (φ : Fml Empty 0) (h : Exact.Ambient φ) :
    φ.eval (rel (C := Empty) M) Empty.elim Fin.elim0 :=
  (eval_pure φ).1 (hh _ (.ambient h))

/-- Recover the auxiliary evaluations from set-coded graph witnesses. -/
noncomputable def expand_core {z w gp ge : M}
    (C : Core (rel (C := Empty) M) (shift (C := Empty) M) z w gp ge) :
    InternalHierarchy M := by
  classical
  let R := rel (C := Empty) M
  let F := shift (C := Empty) M
  have hext : ∀ a b, (∃ x, R x a) → (∀ x, R x a ↔ R x b) → a = b := ext_eval.1 (hh _ .ext)
  have hpairs : HasPairs R := DefinableMaps.eval_pairingSentence.1 (reduced_ambient hh _ .pair)
  let b := pair hpairs
  let I := {x // R x w}
  let s (i : I) : I := ⟨Classical.choose (C.succ i.val i.property),(Classical.choose_spec (C.succ i.val i.property)).1⟩
  have hs (i : I) : Successor R i.val (s i).val := (Classical.choose_spec (C.succ i.val i.property)).2
  have hsz (i : I) : (s i).val ≠ z := fun h => C.succZero i.val i.property (h ▸ hs i)
  have hsi : Function.Injective s := by
    intro i j h
    apply Subtype.ext
    exact C.succInj i.val j.val (s i).val ⟨i.property,j.property,(s i).property,hs i,h.symm ▸ hs j⟩
  have hpred (i : I) (hi : i.val ≠ z) : ∃ j, s j = i := by
    obtain ⟨j,hj,hji⟩ := C.pred i.val ⟨i.property,hi⟩
    exact ⟨⟨j,hj⟩,Subtype.ext (succ_unique hext (hs ⟨j,hj⟩) hji)⟩
  let P (i : I) := Classical.choose (C.pTotal i.val i.property)
  have hP (i : I) : Edge R gp i.val (P i) := (Classical.choose_spec (C.pTotal i.val i.property)).1
  have hPu (i : I) (v : M) (hv : Edge R gp i.val v) : v = P i :=
    (Classical.choose_spec (C.pTotal i.val i.property)).2 v hv
  let e (i : I) := Classical.choose (C.eTotal (s i).val ⟨(s i).property,hsz i⟩)
  have hE (i : I) : Edge R ge (s i).val (e i) :=
    (Classical.choose_spec (C.eTotal (s i).val ⟨(s i).property,hsz i⟩)).1
  have hEu (i : I) (v : M) (hv : Edge R ge (s i).val v) : v = e i :=
    (Classical.choose_spec (C.eTotal (s i).val ⟨(s i).property,hsz i⟩)).2 v hv
  have tr (i : I) := C.transition i.val (s i).val (P i) (P (s i)) (e i)
    ⟨i.property,(s i).property,hs i,hP i,hP (s i),hE i⟩
  have hempty (i : I) (x : M) : ¬ R x (e i) := fun hx =>
    C.empty (s i).val (e i) ⟨⟨(s i).property,hsz i⟩,hE i⟩ ⟨x,hx⟩
  let idx : ℕ → I := Nat.rec ⟨z,C.omega.1⟩ (fun _ i => s i)
  have hnf : CoherentTagged.NFModel (fun x y : {x // R x (P ⟨z,C.omega.1⟩)} => R x.val (F y.val)) := by
    apply InternalExact.interpret_semantic R (fun n => P (idx n)) (fun n => e (idx n)) F
    · intro i; exact hempty (idx i)
    · intro i; exact (tr (idx i)).1
    · intro a b h; exact hext a b h.1 h.2
    · intro i; exact (tr (idx i)).2.1
    · intro i x y h; exact (tr (idx i)).2.2.1 x y ⟨h.1.1,h.1.2,h.2⟩
    · intro i; exact (tr (idx i)).2.2.2.1
    · intro i; exact (tr (idx i)).2.2.2.2.1
    · intro n φ a p
      exact (eval_separationOpen φ p a).1 ((eval_closeAll _).1 (reduced_ambient hh _ (.separation n φ)) (Fin.snoc p a))
  refine {
    mem := R, zero := z, omega := w, succ := s, P := P, e := e,
    pGraph := gp, eGraph := ge, pair := b, F := F
    ambient := reduced_ambient hh
    ext := hext
    zero_empty := fun x hx => C.zero ⟨x,hx⟩
    omega_inductive := C.omega
    omega_least := C.least
    succ_spec := hs, succ_inj := hsi, succ_nonzero := hsz, pred := hpred
    pair_spec := pair_mem hpairs
    pGraph_spec := ?_
    eGraph_spec := ?_
    empty := hempty
    empty_distinct := ?_
    disjoint := ?_
    power := fun i => (tr i).1
    range := fun i => (tr i).2.1
    injective := fun i x y hx hy hxy => (tr i).2.2.1 x y ⟨hx,hy,hxy⟩
    surjective := fun i => (tr i).2.2.2.1
    coherence := fun i => (tr i).2.2.2.2.1
    outside := ?_
    shift_tier := fun i => (tr i).2.2.2.2.2
    shift_empty := ?_
    nf := hnf }
  · intro t
    constructor
    · intro ht
      obtain ⟨n,p,hn,ho⟩ := C.pDomain t ht
      have hp := hPu ⟨n,hn⟩ p ⟨t,ho,ht⟩
      exact ⟨⟨n,hn⟩,hp ▸ (ord_iff hext (pair_mem hpairs) t n p).1 ho⟩
    · rintro ⟨i,hi⟩
      obtain ⟨v,hv,hvg⟩ := hP i
      have he := (ord_iff hext (pair_mem hpairs) v i.val (P i)).1 hv
      exact (he.symm.trans hi) ▸ hvg
  · intro t
    constructor
    · intro ht
      obtain ⟨n,v,⟨hn,hne⟩,ho⟩ := C.eDomain t ht
      obtain ⟨i,hi⟩ := hpred ⟨n,hn⟩ hne
      have hv : (s i).val = n := congrArg Subtype.val hi
      have hu := hEu i v (hv.symm ▸ (show Edge R ge n v from ⟨t,ho,ht⟩))
      exact ⟨i,by rw [hv,← hu]; exact (ord_iff hext (pair_mem hpairs) t n v).1 ho⟩
    · rintro ⟨i,hi⟩
      obtain ⟨v,hv,hvg⟩ := hE i
      have he := (ord_iff hext (pair_mem hpairs) v (s i).val (e i)).1 hv
      exact (he.symm.trans hi) ▸ hvg
  · intro i j hij
    apply hsi
    apply Subtype.ext
    exact C.distinct (s i).val (s j).val (e i)
      ⟨⟨(s i).property,hsz i⟩,⟨(s j).property,hsz j⟩,hE i,hij.symm ▸ hE j⟩
  · intro i j x hx hy
    exact Subtype.ext (C.disjoint i.val j.val (P i) (P j) x
      ⟨i.property,j.property,hP i,hP j,hx,hy⟩)
  · intro x hx
    apply C.outside x
    rintro ⟨n,p,hn,hp,hxp⟩
    exact hx ⟨⟨n,hn⟩,hPu ⟨n,hn⟩ p hp ▸ hxp⟩
  · intro i
    exact C.emptyShift (s i).val (s (s i)).val (e i) (e (s i))
      ⟨⟨(s i).property,hsz i⟩,⟨(s (s i)).property,hsz (s i)⟩,hs (s i),hE i,hE (s i)⟩

include hh in
theorem reduced_expands : Nonempty (InternalHierarchy M) := by
  obtain ⟨z,w,gp,ge,C⟩ := eval_hierarchy.1 (hh _ .hierarchy)
  exact ⟨expand_core hh C⟩

end Reverse

theorem reduced_to_internal_exact (h : InternalReduced.Theory.IsSatisfiable) : InternalExact.Theory.IsSatisfiable := by
  obtain ⟨M⟩ := h
  obtain ⟨H⟩ := reduced_expands (M := M) (fun σ hσ => FirstOrder.Language.Theory.realize_sentence_of_mem InternalReduced.Theory hσ)
  letI : Nonempty M := ⟨H.zero⟩
  letI := InternalExact.targetStructure H
  letI : M ⊨ InternalExact.Theory := ⟨fun σ h => InternalExact.model_realizes H σ h⟩
  exact FirstOrder.Language.Theory.Model.isSatisfiable M

theorem reduced_to_NF (h : InternalReduced.Theory.IsSatisfiable) : WeakBoffa.NFTheory.IsSatisfiable :=
  InternalExact.internal_exact_to_NF (reduced_to_internal_exact h)

theorem end_to_end (h : Marked.Rank.BoffaZF.IsSatisfiable) :
    InternalReduced.Theory.IsSatisfiable ∧ WeakBoffa.NFTheory.IsSatisfiable :=
  ⟨boffa_to_reduced h,reduced_to_NF (boffa_to_reduced h)⟩

end StrictHomogeneity.RealEmpty.InternalReduced

namespace StrictHomogeneity.RealEmpty.InternalReduced
open FirstOrder Language
open InternalExact (rawR rawC rawU rs rs_sentence)
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

section Expanded
variable {M : Type} [InternalExact.Lang.Structure M]

@[simp] theorem rv_pair {n : ℕ} (x y : InternalExact.T n) (w : Fin n → M) :
    InternalExact.rv (InternalExact.b x y) w =
      Structure.funMap (L := InternalExact.Lang) .pair ![InternalExact.rv x w,InternalExact.rv y w] := by
  unfold InternalExact.rv InternalExact.b
  rw [Term.realize]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Recover the original semantic hierarchy from any expanded model.
All auxiliary evaluations are used only on the domains specified by the axioms. -/
noncomputable def from_expanded (hh : ∀ σ, InternalExact.Axiom σ → M ⊨ σ) :
    InternalHierarchy M := by
  have hr {σ} (h : InternalExact.Axiom σ) := (rs_sentence σ).1 (hh σ h)
  have hz : rawR (rawC (M := M) 0) (rawC 1) := by
    have h := hr .omega
    simp [InternalExact.omegaAx,InternalExact.inductiveSet,InternalExact.succRel] at h
    exact h.1
  have hs : ∀ i : M, rawR i (rawC 1) → rawR (rawU 0 i) (rawC 1) := by
    have h := hr .succ
    simp [InternalExact.succAx,InternalExact.I,InternalExact.succRel,Fin.snoc] at h
    exact fun i hi => (h i hi).1
  let s (i : {x : M // rawR x (rawC 1)}) : {x : M // rawR x (rawC 1)} := ⟨rawU 0 i.val,hs i.val i.property⟩
  refine {
    mem := rawR, zero := rawC 0, omega := rawC 1, succ := s,
    P := fun i => rawU 1 i.val, e := fun i => rawU 2 i.val,
    pGraph := rawC 2, eGraph := rawC 3,
    pair := fun x y => Structure.funMap (L := InternalExact.Lang) .pair ![x,y],
    F := rawU 3,
    ambient := fun φ h => (InternalExact.rs_pure φ Fin.elim0).1 (hr (.ambient h)),
    ext := ?_, zero_empty := ?_, omega_inductive := ?_, omega_least := ?_,
    succ_spec := ?_, succ_inj := ?_, succ_nonzero := ?_, pred := ?_,
    pair_spec := ?_, pGraph_spec := ?_, eGraph_spec := ?_,
    empty := ?_, empty_distinct := ?_, disjoint := ?_,
    power := ?_, range := ?_, injective := ?_, surjective := ?_, coherence := ?_,
    outside := ?_, shift_tier := ?_, shift_empty := ?_,
    nf := InternalExact.exact_interprets_NF hh }
  · have h := hr .ext
    simp [InternalExact.extAx,InternalExact.ne,Fin.snoc] at h
    rintro a b ⟨x,hx⟩ hb
    exact h a b x hx hb
  · simpa [InternalExact.zeroAx,InternalExact.ne] using hr .zero
  · simpa [InternalExact.omegaAx,InternalExact.inductiveSet,InternalExact.succRel,InductiveR,CoherentTagged.Successor,Fin.snoc] using hr .omega
  · simpa [InternalExact.leastAx,InternalExact.inductiveSet,InternalExact.succRel,InternalExact.sub,InductiveR,CoherentTagged.Successor,Fin.snoc] using hr .least
  · intro i
    have h := hr .succ
    simp [InternalExact.succAx,InternalExact.I,InternalExact.succRel,Fin.snoc] at h
    exact (h i.val i.property).2
  · intro i j hij
    have h := hr .succInj
    simp [InternalExact.succInjAx,InternalExact.I,Fin.snoc] at h
    exact Subtype.ext (h _ _ i.property j.property (congrArg Subtype.val hij))
  · intro i
    have h := hr .succZero
    simp [InternalExact.succZeroAx,InternalExact.I,Fin.snoc] at h
    exact h _ i.property
  · intro i hi
    have h := hr .pred
    simp [InternalExact.predAx,InternalExact.I,Fin.snoc] at h
    obtain ⟨j,hj,he⟩ := h i.val i.property hi
    exact ⟨⟨j,hj⟩,Subtype.ext he⟩
  · simpa [InternalExact.pairAx,Fin.snoc] using hr .pair
  · intro z
    have h := hr .pGraph
    simp [InternalExact.pGraphAx,InternalExact.I,InternalExact.ord,Fin.snoc] at h
    constructor
    · intro hz
      obtain ⟨i,hi,he⟩ := (h z).1 hz
      exact ⟨⟨i,hi⟩,he⟩
    · rintro ⟨i,hi⟩
      exact (h z).2 ⟨i.val,i.property,hi⟩
  · intro z
    have h := hr .eGraph
    simp [InternalExact.eGraphAx,InternalExact.I,InternalExact.ord,Fin.snoc] at h
    constructor
    · intro hz
      obtain ⟨i,hi,he⟩ := (h z).1 hz
      exact ⟨⟨i,hi⟩,he⟩
    · rintro ⟨i,hi⟩
      exact (h z).2 ⟨i.val,i.property,hi⟩
  · intro i
    have h := hr .empty
    simp [InternalExact.emptyAx,InternalExact.I,InternalExact.ne,Fin.snoc] at h
    exact h _ i.property
  · intro i j hij
    have h := hr .emptyDistinct
    simp [InternalExact.emptyDistinctAx,InternalExact.I,Fin.snoc] at h
    exact Subtype.ext (h _ _ i.property j.property hij)
  · intro i j x hx hy
    have h := hr .disjoint
    simp [InternalExact.disjointAx,InternalExact.I,Fin.snoc] at h
    exact Subtype.ext (h _ _ x i.property j.property hx hy)
  · intro i y
    have h := hr .power
    simp [InternalExact.powerAx,InternalExact.I,InternalExact.ne,InternalExact.sub,Fin.snoc] at h
    exact h _ i.property y
  · intro i x hx
    have h := hr .range
    simp [InternalExact.rangeAx,InternalExact.I,Fin.snoc] at h
    exact h _ x i.property hx
  · intro i x y hx hy hxy
    have h := hr .inject
    simp [InternalExact.injectAx,InternalExact.I,Fin.snoc] at h
    exact h _ _ _ i.property hx hy hxy
  · intro i y hy
    have h := hr .surject
    simp [InternalExact.surjectAx,InternalExact.I,Fin.snoc] at h
    exact h _ y i.property hy
  · intro i y hy
    have h := hr .coherence
    simp [InternalExact.coherenceAx,InternalExact.I,Fin.snoc] at h
    exact h _ y i.property hy
  · intro x hx
    have h := hr .outside
    simp [InternalExact.outsideAx,InternalExact.I,Fin.snoc] at h
    exact h x (fun i hi hxi => hx ⟨⟨i,hi⟩,hxi⟩)
  · intro i
    have h := hr .shiftTier
    simp [InternalExact.shiftTierAx,InternalExact.I,Fin.snoc] at h
    exact h _ i.property
  · intro i
    have h := hr .shiftEmpty
    simp [InternalExact.shiftEmptyAx,InternalExact.I,Fin.snoc] at h
    exact h _ i.property
end Expanded

theorem internal_exact_to_reduced (h : InternalExact.Theory.IsSatisfiable) : InternalReduced.Theory.IsSatisfiable := by
  obtain ⟨M⟩ := h
  let H := from_expanded (M := M) (fun σ hσ => FirstOrder.Language.Theory.realize_sentence_of_mem InternalExact.Theory hσ)
  letI : Nonempty M := ⟨H.zero⟩
  letI := ExactFO.structureOn H.mem (Empty.elim : Empty → M) H.F
  letI : M ⊨ InternalReduced.Theory := ⟨fun σ h => reduced_model H σ h⟩
  exact FirstOrder.Language.Theory.Model.isSatisfiable M

theorem satisfiable_iff : InternalReduced.Theory.IsSatisfiable ↔ InternalExact.Theory.IsSatisfiable :=
  ⟨reduced_to_internal_exact,internal_exact_to_reduced⟩

end StrictHomogeneity.RealEmpty.InternalReduced

namespace StrictHomogeneity.RealEmpty.InternalReduced
open FirstOrder Language ExactFO

/-- The interpreted relation uses the actual membership and shift of the
given reduced model, not a replacement relation on the same carrier. -/
theorem reduced_interprets_NF {M : Type} [L.Structure M]
    (hh : ∀ σ, Axiom σ → M ⊨ σ) :
    ∃ a : M, CoherentTagged.NFModel (fun x y : {x // rel (C := Empty) M x a} =>
      rel (C := Empty) M x.val (shift (C := Empty) M y.val)) := by
  obtain ⟨z,w,gp,ge,C⟩ := eval_hierarchy.1 (hh _ .hierarchy)
  let H := expand_core hh C
  exact ⟨H.P ⟨H.zero,H.omega_inductive.1⟩,H.nf⟩

end StrictHomogeneity.RealEmpty.InternalReduced

namespace StrictHomogeneity.RealEmpty.InternalReduced

/-- The reduced language has no constants or additional function symbols. -/
theorem only_unary_function (n : ℕ) (f : L.Functions n) : n = 1 := by
  cases f with
  | named c => exact c.elim
  | shift => rfl

end StrictHomogeneity.RealEmpty.InternalReduced
