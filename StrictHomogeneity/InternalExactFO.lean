import StrictHomogeneity.InternalFinalEndpoint

namespace StrictHomogeneity.RealEmpty.InternalExact
open FirstOrder Language CoherentTagged
open InternalModelTheory

/-- A definitional expansion of the internally indexed theory: constants
0, omega, and the two graph sets, four unary operations (successor,
tier evaluation, empty evaluation, F), and the unordered pair operation.
Only F is required to be external. The auxiliary operations are specified
on the internal index domain and by their actual set graphs. -/
inductive Fn : ℕ → Type
  | c : Fin 4 → Fn 0
  | u : Fin 4 → Fn 1
  | pair : Fn 2
def Lang : Language where
  Functions := Fn
  Relations := RelationSymbol

abbrev T (n : ℕ) := Lang.Term (Empty ⊕ Fin n)
abbrev A (n : ℕ) := Lang.BoundedFormula Empty n
def v {n} (i : Fin n) : T n := .var (.inr i)
def c {n} (i : Fin 4) : T n := .func (.c i) Fin.elim0
def u {n} (i : Fin 4) (x : T n) : T n := .func (.u i) ![x]
def b {n} (x y : T n) : T n := .func .pair ![x,y]
def ord {n} (x y : T n) : T n := b (b x x) (b x y)
def mem {n} (x y : T n) : A n := .rel RelationSymbol.membership ![x,y]
def eq {n} (x y : T n) : A n := .equal x y
def wk {n} (x : T n) : T (n+1) := x.relabel (Sum.map id Fin.castSucc)
def I {n} (x : T n) : A n := mem x (c 1)
def ne {n} (x : T n) : A n := .ex (mem (v (Fin.last n)) (wk x))
def sub {n} (x y : T n) : A n := .all (.imp (mem (v (Fin.last n)) (wk x)) (mem (v (Fin.last n)) (wk y)))
def succRel {n} (x y : T n) : A n := .all
  ((mem (v (Fin.last n)) (wk y)).iff ((mem (v (Fin.last n)) (wk x)) ⊔ eq (v (Fin.last n)) (wk x)))
def inductiveSet {n} (x : T n) : A n := mem (c 0) x ⊓
  (.all (.imp (mem (v (Fin.last n)) (wk x))
    (.ex (mem (v (Fin.last (n+1))) (wk (wk x)) ⊓ succRel (v (Fin.last n).castSucc) (v (Fin.last (n+1)))))))

def extAx : A 0 := .all (.all (.imp (ne (v 0) ⊓ .all ((mem (v 2) (v 0)).iff (mem (v 2) (v 1)))) (eq (v 0) (v 1))))
def zeroAx : A 0 := (ne (c 0)).not
def omegaAx : A 0 := inductiveSet (c 1)
def leastAx : A 0 := .all (.imp (inductiveSet (v 0)) (sub (c 1) (v 0)))
def succAx : A 0 := .all (.imp (I (v 0)) (I (u 0 (v 0)) ⊓ succRel (v 0) (u 0 (v 0))))
def succInjAx : A 0 := .all (.all (.imp (I (v 0) ⊓ I (v 1) ⊓ eq (u 0 (v 0)) (u 0 (v 1))) (eq (v 0) (v 1))))
def succZeroAx : A 0 := .all (.imp (I (v 0)) (eq (u 0 (v 0)) (c 0)).not)
def predAx : A 0 := .all (.imp (I (v 0) ⊓ (eq (v 0) (c 0)).not) (.ex (I (v 1) ⊓ eq (u 0 (v 1)) (v 0))))
def pairAx : A 0 := .all (.all (.all ((mem (v 2) (b (v 0) (v 1))).iff (eq (v 2) (v 0) ⊔ eq (v 2) (v 1)))))
def pGraphAx : A 0 := .all ((mem (v 0) (c 2)).iff (.ex (I (v 1) ⊓ eq (ord (v 1) (u 1 (v 1))) (v 0))))
def eGraphAx : A 0 := .all ((mem (v 0) (c 3)).iff (.ex (I (v 1) ⊓ eq (ord (u 0 (v 1)) (u 2 (v 1))) (v 0))))
def emptyAx : A 0 := .all (.imp (I (v 0)) (ne (u 2 (v 0))).not)
def emptyDistinctAx : A 0 := .all (.all (.imp (I (v 0) ⊓ I (v 1) ⊓ eq (u 2 (v 0)) (u 2 (v 1))) (eq (v 0) (v 1))))
def disjointAx : A 0 := .all (.all (.all (.imp (I (v 0) ⊓ I (v 1) ⊓ mem (v 2) (u 1 (v 0)) ⊓ mem (v 2) (u 1 (v 1))) (eq (v 0) (v 1)))))
def powerAx : A 0 := .all (.imp (I (v 0)) (.all ((mem (v 1) (u 1 (u 0 (v 0)))).iff
  ((ne (v 1) ⊓ sub (v 1) (u 1 (v 0))) ⊔ eq (v 1) (u 2 (v 0))))))
def rangeAx : A 0 := .all (.all (.imp (I (v 0) ⊓ mem (v 1) (u 1 (v 0))) (mem (u 3 (v 1)) (u 1 (u 0 (v 0))))))
def injectAx : A 0 := .all (.all (.all (.imp (I (v 0) ⊓ mem (v 1) (u 1 (v 0)) ⊓ mem (v 2) (u 1 (v 0)) ⊓ eq (u 3 (v 1)) (u 3 (v 2))) (eq (v 1) (v 2)))))
def surjectAx : A 0 := .all (.all (.imp (I (v 0) ⊓ mem (v 1) (u 1 (u 0 (v 0)))) (.ex (mem (v 2) (u 1 (v 0)) ⊓ eq (u 3 (v 2)) (v 1)))))
def coherenceAx : A 0 := .all (.all (.imp (I (v 0) ⊓ mem (v 1) (u 1 (u 0 (v 0))))
  (.all ((mem (v 2) (u 3 (v 1))).iff (.ex (mem (v 3) (v 1) ⊓ eq (u 3 (v 3)) (v 2)))))))
def outsideAx : A 0 := .all (.imp ((BoundedFormula.ex (I (v 1) ⊓ mem (v 0) (u 1 (v 1)))).not) (eq (u 3 (v 0)) (v 0)))
def shiftTierAx : A 0 := .all (.imp (I (v 0)) (eq (u 3 (u 1 (v 0))) (u 1 (u 0 (v 0)))))
def shiftEmptyAx : A 0 := .all (.imp (I (v 0)) (eq (u 3 (u 2 (v 0))) (u 2 (u 0 (v 0)))))

def pure : {n : ℕ} → Fml Empty n → A n
  | _,.bot => .falsum
  | _,.equal (.var i) (.var j) => eq (v i) (v j)
  | _,.mem (.var i) (.var j) => mem (v i) (v j)
  | _,.equal (.constant e) _ => e.elim
  | _,.equal _ (.constant e) => e.elim
  | _,.mem (.constant e) _ => e.elim
  | _,.mem _ (.constant e) => e.elim
  | _,.imp p q => .imp (pure p) (pure q)
  | _,.all p => .all (pure p)

inductive Axiom : A 0 → Prop where
  | ambient {φ} : Exact.Ambient φ → Axiom (pure φ)
  | ext : Axiom extAx
  | zero : Axiom zeroAx
  | omega : Axiom omegaAx
  | least : Axiom leastAx
  | succ : Axiom succAx
  | succInj : Axiom succInjAx
  | succZero : Axiom succZeroAx
  | pred : Axiom predAx
  | pair : Axiom pairAx
  | pGraph : Axiom pGraphAx
  | eGraph : Axiom eGraphAx
  | empty : Axiom emptyAx
  | emptyDistinct : Axiom emptyDistinctAx
  | disjoint : Axiom disjointAx
  | power : Axiom powerAx
  | range : Axiom rangeAx
  | inject : Axiom injectAx
  | surject : Axiom surjectAx
  | coherence : Axiom coherenceAx
  | outside : Axiom outsideAx
  | shiftTier : Axiom shiftTierAx
  | shiftEmpty : Axiom shiftEmptyAx

def Theory : Lang.Theory := {φ | Axiom φ}

variable {N : Type} (H : InternalHierarchy N)
noncomputable def unary (j : Fin 4) (x : N) : N := by
  classical
  exact (![fun x => if h : H.mem x H.omega then (H.succ ⟨x,h⟩).val else x,
    fun x => if h : H.mem x H.omega then H.P ⟨x,h⟩ else x,
    fun x => if h : H.mem x H.omega then H.e ⟨x,h⟩ else x,H.F] : Fin 4 → N → N) j x
noncomputable def targetStructure : Lang.Structure N where
  funMap f v := match f with
    | .c i => (![H.zero,H.omega,H.pGraph,H.eGraph] : Fin 4 → N) i
    | .u i => unary H i (v 0)
    | .pair => H.pair (v 0) (v 1)
  RelMap r v := match r with | .membership => H.mem (v 0) (v 1)

noncomputable def val (H : InternalHierarchy N) {n} (x : T n) (w : Fin n → N) := letI := targetStructure H; x.realize (Sum.elim Empty.elim w)
def sat (H : InternalHierarchy N) {n} (φ : A n) (w : Fin n → N) := letI := targetStructure H; φ.Realize Empty.elim w

section Evaluation
noncomputable local instance : Lang.Structure N := targetStructure H
@[simp] theorem val_v {n} (i : Fin n) (w : Fin n → N) : val H (v i) w = w i := rfl
@[simp] theorem val_c {n} (i : Fin 4) (w : Fin n → N) : val H (c i) w = (![H.zero,H.omega,H.pGraph,H.eGraph] : Fin 4 → N) i := rfl
@[simp] theorem val_u {n} (i : Fin 4) (x : T n) (w : Fin n → N) : val H (u i x) w = unary H i (val H x w) := rfl
@[simp] theorem val_b {n} (x y : T n) (w : Fin n → N) : val H (b x y) w = H.pair (val H x w) (val H y w) := rfl
@[simp] theorem val_wk {n} (x : T n) (w : Fin n → N) (a : N) : val H (wk x) (Fin.snoc w a) = val H x w := by
  letI := targetStructure H
  unfold val wk
  rw [Term.realize_relabel]
  congr 1
  funext i; cases i with
  | inl e => exact e.elim
  | inr i => simp [Function.comp_def]
@[simp] theorem sat_mem {n} (x y : T n) (w : Fin n → N) : sat H (mem x y) w ↔ H.mem (val H x w) (val H y w) := Iff.rfl
@[simp] theorem sat_eq {n} (x y : T n) (w : Fin n → N) : sat H (eq x y) w ↔ val H x w = val H y w := Iff.rfl
@[simp] theorem sat_all {n} (φ : A (n+1)) (w : Fin n → N) : sat H φ.all w ↔ ∀ x, sat H φ (Fin.snoc w x) := Iff.rfl
@[simp] theorem sat_ex {n} (φ : A (n+1)) (w : Fin n → N) : sat H φ.ex w ↔ ∃ x, sat H φ (Fin.snoc w x) := by
  letI := targetStructure H
  exact BoundedFormula.realize_ex
@[simp] theorem sat_inf {n} (p q : A n) (w : Fin n → N) : sat H (p ⊓ q) w ↔ sat H p w ∧ sat H q w := by
  letI := targetStructure H
  exact BoundedFormula.realize_inf
@[simp] theorem sat_sup {n} (p q : A n) (w : Fin n → N) : sat H (p ⊔ q) w ↔ sat H p w ∨ sat H q w := by
  letI := targetStructure H
  exact BoundedFormula.realize_sup
@[simp] theorem sat_imp {n} (p q : A n) (w : Fin n → N) : sat H (p.imp q) w ↔ (sat H p w → sat H q w) := Iff.rfl
@[simp] theorem sat_not {n} (p : A n) (w : Fin n → N) : sat H p.not w ↔ ¬ sat H p w := by
  letI := targetStructure H
  exact BoundedFormula.realize_not
@[simp] theorem sat_iff {n} (p q : A n) (w : Fin n → N) : sat H (p.iff q) w ↔ (sat H p w ↔ sat H q w) := by
  letI := targetStructure H
  exact BoundedFormula.realize_iff
@[simp] theorem sat_pure {n} (φ : Fml Empty n) (w : Fin n → N) : sat H (pure φ) w ↔ φ.eval H.mem Empty.elim w := by
  induction φ with
  | bot => rfl
  | equal a b => cases a <;> cases b <;> first | rfl | contradiction
  | mem a b => cases a <;> cases b <;> first | rfl | contradiction
  | imp p q hp hq => exact imp_congr (hp w) (hq w)
  | all p hp => exact forall_congr' (fun x => hp (Fin.snoc w x))

theorem model_realizes (σ : A 0) (hσ : Axiom σ) : letI := targetStructure H; N ⊨ σ := by
  letI := targetStructure H
  classical
  have hs : N ⊨ σ ↔ sat H σ (Fin.elim0 : Fin 0 → N) := by
    rw [Sentence.Realize,Formula.Realize]
    have h : (default : Empty → N) = Empty.elim := Subsingleton.elim _ _
    have h' : (default : Fin 0 → N) = Fin.elim0 := Subsingleton.elim _ _
    rw [h,h']; rfl
  apply hs.2
  cases hσ with
  | ambient ha => exact (sat_pure H _ _).2 (H.ambient _ ha)
  | ext => simpa [extAx,ne,Fin.snoc] using H.ext
  | zero => simpa [zeroAx,ne] using H.zero_empty
  | omega => simpa [omegaAx,inductiveSet,succRel,InductiveR,Fin.snoc,Successor] using H.omega_inductive
  | least => simpa [leastAx,inductiveSet,succRel,sub,InductiveR,Fin.snoc,Successor] using H.omega_least
  | succ => 
    simp [succAx,I,unary,succRel,Fin.snoc]
    intro i hi
    simpa [hi,Successor] using And.intro (H.succ ⟨i,hi⟩).property (H.succ_spec ⟨i,hi⟩)
  | succInj =>
    simp [succInjAx,I,unary,Fin.snoc]
    intro i j hi hj he
    exact congrArg Subtype.val (H.succ_inj (Subtype.ext (by simpa [hi,hj] using he)))
  | succZero =>
    simp [succZeroAx,I,unary,Fin.snoc]
    intro i hi
    simpa [hi] using H.succ_nonzero ⟨i,hi⟩
  | pred =>
    simp [predAx,I,unary,Fin.snoc]
    intro i hi hn
    obtain ⟨j,hj⟩ := H.pred ⟨i,hi⟩ hn
    exact ⟨j.val,j.property,by simpa [j.property] using congrArg Subtype.val hj⟩
  | pair => simpa [pairAx,Fin.snoc] using H.pair_spec
  | pGraph =>
    simp [pGraphAx,I,ord,unary,Fin.snoc]
    intro z
    rw [H.pGraph_spec]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i.val,i.property,by simpa [i.property] using hi⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨⟨i,hi⟩,by simpa [hi] using he⟩
  | eGraph =>
    simp [eGraphAx,I,ord,unary,Fin.snoc]
    intro z
    rw [H.eGraph_spec]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i.val,i.property,by simpa [i.property] using hi⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨⟨i,hi⟩,by simpa [hi] using he⟩
  | empty =>
    simp [emptyAx,I,ne,unary,Fin.snoc]
    intro i hi x
    simpa [hi] using H.empty ⟨i,hi⟩ x
  | emptyDistinct =>
    simp [emptyDistinctAx,I,unary,Fin.snoc]
    intro i j hi hj he
    exact congrArg Subtype.val (H.empty_distinct (by simpa [hi,hj] using he))
  | disjoint =>
    simp [disjointAx,I,unary,Fin.snoc]
    intro i j x hi hj hx hy
    exact congrArg Subtype.val (H.disjoint ⟨i,hi⟩ ⟨j,hj⟩ x (by simpa [hi] using hx) (by simpa [hj] using hy))
  | power =>
    simp [powerAx,I,ne,sub,unary,Fin.snoc]
    intro i hi y
    simpa [hi,(H.succ ⟨i,hi⟩).property] using H.power ⟨i,hi⟩ y
  | range =>
    simp [rangeAx,I,unary,Fin.snoc]
    intro i x hi hx
    simpa [hi,(H.succ ⟨i,hi⟩).property] using H.range ⟨i,hi⟩ x (by simpa [hi] using hx)
  | inject =>
    simp [injectAx,I,unary,Fin.snoc]
    intro i x y hi hx hy he
    exact H.injective ⟨i,hi⟩ x y (by simpa [hi] using hx) (by simpa [hi] using hy) he
  | surject =>
    simp [surjectAx,I,unary,Fin.snoc]
    intro i y hi hy
    simpa [hi] using H.surjective ⟨i,hi⟩ y (by simpa [hi,(H.succ ⟨i,hi⟩).property] using hy)
  | coherence =>
    simp [coherenceAx,I,unary,Fin.snoc]
    intro i y hi hy
    exact H.coherence ⟨i,hi⟩ y (by simpa [hi,(H.succ ⟨i,hi⟩).property] using hy)
  | outside =>
    simp [outsideAx,I,unary,Fin.snoc]
    intro x h
    apply H.outside
    rintro ⟨i,hi⟩
    exact h i.val i.property (by simpa [i.property] using hi)
  | shiftTier =>
    simp [shiftTierAx,I,unary,Fin.snoc]
    intro i hi
    simpa [hi,(H.succ ⟨i,hi⟩).property] using H.shift_tier ⟨i,hi⟩
  | shiftEmpty =>
    simp [shiftEmptyAx,I,unary,Fin.snoc]
    intro i hi
    simpa [hi,(H.succ ⟨i,hi⟩).property] using H.shift_empty ⟨i,hi⟩

end Evaluation

theorem boffa_to_internal_exact (hb : Marked.Rank.BoffaZF.IsSatisfiable) : InternalExact.Theory.IsSatisfiable := by
  obtain ⟨N,⟨H⟩⟩ := boffa_to_internal_hierarchy hb
  letI : Nonempty N := ⟨H.zero⟩
  letI := targetStructure H
  letI : N ⊨ InternalExact.Theory := ⟨fun σ h => model_realizes H σ h⟩
  exact FirstOrder.Language.Theory.Model.isSatisfiable N

theorem end_to_end (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    InternalExact.Theory.IsSatisfiable ∧ WeakBoffa.NFTheory.IsSatisfiable := by
  obtain ⟨N,⟨H⟩⟩ := boffa_to_internal_hierarchy hb
  letI : Nonempty N := ⟨H.zero⟩
  letI := targetStructure H
  letI : N ⊨ InternalExact.Theory := ⟨fun σ h => model_realizes H σ h⟩
  exact ⟨FirstOrder.Language.Theory.Model.isSatisfiable N, WeakBoffa.nf_satisfiable H.nf⟩

end StrictHomogeneity.RealEmpty.InternalExact

#print axioms StrictHomogeneity.RealEmpty.InternalExact.boffa_to_internal_exact

#print axioms StrictHomogeneity.RealEmpty.InternalExact.end_to_end
