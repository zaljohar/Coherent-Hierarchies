import StrictHomogeneity.InternalExactFO

namespace StrictHomogeneity.RealEmpty.InternalExact
open FirstOrder Language CoherentTagged DefinableMaps

/-- The direct interpretation needs only the standard finite iterates of
the internal successor. It applies to any model, not just the one built
from a Boffa source. -/
theorem interpret_semantic {M : Type} (Q : M → M → Prop) (B d : ℕ → M) (F : M → M)
    (hempty : ∀ i x, ¬ Q x (d i))
    (hpow : ∀ i y, Q y (B (i+1)) ↔ ((∃ x, Q x y) ∧ ∀ x, Q x y → Q x (B i)) ∨ y = d i)
    (hext : ∀ a b, ((∃ x, Q x a) ∧ ∀ x, Q x a ↔ Q x b) → a = b)
    (hrange : ∀ i x, Q x (B i) → Q (F x) (B (i+1)))
    (hinj : ∀ i x y, (Q x (B i) ∧ Q y (B i)) ∧ F x = F y → x = y)
    (hsurj : ∀ i y, Q y (B (i+1)) → ∃ x, Q x (B i) ∧ F x = y)
    (hcoh : ∀ i y, Q y (B (i+1)) → ∀ u, Q u (F y) ↔ ∃ x, Q x y ∧ F x = u)
    (hsep : PureSeparation Q) :
    NFModel (fun x y : {x // Q x (B 0)} => Q x.val (F y.val)) := by
  letI : Nonempty M := ⟨d 0⟩
  have hm (i : ℕ) : Q (d i) (B (i+1)) := (hpow i _).2 (Or.inr rfl)
  have hsub (i : ℕ) {y : M} (hy : Q y (B (i+1))) : ∀ x, Q x y → Q x (B i) := by
    rcases (hpow i y).1 hy with ⟨_,hs⟩|he
    · exact hs
    · exact fun x hx => False.elim (hempty i x (he ▸ hx))
  have hrep (i : ℕ) (a : M) (ha : ∀ x, Q x a → Q x (B i)) :
      ∃ y, Q y (B (i+1)) ∧ ∀ x, Q x (B i) → (Q x y ∧ y ≠ d i ↔ Q x a) := by
    classical
    by_cases hne : ∃ x, Q x a
    · refine ⟨a,(hpow i a).2 (Or.inl ⟨hne,ha⟩),fun x _ => ?_⟩
      have hna : a ≠ d i := fun he => hne.elim (fun z hz => hempty i z (he ▸ hz))
      simp [hna]
    · exact ⟨d i,hm i,fun x _ => iff_of_false (fun h => h.2 rfl) (fun h => hne ⟨x,h⟩)⟩
  have hext' (i : ℕ) (a b : M) (ha : Q a (B (i+1))) (hb : Q b (B (i+1)))
      (h : ∀ x, Q x (B i) → (Q x a ∧ a ≠ d i ↔ Q x b ∧ b ≠ d i)) : a = b := by
    have hall : ∀ x, Q x a ↔ Q x b := by
      intro x
      constructor
      · intro hx
        exact ((h x (hsub i ha x hx)).1 ⟨hx,fun he => hempty i x (he ▸ hx)⟩).1
      · intro hx
        exact ((h x (hsub i hb x hx)).2 ⟨hx,fun he => hempty i x (he ▸ hx)⟩).1
    rcases (hpow i a).1 ha with ⟨hne,_⟩|he
    · exact hext a b ⟨hne,hall⟩
    · rcases (hpow i b).1 hb with ⟨⟨x,hx⟩,_⟩|hf
      · exact False.elim (hempty i x (he ▸ (hall x).2 hx))
      · exact he.trans hf.symm
  let step (i : ℕ) : {x // Q x (B i)} ≃ {x // Q x (B (i+1))} :=
    Equiv.ofBijective (fun x => ⟨F x.val,hrange i _ x.property⟩)
      ⟨fun x y he => Subtype.ext (hinj i _ _ ⟨⟨x.property,y.property⟩,congrArg Subtype.val he⟩),
        fun y => by obtain ⟨x,hx,he⟩ := hsurj i _ y.property; exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩
  have hcoh' (i : ℕ) (x : {x // Q x (B i)}) (y : {y // Q y (B (i+1))}) :
      Q (F x.val) (F y.val) ↔ Q x.val y.val := by
    rw [hcoh i _ y.property]
    exact ⟨fun ⟨z,hz,hze⟩ => (hinj i _ _ ⟨⟨hsub i y.property _ hz,x.property⟩,hze⟩) ▸ hz,
      fun hz => ⟨x.val,hz,rfl⟩⟩
  let J : Marked.Hierarchy Q := ⟨B,d,step,hrep,hext',fun i x y => by
    change (Q (F x.val) (F y.val) ∧ F y.val ≠ d (i+1)) ↔ Q x.val y.val ∧ y.val ≠ d i
    exact ⟨fun h => ⟨(hcoh' i x y).1 h.1,fun he => hempty i _ (he ▸ (hcoh' i x y).1 h.1)⟩,
      fun h => ⟨(hcoh' i x y).2 h.1,fun he => hempty (i+1) _ (he ▸ (hcoh' i x y).2 h.1)⟩⟩⟩
  have hne : Nonempty (J.Carrier 0) := ⟨(step 0).symm ⟨d 0,hm 0⟩⟩
  have hnf : NFModel J.collapsed := ⟨hne,J.extensionality,J.comprehension hsep⟩
  have heq : J.collapsed = (fun x y : {x // Q x (B 0)} => Q x.val (F y.val)) := by
    funext x y
    apply propext
    change (Q x.val (F y.val) ∧ F y.val ≠ d 0) ↔ Q x.val (F y.val)
    exact ⟨And.left,fun h => ⟨h,fun he => hempty 0 _ (he ▸ h)⟩⟩
  exact heq ▸ hnf

section RawModel
variable {M : Type} [Lang.Structure M]
def rawR (x y : M) := Structure.RelMap (L := Lang) RelationSymbol.membership ![x,y]
def rawC (i : Fin 4) : M := Structure.funMap (L := Lang) (.c i) Fin.elim0
def rawU (i : Fin 4) (x : M) : M := Structure.funMap (L := Lang) (.u i) ![x]

def rv {n} (x : T n) (w : Fin n → M) := x.realize (Sum.elim Empty.elim w)
def rs {n} (φ : A n) (w : Fin n → M) := φ.Realize Empty.elim w

@[simp] theorem rv_v {n} (i : Fin n) (w : Fin n → M) : rv (v i) w = w i := rfl
@[simp] theorem rv_c {n} (i : Fin 4) (w : Fin n → M) : rv (c i) w = rawC i := by
  simp [rv,c,rawC,Term.realize]
  congr; funext j; exact Fin.elim0 j
@[simp] theorem rv_u {n} (i : Fin 4) (x : T n) (w : Fin n → M) : rv (u i x) w = rawU i (rv x w) := by
  unfold rv u rawU
  rw [Term.realize]
  congr 1
  funext j; fin_cases j; rfl
@[simp] theorem rv_wk {n} (x : T n) (w : Fin n → M) (a : M) : rv (wk x) (Fin.snoc w a) = rv x w := by
  unfold rv wk
  rw [Term.realize_relabel]
  congr 1
  funext i; cases i with
  | inl e => exact e.elim
  | inr i => simp
@[simp] theorem rs_mem {n} (x y : T n) (w : Fin n → M) : rs (mem x y) w ↔ rawR (rv x w) (rv y w) := by
  change Structure.RelMap (L := Lang) RelationSymbol.membership _ ↔ _
  have h : (fun i : Fin 2 => (![x,y] i).realize (Sum.elim Empty.elim w)) = ![rv x w,rv y w] := by funext i; fin_cases i <;> rfl
  rw [h]; rfl
@[simp] theorem rs_eq {n} (x y : T n) (w : Fin n → M) : rs (eq x y) w ↔ rv x w = rv y w := Iff.rfl
@[simp] theorem rs_all {n} (φ : A (n+1)) (w : Fin n → M) : rs φ.all w ↔ ∀ x, rs φ (Fin.snoc w x) := Iff.rfl
@[simp] theorem rs_ex {n} (φ : A (n+1)) (w : Fin n → M) : rs φ.ex w ↔ ∃ x, rs φ (Fin.snoc w x) := BoundedFormula.realize_ex
@[simp] theorem rs_inf {n} (p q : A n) (w : Fin n → M) : rs (p ⊓ q) w ↔ rs p w ∧ rs q w := BoundedFormula.realize_inf
@[simp] theorem rs_sup {n} (p q : A n) (w : Fin n → M) : rs (p ⊔ q) w ↔ rs p w ∨ rs q w := BoundedFormula.realize_sup
@[simp] theorem rs_imp {n} (p q : A n) (w : Fin n → M) : rs (p.imp q) w ↔ (rs p w → rs q w) := Iff.rfl
@[simp] theorem rs_not {n} (p : A n) (w : Fin n → M) : rs p.not w ↔ ¬ rs p w := BoundedFormula.realize_not
@[simp] theorem rs_iff {n} (p q : A n) (w : Fin n → M) : rs (p.iff q) w ↔ (rs p w ↔ rs q w) := BoundedFormula.realize_iff
@[simp] theorem rs_pure {n} (φ : Fml Empty n) (w : Fin n → M) : rs (pure φ) w ↔ φ.eval rawR Empty.elim w := by
  induction φ with
  | bot => rfl
  | equal a b => cases a <;> cases b <;> first | rfl | contradiction
  | mem a b =>
    cases a <;> cases b <;> try contradiction
    simp [pure,Fml.eval,Atom.eval]
  | imp p q hp hq => exact imp_congr (hp w) (hq w)
  | all p hp => exact forall_congr' (fun x => hp (Fin.snoc w x))

theorem rs_sentence (σ : A 0) : M ⊨ σ ↔ rs σ (Fin.elim0 : Fin 0 → M) := by
  rw [Sentence.Realize,Formula.Realize]
  have h : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have h' : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
  rw [h,h']; rfl

def natIdx : ℕ → M
  | 0 => rawC 0
  | n+1 => rawU 0 (natIdx n)
def stdP (i : ℕ) : M := rawU 1 (natIdx i)
def stdE (i : ℕ) : M := rawU 2 (natIdx i)

/-- Every model of the actual finitary internally indexed theory interprets
NF using the standard levels, while its coherence axioms concern all levels. -/
theorem exact_interprets_NF (hh : ∀ σ, Axiom σ → M ⊨ σ) :
    NFModel (fun x y : {x : M // rawR x (stdP 0)} => rawR x.val (rawU 3 y.val)) := by
  have hreal {σ} (h : Axiom σ) := (rs_sentence σ).1 (hh σ h)
  have hz : rawR (rawC (M := M) 0) (rawC 1) := by
    have h := hreal .omega
    simp [omegaAx,inductiveSet,succRel] at h
    exact h.1
  have hs : ∀ i : M, rawR i (rawC 1) → rawR (rawU 0 i) (rawC 1) := by
    have h := hreal .succ
    simp [succAx,I,succRel,Fin.snoc] at h
    exact fun i hi => (h i hi).1
  have hi (n : ℕ) : rawR (natIdx (M := M) n) (rawC 1) := by
    induction n with
    | zero => exact hz
    | succ n ih => exact hs _ ih
  apply interpret_semantic rawR stdP stdE (rawU 3)
  · intro i
    have h := hreal .empty
    simp [emptyAx,I,ne,Fin.snoc] at h
    exact h _ (hi i)
  · intro i y
    have h := hreal .power
    simp [powerAx,I,ne,sub,Fin.snoc] at h
    exact h _ (hi i) y
  · simpa [extAx,ne,Fin.snoc] using hreal .ext
  · intro i x hx
    have h := hreal .range
    simp [rangeAx,I,Fin.snoc] at h
    exact h _ x (hi i) hx
  · intro i x y hxy
    have h := hreal .inject
    simp [injectAx,I,Fin.snoc] at h
    exact h _ x y (hi i) hxy.1.1 hxy.1.2 hxy.2
  · intro i y hy
    have h := hreal .surject
    simp [surjectAx,I,Fin.snoc] at h
    exact h _ y (hi i) hy
  · intro i y hy
    have h := hreal .coherence
    simp [coherenceAx,I,Fin.snoc] at h
    exact h _ y (hi i) hy
  · intro n φ a p
    have ht := (rs_pure (separationSentence φ) Fin.elim0).1 (hreal (.ambient (.separation n φ)))
    exact (eval_separationOpen φ p a).1 ((eval_closeAll _).1 ht (Fin.snoc p a))

end RawModel

theorem internal_exact_to_NF (h : InternalExact.Theory.IsSatisfiable) : WeakBoffa.NFTheory.IsSatisfiable := by
  obtain ⟨M⟩ := h
  exact WeakBoffa.nf_satisfiable (exact_interprets_NF (M := M) (fun σ hσ =>
    FirstOrder.Language.Theory.realize_sentence_of_mem InternalExact.Theory hσ))

end StrictHomogeneity.RealEmpty.InternalExact

#print axioms StrictHomogeneity.RealEmpty.InternalExact.exact_interprets_NF
#print axioms StrictHomogeneity.RealEmpty.InternalExact.internal_exact_to_NF
