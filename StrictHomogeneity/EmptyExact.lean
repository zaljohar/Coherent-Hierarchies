import StrictHomogeneity.EmptyHierarchy
import StrictHomogeneity.MarkedRank

namespace StrictHomogeneity.RealEmpty.Exact
open FirstOrder Language DefinableMaps Untagged ExactFO
open CoherentTagged (eval_unionSentence NFModel)
set_option linter.unusedSimpArgs false

inductive Name where
  | tier : ℕ → Name
  | emptyCode : ℕ → Name
abbrev T (n : ℕ) := Tm Name n
abbrev A (n : ℕ) := BF Name n
def P {n : ℕ} (i : ℕ) : T n := c (.tier i)
def e {n : ℕ} (i : ℕ) : T n := c (.emptyCode i)
-- e i denotes the empty object at P_(i+1).
def nonemptyFO {n : ℕ} (a : T n) : A n := .ex (mem (v (Fin.last n)) (wk a))
def extAx : A 0 := .all (.all (.imp
  (nonemptyFO (v 0) ⊓ .all ((mem (v 2) (v 0)).iff (mem (v 2) (v 1)))) (eq (v 0) (v 1))))
def emptyAx (i : ℕ) : A 0 := (nonemptyFO (e i)).not
def markerAx (i : ℕ) : A 0 := mem (e i) (P (i+1))
def distinctAx (i j : ℕ) : A 0 := (eq (e i) (e j)).not
def powerAx (i : ℕ) : A 0 := .all ((mem (v 0) (P (i+1))).iff
  ((nonemptyFO (v 0) ⊓ subFO (v 0) (P i)) ⊔ eq (v 0) (e i)))
def disjointAx (i j : ℕ) : A 0 := .all (.imp (mem (v 0) (P i)) (mem (v 0) (P j)).not)
def rangeAx (i : ℕ) : A 0 := .all (.imp (mem (v 0) (P i)) (mem (f (v 0)) (P (i+1))))
def injectAx (i : ℕ) : A 0 := .all (.all (.imp
  (mem (v 0) (P i) ⊓ mem (v 1) (P i) ⊓ eq (f (v 0)) (f (v 1))) (eq (v 0) (v 1))))
def surjectAx (i : ℕ) : A 0 := .all (.imp (mem (v 0) (P (i+1))) (.ex
  (mem (v 1) (P i) ⊓ eq (f (v 1)) (v 0))))
def coherenceAx (i : ℕ) : A 0 := .all (.imp (mem (v 0) (P (i+1))) (.all
  ((mem (v 1) (f (v 0))).iff (.ex (mem (v 2) (v 0) ⊓ eq (f (v 2)) (v 1))))))

inductive Ambient : Fml Empty 0 → Prop where
  | empty : Ambient emptySentence
  | pair : Ambient pairingSentence
  | union : Ambient CoherentTagged.unionSentence
  | power : Ambient powerSetSentence
  | infinity : Ambient ExactZF.infinitySentence
  | foundation : Ambient foundationSentence
  | separation (n : ℕ) (φ : Fml Empty (n+1)) : Ambient (separationSentence φ)
  | replacement (n : ℕ) (φ : Fml Empty (n+2)) : Ambient (ExactZF.fullReplacementSentence φ)

inductive Axiom : A 0 → Prop where
  | ambient {φ} : Ambient φ → Axiom (pure φ)
  | ext : Axiom extAx
  | empty (i : ℕ) : Axiom (emptyAx i)
  | marker (i : ℕ) : Axiom (markerAx i)
  | distinct (i j : ℕ) : i < j → Axiom (distinctAx i j)
  | power (i : ℕ) : Axiom (powerAx i)
  | disjoint (i j : ℕ) : i < j → Axiom (disjointAx i j)
  | range (i : ℕ) : Axiom (rangeAx i)
  | inject (i : ℕ) : Axiom (injectAx i)
  | surject (i : ℕ) : Axiom (surjectAx i)
  | coherence (i : ℕ) : Axiom (coherenceAx i)

def Theory : (lang Name).Theory := {φ | Axiom φ}

variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E)
variable (H : WeakBoffa.Ascending E)

theorem ambient {φ : Fml Empty 0} (ha : Ambient φ) :
    φ.eval (R K) Empty.elim Fin.elim0 := by
  cases ha with
  | empty => exact (eval_emptySentence _).2 ⟨K.zero,fun x hx => K.zero_spec x (h_zero K ▸ hx)⟩
  | pair => exact eval_pairingSentence.2 (r_pair K)
  | union => exact eval_unionSentence.2 (r_union K)
  | power => exact (eval_powerSetSentence _).2 (r_power K)
  | infinity => exact ExactZF.eval_infinitySentence.2 (r_infinity K)
  | foundation => exact eval_foundationSentence.2 (r_foundation K)
  | separation n φ =>
    apply (eval_closeAll _).2
    intro v
    let p : Fin n → M := fun i => v i.castSucc
    let a := v (Fin.last n)
    have he : Fin.snoc p a = v := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [p,a]
    rw [← he]
    exact (eval_separationOpen φ p a).2 (r_sep K n φ a p)
  | replacement n φ =>
    apply (eval_closeAll _).2
    intro v
    let p : Fin n → M := fun i => v i.castSucc
    let a := v (Fin.last n)
    have he : Fin.snoc p a = v := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [p,a]
    rw [← he]
    intro hh
    exact (ExactZF.eval_localConclusion φ p a).2 (r_rep K φ p a ((ExactZF.eval_localFunctional φ p a).1 hh))

noncomputable def names : Name → M
  | .tier i => RealEmpty.P K (H.B 0) i
  | .emptyCode i => RealEmpty.e K i

theorem realized (σ : A 0) (hσ : Axiom σ) :
    letI := ExactFO.structureOn (R K) (names K H) (singleF K H)
    M ⊨ σ := by
  letI := ExactFO.structureOn (R K) (names K H) (singleF K H)
  have hrel : rel (C := Name) M = R K := rfl
  have hname : name M = names K H := rfl
  have hf : shift (C := Name) M = singleF K H := rfl
  cases hσ with
  | ambient ha => exact (eval_pure _).2 (ambient K ha)
  | ext =>
    simpa [sentence_eval,extAx,nonemptyFO,hrel,Fin.snoc] using r_ext K
  | empty i =>
    simpa [sentence_eval,emptyAx,nonemptyFO,e,hrel,hname,names,Fin.snoc] using e_empty K i
  | marker i =>
    simp [sentence_eval,markerAx,e,P,hrel,hname,names]
    exact (tier K _ _ _).2 (Or.inr rfl)
  | distinct i j hij =>
    simp [sentence_eval,distinctAx,e,hname,names]
    exact fun he => (Nat.ne_of_lt hij) (e_inj K he)
  | power i =>
    simpa [sentence_eval,powerAx,nonemptyFO,subFO,e,P,hrel,hname,names,Fin.snoc] using tier K (H.B 0) i
  | disjoint i j hij =>
    simpa [sentence_eval,disjointAx,P,hrel,hname,names,Fin.snoc] using disjoint K (H.B 0) i j hij
  | range i =>
    simp [sentence_eval,rangeAx,P,hrel,hname,names,hf,Fin.snoc]
    intro x hx
    rw [singleF_step K H i ⟨x,hx⟩]
    exact (steps K H i ⟨x,hx⟩).property
  | inject i =>
    simp [sentence_eval,injectAx,P,hrel,hname,names,hf,Fin.snoc]
    intro x y hx hy he
    rw [singleF_step K H i ⟨x,hx⟩,singleF_step K H i ⟨y,hy⟩] at he
    exact congrArg Subtype.val ((steps K H i).injective (Subtype.ext he))
  | surject i =>
    simp [sentence_eval,surjectAx,P,hrel,hname,names,hf,Fin.snoc]
    intro y hy
    obtain ⟨x,hx⟩ := (steps K H i).surjective ⟨y,hy⟩
    exact ⟨x.val,x.property,(singleF_step K H i x).trans (congrArg Subtype.val hx)⟩
  | coherence i =>
    simpa [sentence_eval,coherenceAx,P,hrel,hname,names,hf,Fin.snoc] using coherence K H i

theorem boffa_to_hierarchy (cmp : Fml Empty 2) (hb : (ExactFO.Source.BoffaZF cmp).IsSatisfiable) :
    RealEmpty.Exact.Theory.IsSatisfiable := by
  obtain ⟨M,hne,E,hZF,hp,j,hj,hshift⟩ := ExactFO.Source.model_to_semantics cmp hb
  letI := hne
  obtain ⟨K⟩ := kit_of_ZF hZF
  obtain ⟨κ,a,p,ha,hκ,hp',hjκ⟩ := hshift
  obtain ⟨g,hg⟩ := ((hjκ.2 (j a)).1 ((hj _ _).2 ha)).1
  let B : ℕ → M := fun n => match n with
    | 0 => a
    | n+1 => WeakBoffa.tower K.power p n
  have hB (n : ℕ) : IsPowerSet E (B (n+1)) (B n) := by
    cases n with
    | zero => exact hp'
    | succ n => exact WeakBoffa.tower_power K.power p n
  let seed : InternalBijection E (j (B 0)) (B 1) := codedToInternal hp K.ext hg
  let H := WeakBoffa.ascending K.ext K.sep j hj B hB seed
  letI := ExactFO.structureOn (R K) (names K H) (singleF K H)
  haveI : M ⊨ RealEmpty.Exact.Theory := ⟨fun σ hσ => realized K H σ hσ⟩
  exact FirstOrder.Language.Theory.Model.isSatisfiable M


section Interpretation
variable [(lang Name).Structure M]
local notation "Q" => rel (C := Name) M
local notation "B" => (fun i => name M (Name.tier i))
local notation "d" => (fun i => name M (Name.emptyCode i))
local notation "F" => shift (C := Name) M

theorem interpret_model (hh : ∀ σ, Axiom σ → M ⊨ σ) :
    NFModel (fun x y : {x // Q x (B 0)} => Q x.val (F y.val)) := by
  have hempty (i : ℕ) : ∀ x, ¬ Q x (d i) := by
    simpa [sentence_eval,emptyAx,nonemptyFO,e,Fin.snoc] using hh _ (.empty i)
  have hpow (i : ℕ) : ∀ y, Q y (B (i+1)) ↔
      ((∃ x, Q x y) ∧ ∀ x, Q x y → Q x (B i)) ∨ y = d i := by
    simpa [sentence_eval,powerAx,nonemptyFO,subFO,e,P,Fin.snoc] using hh _ (.power i)
  have hext : ∀ a b, ((∃ x, Q x a) ∧ ∀ x, Q x a ↔ Q x b) → a = b := by
    simpa [sentence_eval,extAx,nonemptyFO,Fin.snoc] using hh _ .ext
  have hrange (i : ℕ) : ∀ x, Q x (B i) → Q (F x) (B (i+1)) := by
    simpa [sentence_eval,rangeAx,P,Fin.snoc] using hh _ (.range i)
  have hinj (i : ℕ) : ∀ x y, (Q x (B i) ∧ Q y (B i)) ∧ F x = F y → x = y := by
    simpa [sentence_eval,injectAx,P,Fin.snoc] using hh _ (.inject i)
  have hsurj (i : ℕ) : ∀ y, Q y (B (i+1)) → ∃ x, Q x (B i) ∧ F x = y := by
    simpa [sentence_eval,surjectAx,P,Fin.snoc] using hh _ (.surject i)
  have hcoh (i : ℕ) : ∀ y, Q y (B (i+1)) → ∀ u, Q u (F y) ↔ ∃ x, Q x y ∧ F x = u := by
    simpa [sentence_eval,coherenceAx,P,Fin.snoc] using hh _ (.coherence i)
  have hsep : PureSeparation Q := by
    intro n φ a p
    have ht := (eval_pure (separationSentence φ)).1 (hh _ (.ambient (.separation n φ)))
    exact (eval_separationOpen φ p a).1 ((eval_closeAll _).1 ht (Fin.snoc p a))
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

theorem shift_tier (hh : ∀ σ, Axiom σ → M ⊨ σ) (i : ℕ) :
    F (B i) = B (i+1) := by
  have hm (n : ℕ) : Q (d n) (B (n+1)) := by
    simpa [sentence_eval,markerAx,e,P] using hh _ (.marker n)
  have hpow (n : ℕ) : ∀ y, Q y (B (n+1)) ↔
      ((∃ x, Q x y) ∧ ∀ x, Q x y → Q x (B n)) ∨ y = d n := by
    simpa [sentence_eval,powerAx,nonemptyFO,subFO,e,P,Fin.snoc] using hh _ (.power n)
  have hext : ∀ a b, ((∃ x, Q x a) ∧ ∀ x, Q x a ↔ Q x b) → a = b := by
    simpa [sentence_eval,extAx,nonemptyFO,Fin.snoc] using hh _ .ext
  have hrange : ∀ x, Q x (B i) → Q (F x) (B (i+1)) := by
    simpa [sentence_eval,rangeAx,P,Fin.snoc] using hh _ (.range i)
  have hsurj : ∀ y, Q y (B (i+1)) → ∃ x, Q x (B i) ∧ F x = y := by
    simpa [sentence_eval,surjectAx,P,Fin.snoc] using hh _ (.surject i)
  have hcoh : ∀ y, Q y (B (i+1)) → ∀ u, Q u (F y) ↔ ∃ x, Q x y ∧ F x = u := by
    simpa [sentence_eval,coherenceAx,P,Fin.snoc] using hh _ (.coherence i)
  obtain ⟨x,hx,he⟩ := hsurj (d i) (hm i)
  have hself := (hpow i (B i)).2 (Or.inl ⟨⟨x,hx⟩,fun _ h => h⟩)
  apply hext
  exact ⟨⟨F x,(hcoh _ hself _).2 ⟨x,hx,rfl⟩⟩,fun u =>
    (hcoh _ hself u).trans ⟨fun ⟨v,hv,he⟩ => he ▸ hrange v hv,hsurj u⟩⟩

theorem shift_empty (hh : ∀ σ, Axiom σ → M ⊨ σ) (i : ℕ) :
    F (d i) = d (i+1) := by
  have hm : Q (d i) (B (i+1)) := by
    simpa [sentence_eval,markerAx,e,P] using hh _ (.marker i)
  have he : ∀ x, ¬ Q x (d i) := by
    simpa [sentence_eval,emptyAx,nonemptyFO,e,Fin.snoc] using hh _ (.empty i)
  have hr : ∀ x, Q x (B (i+1)) → Q (F x) (B (i+2)) := by
    simpa [sentence_eval,rangeAx,P,Fin.snoc] using hh _ (.range (i+1))
  have hc : ∀ y, Q y (B (i+1)) → ∀ u, Q u (F y) ↔ ∃ x, Q x y ∧ F x = u := by
    simpa [sentence_eval,coherenceAx,P,Fin.snoc] using hh _ (.coherence i)
  have hp : ∀ y, Q y (B (i+2)) ↔
      ((∃ x, Q x y) ∧ ∀ x, Q x y → Q x (B (i+1))) ∨ y = d (i+1) := by
    simpa [sentence_eval,powerAx,nonemptyFO,subFO,e,P,Fin.snoc] using hh _ (.power (i+1))
  rcases (hp _).1 (hr _ hm) with ⟨⟨x,hx⟩,_⟩|hf
  · obtain ⟨z,hz,_⟩ := (hc _ hm _).1 hx
    exact False.elim (he z hz)
  · exact hf

theorem interpreted_empty (hh : ∀ σ, Axiom σ → M ⊨ σ) :
    ∃! y : {x // Q x (B 0)}, ∀ x : {x // Q x (B 0)}, ¬ Q x.val (F y.val) := by
  have hm : Q (d 0) (B 1) := by
    simpa [sentence_eval,markerAx,e,P] using hh _ (.marker 0)
  have hempty : ∀ x, ¬ Q x (d 0) := by
    simpa [sentence_eval,emptyAx,nonemptyFO,e,Fin.snoc] using hh _ (.empty 0)
  have hsurj : ∀ y, Q y (B 1) → ∃ x, Q x (B 0) ∧ F x = y := by
    simpa [sentence_eval,surjectAx,P,Fin.snoc] using hh _ (.surject 0)
  obtain ⟨x,hx,he⟩ := hsurj (d 0) hm
  let y : {x // Q x (B 0)} := ⟨x,hx⟩
  have hy (z : {x // Q x (B 0)}) : ¬ Q z.val (F y.val) := fun h => hempty _ (he ▸ h)
  refine ⟨y,hy,fun z hz => ?_⟩
  exact (interpret_model hh).extensionality z y (fun u => iff_of_false (hz u) (hy u))

theorem hierarchy_to_NF (h : RealEmpty.Exact.Theory.IsSatisfiable) : WeakBoffa.NFTheory.IsSatisfiable := by
  obtain ⟨M⟩ := h
  exact WeakBoffa.nf_satisfiable (interpret_model (M := M)
    (fun σ hσ => FirstOrder.Language.Theory.realize_sentence_of_mem RealEmpty.Exact.Theory hσ))

end Interpretation

theorem final (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    RealEmpty.Exact.Theory.IsSatisfiable ∧ WeakBoffa.NFTheory.IsSatisfiable :=
  ⟨boffa_to_hierarchy Marked.Rank.rankCmp hb,
    hierarchy_to_NF (boffa_to_hierarchy Marked.Rank.rankCmp hb)⟩

end StrictHomogeneity.RealEmpty.Exact

#print axioms StrictHomogeneity.RealEmpty.Exact.boffa_to_hierarchy
#print axioms StrictHomogeneity.RealEmpty.Exact.interpret_model
#print axioms StrictHomogeneity.RealEmpty.Exact.final


#print axioms StrictHomogeneity.RealEmpty.Exact.shift_tier
#print axioms StrictHomogeneity.RealEmpty.Exact.interpreted_empty

#print axioms StrictHomogeneity.RealEmpty.Exact.shift_empty
