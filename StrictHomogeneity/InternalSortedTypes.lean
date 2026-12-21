import StrictHomogeneity.InternalTypeRealization

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language ExactFO

/-- Finitary typed formulas over an arbitrary successor component.
The labels are not required to be standard natural numbers. -/
inductive SFml {I : Type} (s : I → I) : {n : ℕ} → (Fin n → I) → Type where
  | bot : SFml s ρ
  | eq (i j : Fin n) (h : ρ i = ρ j) : SFml s ρ
  | mem (i j : Fin n) (h : ρ j = s (ρ i)) : SFml s ρ
  | imp : SFml s ρ → SFml s ρ → SFml s ρ
  | all (k : I) : SFml s (Fin.snoc ρ k) → SFml s ρ

namespace SFml
variable {I : Type} {s : I → I} {M : Type}
def sat (E : M → M → Prop) (B : I → M) :
    {n : ℕ} → {ρ : Fin n → I} → SFml s ρ → (Fin n → M) → Prop
  | _,_,.bot,_ => False
  | _,_,.eq i j _,v => v i = v j
  | _,_,.mem i j _,v => E (v i) (v j)
  | _,_,.imp p q,v => sat E B p v → sat E B q v
  | _,_,.all k p,v => ∀ x, E x (B k) → sat E B p (Fin.snoc v x)

def neg {n} {ρ : Fin n → I} (p : SFml s ρ) := SFml.imp p .bot
def conj {n} {ρ : Fin n → I} (p q : SFml s ρ) := neg (.imp p (neg q))
def ex {n} {ρ : Fin n → I} (k : I) (p : SFml s (Fin.snoc ρ k)) := neg (.all k (neg p))

@[simp] theorem sat_neg {n} {ρ : Fin n → I} (p : SFml s ρ) (E : M → M → Prop) (B : I → M) (v : Fin n → M) :
    sat E B (neg p) v ↔ ¬ sat E B p v := Iff.rfl
@[simp] theorem sat_conj {n} {ρ : Fin n → I} (p q : SFml s ρ) (E : M → M → Prop) (B : I → M) (v : Fin n → M) :
    sat E B (conj p q) v ↔ sat E B p v ∧ sat E B q v := by
  classical
  simp [conj,neg,sat]
@[simp] theorem sat_ex {n} {ρ : Fin n → I} (k : I) (p : SFml s (Fin.snoc ρ k)) (E : M → M → Prop) (B : I → M) (v : Fin n → M) :
    sat E B (ex k p) v ↔ ∃ x, E x (B k) ∧ sat E B p (Fin.snoc v x) := by
  classical
  simp [ex,neg,sat]

abbrev L := ExactFO.lang Empty

def compile (B : I → M) : {n : ℕ} → {ρ : Fin n → I} → SFml s ρ → L.BoundedFormula M n
  | _,_,.bot => .falsum
  | _,_,.eq i j _ => .equal (.var (.inr i)) (.var (.inr j))
  | _,_,.mem i j _ => .rel RelationSymbol.membership ![.var (.inr i),.var (.inr j)]
  | _,_,.imp p q => .imp (compile B p) (compile B q)
  | n,_,.all k p => .all (.imp
    (.rel RelationSymbol.membership ![.var (.inr (Fin.last n)),.var (.inl (B k))]) (compile B p))

theorem compile_eval {N : Type} [L.Structure N] (B : I → M) (f : M → N)
    {n : ℕ} {ρ : Fin n → I} (φ : SFml s ρ) (v : Fin n → N) :
    (compile B φ).Realize f v ↔ sat (ExactFO.rel (C := Empty) N) (f ∘ B) φ v := by
  induction φ with
  | bot => rfl
  | eq => rfl
  | @mem n ρ i j h =>
    change Structure.RelMap (L := L) (M := N) RelationSymbol.membership _ ↔ _
    have he : (fun z : Fin 2 => (![.var (.inr i),.var (.inr j)] z : L.Term (M ⊕ Fin n)).realize
       (Sum.elim f v)) = ![v i,v j] := by funext z; fin_cases z <;> rfl
    rw [he]; rfl
  | imp p q hp hq => exact imp_congr (hp v) (hq v)
  | @all n ρ k p hp =>
    simp only [compile,BoundedFormula.Realize,sat]
    apply forall_congr'
    intro x
    apply imp_congr _ (hp (Fin.snoc v x))
    change Structure.RelMap (L := L) (M := N) RelationSymbol.membership _ ↔ _
    have he : (fun z : Fin 2 => (![.var (.inr (Fin.last n)),.var (.inl (B k))] z :
        L.Term (M ⊕ Fin (n+1))).realize (Sum.elim f (Fin.snoc v x))) = ![x,f (B k)] := by
      funext z; fin_cases z <;> simp [Term.realize]
    rw [he]; rfl

/-- A finite conjunction of a finite set of formulas, realized precisely
when each member is realized. -/
theorem finite_conj {n} {ρ : Fin n → I} (t : Finset (SFml s ρ)) :
    ∃ p : SFml s ρ, ∀ (E : M → M → Prop) (B : I → M) (v : Fin n → M),
       sat E B p v ↔ ∀ q ∈ t, sat E B q v := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨neg .bot,by simp [sat]⟩
  | @insert q t hq ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨conj q p,by simp [hp]⟩

/-- Preservation of the complete typed type is sufficient to extend a finite
tuple by one element in an elementary extension of the ambient structure.
This works for arbitrary (including nonstandard) sort labels. -/
theorem extend_tuple [L.Structure M] [Nonempty M]
    (B C : I → M) {n : ℕ} {ρ : Fin n → I} (v w : Fin n → M)
    (h : ∀ φ : SFml s ρ, sat (ExactFO.rel (C := Empty) M) B φ v ↔
      sat (ExactFO.rel (C := Empty) M) C φ w)
    (k : I) (x : M) (hx : ExactFO.rel (C := Empty) M x (B k)) :
    ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N) (y : N),
      ExactFO.rel (C := Empty) N y (e (C k)) ∧
      ∀ φ : SFml s (Fin.snoc ρ k),
      sat (ExactFO.rel (C := Empty) M) B φ (Fin.snoc v x) ↔
      sat (ExactFO.rel (C := Empty) N) (e ∘ C) φ (Fin.snoc (e ∘ w) y) := by
  classical
  let E := ExactFO.rel (C := Empty) M
  let T := {φ : SFml s (Fin.snoc ρ k) // sat E B φ (Fin.snoc v x)}
  let f : M ⊕ Fin (n+1) → M ⊕ Unit :=
    Sum.elim Sum.inl (Fin.lastCases (.inr ()) (fun i => .inl (w i)))
  let guard : L.Formula (M ⊕ Unit) :=
    .rel RelationSymbol.membership ![.var (.inl (.inr ())),.var (.inl (.inl (C k)))]
  let F : Option T → L.Formula (M ⊕ Unit) := fun i => match i with
    | none => guard
    | some p => ((compile C p.val).toFormula).relabel f
  have guard_eval {N : Type} [L.Structure N] (e : M → N) (y : N) :
      guard.Realize (Sum.elim e (fun _ => y)) ↔ ExactFO.rel (C := Empty) N y (e (C k)) := by
    change Structure.RelMap (L := L) (M := N) RelationSymbol.membership _ ↔ _
    have hh : (fun z : Fin 2 => (![.var (.inl (.inr ())),.var (.inl (.inl (C k)))] z : L.Term ((M ⊕ Unit) ⊕ Fin 0)).realize (Sum.elim (Sum.elim e (fun _ => y)) default)) = ![y,e (C k)] := by
      funext z; fin_cases z <;> rfl
    rw [hh]; rfl
  have formula_eval {N : Type} [L.Structure N] (e : M → N) (y : N) (p : T) :
      (F (some p)).Realize (Sum.elim e (fun _ => y)) ↔
        sat (ExactFO.rel (C := Empty) N) (e ∘ C) p.val (Fin.snoc (e ∘ w) y) := by
    change (((compile C p.val).toFormula).relabel f).Realize _ ↔ _
    rw [Formula.realize_relabel,BoundedFormula.realize_toFormula]
    have hl : ((Sum.elim e (fun _ : Unit => y) ∘ f) ∘ Sum.inl) = e := rfl
    have hr : ((Sum.elim e (fun _ : Unit => y) ∘ f) ∘ Sum.inr) = Fin.snoc (e ∘ w) y := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [f,Function.comp_def]
    rw [hl,hr]
    exact compile_eval C e p.val _
  have hfin (t : Finset (Option T)) : ∃ y : M,
      ∀ i ∈ t, (F i).Realize (Sum.elim id (fun _ => y)) := by
    let t' := (t.biUnion fun i => match i with | none => ∅ | some p => {p.val})
    obtain ⟨p,hp⟩ := finite_conj (M := M) t'
    have hps : sat E B p (Fin.snoc v x) := (hp E B _).2 (by
      intro q hq
      obtain ⟨i,hi,hiq⟩ := Finset.mem_biUnion.1 hq
      cases i with
      | none => simp at hiq
      | some r =>
        have he : q = r.val := Finset.mem_singleton.1 hiq
        exact he.symm ▸ r.property)
    have hex : sat E B (ex k p) v := (sat_ex k p E B v).2 ⟨x,hx,hps⟩
    obtain ⟨y,hy,hpy⟩ := (sat_ex k p E C w).1 ((h _).1 hex)
    refine ⟨y,fun i hi => ?_⟩
    cases i with
    | none => exact (guard_eval id y).2 hy
    | some r =>
      apply (formula_eval id y r).2
      have hq := (hp E C _).1 hpy r.val (Finset.mem_biUnion.2 ⟨some r,hi,Finset.mem_singleton_self _⟩)
      simpa using hq
  obtain ⟨N,hN,e,y,hy⟩ := InternalModelTheory.realize_type F hfin
  letI := hN
  refine ⟨N,hN,e,y,(guard_eval e y).1 (hy none),fun φ => ?_⟩
  constructor
  · intro hh
    exact (formula_eval e y ⟨φ,hh⟩).1 (hy (some ⟨φ,hh⟩))
  · intro hh
    by_contra hn
    have hneg := (sat_neg φ E B _).2 hn
    exact ((sat_neg φ _ _ _).1 ((formula_eval e y ⟨neg φ,hneg⟩).1
      (hy (some ⟨neg φ,hneg⟩)))) hh

end SFml
end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.SFml.extend_tuple
