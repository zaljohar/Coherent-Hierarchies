import StrictHomogeneity.InternalSaturation

namespace StrictHomogeneity.InternalModelTheory
namespace SFml
variable {I : Type} {s : I → I}

def depth : {n : ℕ} → {ρ : Fin n → I} → SFml s ρ → ℕ
  | _,_,.bot => 0
  | _,_,.eq .. => 0
  | _,_,.mem .. => 0
  | _,_,.imp p q => max (depth p) (depth q) + 1
  | _,_,.all _ p => depth p + 1

abbrev BoundedDepth {n : ℕ} (ρ : Fin n → I) (d : ℕ) :=
  {p : SFml s ρ // p.depth ≤ d}

abbrev EqAtom {n : ℕ} (ρ : Fin n → I) := {ij : Fin n × Fin n // ρ ij.1 = ρ ij.2}
abbrev MemAtom {n : ℕ} (ρ : Fin n → I) := {ij : Fin n × Fin n // ρ ij.2 = s (ρ ij.1)}

/-- Each finite-depth typed language with a countable index type is countable. -/
theorem boundedDepth_countable [Countable I] (d : ℕ) :
    ∀ (n : ℕ) (ρ : Fin n → I), Countable (BoundedDepth (s := s) ρ d) := by
  classical
  induction d with
  | zero =>
    intro n ρ
    let f : Unit ⊕ (EqAtom ρ ⊕ MemAtom (s := s) ρ) → BoundedDepth (s := s) ρ 0
      | .inl _ => ⟨.bot,by simp [depth]⟩
      | .inr (.inl ij) => ⟨.eq ij.val.1 ij.val.2 ij.property,by simp [depth]⟩
      | .inr (.inr ij) => ⟨.mem ij.val.1 ij.val.2 ij.property,by simp [depth]⟩
    apply Function.Surjective.countable (f := f)
    rintro ⟨p,hp⟩
    cases p with
    | bot => exact ⟨.inl (),rfl⟩
    | eq i j h => exact ⟨.inr (.inl ⟨(i,j),h⟩),rfl⟩
    | mem i j h => exact ⟨.inr (.inr ⟨(i,j),h⟩),rfl⟩
    | imp p q => simp [depth] at hp
    | all k p => simp [depth] at hp
  | succ d ih =>
    intro n ρ
    letI := ih n ρ
    letI (k : I) := ih (n+1) (Fin.snoc ρ k)
    let A := BoundedDepth (s := s) ρ d
    let Q := Σ k : I, BoundedDepth (s := s) (Fin.snoc ρ k) d
    let f : A ⊕ ((A × A) ⊕ Q) → BoundedDepth (s := s) ρ (d+1)
      | .inl p => ⟨p.val,Nat.le_succ_of_le p.property⟩
      | .inr (.inl pq) => ⟨.imp pq.1.val pq.2.val,by
         simp only [depth]; exact Nat.succ_le_succ (max_le pq.1.property pq.2.property)⟩
      | .inr (.inr kq) => ⟨.all kq.1 kq.2.val,by
         simp only [depth]; exact Nat.succ_le_succ kq.2.property⟩
    apply Function.Surjective.countable (f := f)
    rintro ⟨p,hp⟩
    cases p with
    | bot => exact ⟨.inl ⟨.bot,by simp [depth]⟩,rfl⟩
    | eq i j h => exact ⟨.inl ⟨.eq i j h,by simp [depth]⟩,rfl⟩
    | mem i j h => exact ⟨.inl ⟨.mem i j h,by simp [depth]⟩,rfl⟩
    | imp p q =>
      have h : max p.depth q.depth ≤ d := Nat.le_of_succ_le_succ hp
      exact ⟨.inr (.inl (⟨p,(le_max_left _ _).trans h⟩,⟨q,(le_max_right _ _).trans h⟩)),rfl⟩
    | all k p => exact ⟨.inr (.inr ⟨k,⟨p,Nat.le_of_succ_le_succ hp⟩⟩),rfl⟩

instance sfml_countable [Countable I] {n : ℕ} (ρ : Fin n → I) : Countable (SFml s ρ) := by
  letI (d : ℕ) := boundedDepth_countable (s := s) d n ρ
  exact Function.Surjective.countable (f := fun p : Σ d : ℕ, BoundedDepth (s := s) ρ d => p.2.val)
    (fun p => ⟨⟨p.depth,p,le_rfl⟩,rfl⟩)

end SFml

/-- Each external successor component is countable, even when the internal
natural number set of the ambient structure is uncountable. -/
theorem component_countable {I : Type} (s : I → I) (hs : Function.Injective s) (a : I) :
    Countable {i : I // Same s a i} := by
  classical
  let forward (n : ℕ) : I := s^[n] a
  let backward (n : ℕ) : I := if h : ∃ i, s^[n] i = a then Classical.choose h else a
  have h : ∀ i : {i : I // Same s a i}, ∃ p : ℕ ⊕ ℕ,
      Sum.elim forward backward p = i.val := by
    intro i
    rcases i.property with ⟨n,hn⟩|⟨n,hn⟩
    · exact ⟨.inl n,hn⟩
    · let h : ∃ j, s^[n] j = a := ⟨i.val,hn⟩
      refine ⟨.inr n,?_⟩
      change backward n = i.val
      rw [show backward n = Classical.choose h by simp [backward,h]]
      exact (hs.iterate n) ((Classical.choose_spec h).trans hn.symm)
  let f : (ℕ ⊕ ℕ) → I := Sum.elim forward backward
  have hc : Set.Countable (Set.range f) := Set.countable_range f
  have hsub : {i : I | Same s a i} ⊆ Set.range f := fun i hi => h ⟨i,hi⟩
  exact (hc.mono hsub).to_subtype

end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.SFml.sfml_countable
#print axioms StrictHomogeneity.InternalModelTheory.component_countable
