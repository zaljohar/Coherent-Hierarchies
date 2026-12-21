import StrictHomogeneity.InternalCountableExtension
import Mathlib.Data.Nat.Pairing

namespace StrictHomogeneity.InternalModelTheory

/-- A countable family of stage-dependent requirements, along an extension
preorder. Requests may refer to all objects of the stage at which they arise. -/
structure CoveringProblem (A : Type*) [Preorder A] where
  Request : A → Type
  enumerate : ∀ a, ℕ → Option (Request a)
  exhaustive : ∀ a (r : Request a), ∃ k, enumerate a k = some r
  Done : ∀ a, Request a → A → Prop
  extension : ∀ a b, a ≤ b → ∀ r : Request a, ∃ c, b ≤ c ∧ Done a r c
  persists : ∀ a r b c, b ≤ c → Done a r b → Done a r c

namespace CoveringProblem
variable {A : Type*} [Preorder A] (P : CoveringProblem A)

/-- The actual finite history, not a postulated covered chain. -/
structure History (n : ℕ) where
  state : Fin (n+1) → A
  monotone : Monotone state

noncomputable def advance {n : ℕ} (h : History (A := A) n) : History (A := A) (n+1) := by
  classical
  let i : Fin (n+1) := ⟨(Nat.unpair n).1, Nat.lt_succ_of_le (Nat.unpair_left_le n)⟩
  let b := h.state (Fin.last n)
  let a := h.state i
  have hab : a ≤ b := h.monotone (Fin.le_last i)
  let c := match P.enumerate a (Nat.unpair n).2 with
    | none => b
    | some r => Classical.choose (P.extension a b hab r)
  have hbc : b ≤ c := by
    dsimp [c]
    split
    · exact le_rfl
    · exact (Classical.choose_spec (P.extension a b hab _)).1
  refine ⟨Fin.snoc h.state c, ?_⟩
  intro j k
  revert j
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro _; simp
    · intro _; simpa using (h.monotone (Fin.le_last j')).trans hbc
  · intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro hjk
      simp [Fin.le_iff_val_le_val] at hjk
      omega
    · intro hjk
      have h' : j' ≤ k' := by simpa using hjk
      simpa using h.monotone h'

@[simp] theorem advance_old {n} (h : History (A := A) n) (i : Fin (n+1)) :
    (P.advance h).state i.castSucc = h.state i := by
  simp [advance]

theorem advance_done {n} (h : History (A := A) n)
    (r : P.Request (h.state ⟨(Nat.unpair n).1, Nat.lt_succ_of_le (Nat.unpair_left_le n)⟩))
    (hr : P.enumerate _ (Nat.unpair n).2 = some r) :
    P.Done _ r ((P.advance h).state (Fin.last (n+1))) := by
  unfold advance
  simp only [Fin.snoc_last]
  simp only [hr]
  exact (Classical.choose_spec (P.extension _ _ (h.monotone (Fin.le_last _)) r)).2

noncomputable def history (a : A) : (n : ℕ) → History (A := A) n
  | 0 => ⟨fun _ => a,fun _ _ _ => le_rfl⟩
  | n+1 => P.advance (history a n)

noncomputable def chain (a : A) (n : ℕ) : A :=
  (P.history a n).state (Fin.last n)

theorem history_agrees (a : A) (n : ℕ) (i : Fin (n+1)) :
    (P.history a n).state i = P.chain a i.val := by
  induction n with
  | zero =>
    have hi : i = Fin.last 0 := by apply Fin.ext; have := i.isLt; simp at *
    subst i
    rfl
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rfl
    · change (P.advance (P.history a n)).state j.castSucc = _
      rw [advance_old]
      exact ih j

theorem chain_mono (a : A) : Monotone (P.chain a) := by
  intro i j hij
  let ri : Fin (j+1) := ⟨i,Nat.lt_succ_of_le hij⟩
  have h := (P.history a j).monotone (Fin.le_last ri)
  rw [history_agrees,history_agrees] at h
  exact h

@[simp] theorem chain_zero (a : A) : P.chain a 0 = a := rfl

/-- Every request arising at any stage is fulfilled by a later stage,
with explicit diagonal scheduling of all stage/enumeration pairs. -/
theorem chain_covers (a : A) (i : ℕ) (r : P.Request (P.chain a i)) :
    ∃ j, i ≤ j ∧ P.Done _ r (P.chain a j) := by
  obtain ⟨k,hk⟩ := P.exhaustive _ r
  let n := Nat.pair i k
  have hn : Nat.unpair n = (i,k) := Nat.unpair_pair _ _
  let idx : Fin (n+1) := ⟨(Nat.unpair n).1,Nat.lt_succ_of_le (Nat.unpair_left_le n)⟩
  have he : (P.history a n).state idx = P.chain a i := by
    rw [history_agrees]
    simp [idx,hn]
  have move {b c : A} (eq : b = c) (r : P.Request c) (k : ℕ) (z : A) :
      (P.enumerate b k = some (eq.symm ▸ r) ↔ P.enumerate c k = some r) ∧
      (P.Done b (eq.symm ▸ r) z ↔ P.Done c r z) := by
    cases eq
    exact ⟨Iff.rfl,Iff.rfl⟩
  let r' : P.Request ((P.history a n).state idx) := he.symm ▸ r
  have hr' : P.enumerate ((P.history a n).state idx) (Nat.unpair n).2 = some r' := by
    rw [show (Nat.unpair n).2 = k from congrArg Prod.snd hn]
    exact (move he r k (P.chain a (n+1))).1.mpr hk
  have hd := P.advance_done (P.history a n) r' hr'
  refine ⟨n+1, (Nat.left_le_pair i k).trans (Nat.le_succ _),?_⟩
  change P.Done _ r (P.chain a (n+1))
  change P.Done ((P.history a n).state idx) r' (P.chain a (n+1)) at hd
  exact (move he r k (P.chain a (n+1))).2.mp hd

end CoveringProblem
end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.CoveringProblem.chain_covers
