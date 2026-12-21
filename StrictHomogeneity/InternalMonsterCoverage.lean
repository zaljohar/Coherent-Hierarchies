import StrictHomogeneity.InternalMonsterChain

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language Function Cardinal
variable {I M : Type} {s : I → I} (hs : Injective s)
variable {R : M → M → Prop} {B : I → M}
variable {A : Language.{0,0}} [A.Structure M] [Nonempty M]

namespace MonsterState
variable {hs}

/-- One-point forward and backward moves on complete finite tuples. -/
structure MoveLaws where
  forward : ∀ (c : Components s hs) (q : ComponentTuple s hs R B c)
    (k : Component s hs c) (x : M), R x (B k.val) →
    ∃ y, R y (B (s k.val)) ∧
      ∀ φ : SFml (nextComp s hs c) (Fin.snoc q.ρ k),
        SFml.sat R (fun j => B j.val) φ (Fin.snoc q.v x) ↔
          SFml.sat R (fun j => B (s j.val)) φ (Fin.snoc q.w y)
  backward : ∀ (c : Components s hs) (q : ComponentTuple s hs R B c)
    (k : Component s hs c) (y : M), R y (B (s k.val)) →
    ∃ x, R x (B k.val) ∧
      ∀ φ : SFml (nextComp s hs c) (Fin.snoc q.ρ k),
        SFml.sat R (fun j => B j.val) φ (Fin.snoc q.v x) ↔
          SFml.sat R (fun j => B (s j.val)) φ (Fin.snoc q.w y)

/-- The move laws are actual consequences of countable saturation and the
countability of successor components, including nonstandard components. -/
theorem moveLaws_of_saturation [L.Structure M] (r : Fml M 2)
    (hsat : CountablySaturated L M) :
    MoveLaws (s := s) (hs := hs) (R := recRel r id) (B := B) := by
  constructor
  · intro c q k x hx
    exact SFml.saturated_recoded_tuple hsat r (fun j => B j.val) (fun j => B (s j.val))
      q.v q.w q.elementary k x hx
  · intro c q k y hy
    obtain ⟨x,hx,he⟩ := SFml.saturated_recoded_tuple hsat r (fun j => B (s j.val)) (fun j => B j.val)
      q.w q.v (fun φ => (q.elementary φ).symm) k y hy
    exact ⟨x,hx,fun φ => (he φ).symm⟩

variable (moves : MoveLaws (s := s) (hs := hs) (R := R) (B := B))
variable (iv : I ↪ M) (hA : A.card ≤ ℵ₀)

include moves hA in
theorem extend_request (t u : State (A := A) (R := R) (B := B) hs) (h : t ≤ u)
    (r : Request iv t) : ∃ v, u ≤ v ∧ done iv t r v := by
  let i := r.1.val
  let c := componentOf s hs i
  let k : Component s hs c := ⟨i,rfl⟩
  let q := u.tuples c
  rcases r with ⟨i',r⟩
  cases r with
  | inl x =>
    obtain ⟨y,hy,he⟩ := moves.forward c q k x.val x.property.2
    obtain ⟨v,hu,hv⟩ := add_pair hA u i x.val y x.property.2 hy he
    exact ⟨v,hu,y,hv⟩
  | inr y =>
    obtain ⟨x,hx,he⟩ := moves.backward c q k y.val y.property.2
    obtain ⟨v,hu,hv⟩ := add_pair hA u i x y.val hx y.property.2 he
    exact ⟨v,hu,x,hv⟩

/-- Enumerate even empty request types by allowing "no request". -/
noncomputable def enum (t : State (A := A) (R := R) (B := B) hs) :
    ℕ → Option (Request iv t) :=
  Classical.choose (countable_iff_exists_surjective.1 (inferInstance : Countable (Option (Request iv t))))

theorem enum_exhaustive (t : State (A := A) (R := R) (B := B) hs) (r : Request iv t) :
    ∃ n, enum iv t n = some r :=
  Classical.choose_spec (countable_iff_exists_surjective.1 (inferInstance : Countable (Option (Request iv t)))) (some r)

noncomputable def problem : CoveringProblem (State (A := A) (R := R) (B := B) hs) where
  Request := Request iv
  enumerate := enum iv
  exhaustive := enum_exhaustive iv
  Done := done iv
  extension := extend_request moves iv hA
  persists := by
    intro t r u v h hr
    rcases r with ⟨i,r⟩
    cases r with
    | inl x => obtain ⟨y,hy⟩ := hr; exact ⟨y,h.2 _ _ _ hy⟩
    | inr y => obtain ⟨x,hx⟩ := hr; exact ⟨x,h.2 _ _ _ hx⟩

/-- Empty component maps come from genuine finite-window ambiguity. -/
theorem closed_component (hacyc : ∀ i, Injective (fun n : ℕ => s^[n] i))
    (hamb : ∀ i (φ : TypedFml (Fin.elim0 : Fin 0 → ℕ)),
      TypedFml.sat R (fun n => B (s^[n] i)) φ Fin.elim0 ↔
        TypedFml.sat R (fun n => B (s (s^[n] i))) φ Fin.elim0)
    (c : Components s hs) (φ : SFml (nextComp s hs c) (Fin.elim0 : Fin 0 → Component s hs c)) :
    SFml.sat R (fun j => B j.val) φ Fin.elim0 ↔
      SFml.sat R (fun j => B (s j.val)) φ Fin.elim0 := by
  classical
  let b : Component s hs c := ⟨c.out,Quotient.out_eq c⟩
  have hacyc' : ∀ i : Component s hs c, Injective (fun n : ℕ => (nextComp s hs c)^[n] i) := by
    intro i m n he
    have hv := congrArg Subtype.val he
    rw [nextComp_iterate,nextComp_iterate] at hv
    exact hacyc i.val hv
  apply SFml.component_closed (nextComp_injective s hs c) hacyc' b R _ _ φ
    (fun k _ => nextComp_same s hs c b k)
  intro i hi q
  simpa only [nextComp_iterate] using hamb i.val q


/-- Initial state in any countable elementary hull. All maps start empty. -/
noncomputable def initial (hacyc : ∀ i, Injective (fun n : ℕ => s^[n] i))
    (hamb : ∀ i (φ : TypedFml (Fin.elim0 : Fin 0 → ℕ)),
      TypedFml.sat R (fun n => B (s^[n] i)) φ Fin.elim0 ↔
        TypedFml.sat R (fun n => B (s (s^[n] i))) φ Fin.elim0)
    (H : A.ElementarySubstructure M) (hH : Countable H) : State (A := A) (R := R) (B := B) hs :=
  ⟨H,hH,fun c => ComponentTuple.empty (closed_component hacyc hamb c),fun c i => i.elim0⟩

end MonsterState
end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.MonsterState.moveLaws_of_saturation
#print axioms StrictHomogeneity.InternalModelTheory.MonsterState.problem
#print axioms StrictHomogeneity.InternalModelTheory.MonsterState.initial
