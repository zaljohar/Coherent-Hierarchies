import StrictHomogeneity.InternalComponentTuples

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language Function Cardinal
variable {I M : Type} {s : I → I} (hs : Injective s)
variable {R : M → M → Prop} {B : I → M}
variable {A : Language.{0,0}} [A.Structure M]

/-- A countable elementary hull and complete finite partial tuples, one for
each successor component. No countability of the monster or of all its indices
is required. -/
structure MonsterState where
  hull : A.ElementarySubstructure M
  countable : Countable hull
  tuples : ∀ c : Components s hs, ComponentTuple s hs R B c
  within : ∀ c (j : Fin (tuples c).n), (tuples c).v j ∈ hull ∧ (tuples c).w j ∈ hull

namespace MonsterState
abbrev State := MonsterState (A := A) (R := R) (B := B) hs

variable {hs}
def graph (t : State (A := A) (R := R) (B := B) hs) (i : I) (x y : M) : Prop :=
  (t.tuples (componentOf s hs i)).has i x y

instance : Preorder (State (A := A) (R := R) (B := B) hs) where
  le t u := (∀ x, x ∈ t.hull → x ∈ u.hull) ∧ ∀ i x y, t.graph i x y → u.graph i x y
  le_refl _ := ⟨fun _ h => h,fun _ _ _ h => h⟩
  le_trans _ _ _ h h' := ⟨fun x hx => h'.1 x (h.1 x hx),fun i x y hxy => h'.2 i x y (h.2 i x y hxy)⟩

theorem graph_typed (t : State (A := A) (R := R) (B := B) hs) {i x y}
    (h : t.graph i x y) : R x (B i) ∧ R y (B (s i)) := ComponentTuple.has_typed _ h

theorem graph_within (t : State (A := A) (R := R) (B := B) hs) {i x y}
    (h : t.graph i x y) : x ∈ t.hull ∧ y ∈ t.hull := by
  obtain ⟨j,_,rfl,rfl⟩ := h
  exact t.within _ j

theorem graph_functional (t : State (A := A) (R := R) (B := B) hs) {i x y z}
    (h : t.graph i x y) (h' : t.graph i x z) : y = z :=
  ComponentTuple.has_functional _ h h'

theorem graph_injective (t : State (A := A) (R := R) (B := B) hs) {i x y z}
    (h : t.graph i x z) (h' : t.graph i y z) : x = y :=
  ComponentTuple.has_injective _ h h'

theorem graph_coherent (t : State (A := A) (R := R) (B := B) hs) {i x y u v}
    (h : t.graph i x u) (h' : t.graph (s i) y v) : R u v ↔ R x y := by
  unfold graph at h h'
  rw [componentOf_succ s hs i] at h'
  exact ComponentTuple.has_coherent _ h h'

/-- Forward or backward coverage at an index present in the current hull. -/
abbrev Request (iv : I ↪ M) (t : State (A := A) (R := R) (B := B) hs) :=
  Σ i : {i : I // iv i ∈ t.hull},
    {x : M // x ∈ t.hull ∧ R x (B i.val)} ⊕ {y : M // y ∈ t.hull ∧ R y (B (s i.val))}

instance request_countable (iv : I ↪ M) (t : State (A := A) (R := R) (B := B) hs) :
    Countable (Request iv t) := by
  letI := t.countable
  let f : {i : I // iv i ∈ t.hull} → t.hull := fun i => ⟨iv i.val,i.property⟩
  haveI : Countable {i : I // iv i ∈ t.hull} :=
    Function.Injective.countable (f := f) (fun i j h => Subtype.ext (iv.injective (congrArg Subtype.val h)))
  haveI (i : {i : I // iv i ∈ t.hull}) : Countable {x : M // x ∈ t.hull ∧ R x (B i.val)} :=
    Function.Injective.countable (f := fun x => (⟨x.val,x.property.1⟩ : t.hull))
      (fun _ _ h => Subtype.ext (congrArg (fun z : t.hull => z.val) h))
  haveI (i : {i : I // iv i ∈ t.hull}) : Countable {y : M // y ∈ t.hull ∧ R y (B (s i.val))} :=
    Function.Injective.countable (f := fun x => (⟨x.val,x.property.1⟩ : t.hull))
      (fun _ _ h => Subtype.ext (congrArg (fun z : t.hull => z.val) h))
  infer_instance

def done (iv : I ↪ M) (t : State (A := A) (R := R) (B := B) hs)
    (r : Request iv t) (u : State (A := A) (R := R) (B := B) hs) : Prop :=
  match r.2 with
  | .inl x => ∃ y, u.graph r.1.val x.val y
  | .inr y => ∃ x, u.graph r.1.val x y.val

/-- A move inside the saturated monster can be added to an enlarged countable
elementary hull. The hull is taken in any chosen countable ambient expansion. -/
theorem add_pair [Nonempty M] (hA : A.card ≤ ℵ₀)
    (t : State (A := A) (R := R) (B := B) hs) (i : I) (x y : M)
    (hx : R x (B i)) (hy : R y (B (s i)))
    (he : let c := componentOf s hs i
      let k : Component s hs c := ⟨i,rfl⟩
      let q := t.tuples c
      ∀ φ : SFml (nextComp s hs c) (Fin.snoc q.ρ k),
        SFml.sat R (fun j => B j.val) φ (Fin.snoc q.v x) ↔
          SFml.sat R (fun j => B (s j.val)) φ (Fin.snoc q.w y)) :
    ∃ u : State (A := A) (R := R) (B := B) hs, t ≤ u ∧ u.graph i x y := by
  classical
  letI := t.countable
  let f : t.hull ⊕ Bool → M := Sum.elim Subtype.val (fun b => if b then x else y)
  obtain ⟨H,hH,hmem⟩ := countable_hull hA f
  have ht : ∀ z, z ∈ t.hull → z ∈ H := fun z hz => hmem (.inl ⟨z,hz⟩)
  have hxH : x ∈ H := by simpa [f] using hmem (.inr true)
  have hyH : y ∈ H := by simpa [f] using hmem (.inr false)
  let c := componentOf s hs i
  let k : Component s hs c := ⟨i,rfl⟩
  let q := t.tuples c
  let q' := q.append k x y hx hy he
  let ts := Function.update t.tuples c q'
  have hwithin : ∀ d (j : Fin (ts d).n), (ts d).v j ∈ H ∧ (ts d).w j ∈ H := by
    intro d
    by_cases hd : d = c
    · subst d
      rw [show ts c = q' from Function.update_self _ _ _]
      intro j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simpa [q',ComponentTuple.append] using And.intro hxH hyH
      · simpa [q',ComponentTuple.append,q] using And.intro (ht _ (t.within c l).1) (ht _ (t.within c l).2)
    · rw [show ts d = t.tuples d from Function.update_of_ne hd _ _]
      intro j
      exact ⟨ht _ (t.within d j).1,ht _ (t.within d j).2⟩
  let u : State (A := A) (R := R) (B := B) hs := ⟨H,hH,ts,hwithin⟩
  refine ⟨u,⟨ht,fun j z w hj => ?_⟩,?_⟩
  · change (ts (componentOf s hs j)).has j z w
    by_cases h : componentOf s hs j = c
    · rw [h,show ts c = q' from Function.update_self _ _ _]
      unfold graph at hj
      rw [h] at hj
      exact ComponentTuple.append_preserves q k x y hx hy he hj
    · rw [show ts (componentOf s hs j) = t.tuples (componentOf s hs j) from Function.update_of_ne h _ _]
      exact hj
  · change (ts c).has i x y
    rw [show ts c = q' from Function.update_self _ _ _]
    exact ComponentTuple.append_has q k x y hx hy he

end MonsterState
end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.MonsterState.add_pair
