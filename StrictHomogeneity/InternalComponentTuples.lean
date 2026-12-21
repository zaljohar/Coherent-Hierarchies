import StrictHomogeneity.InternalSaturatedMove

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language Function

variable {I M : Type} (s : I → I) (hs : Injective s)

def componentSetoid : Setoid I where
  r := Same s
  iseqv := ⟨fun i => Or.inl (reach_refl _ _),fun h => h.symm,fun h h' => same_trans s hs h h'⟩

abbrev Components := Quotient (componentSetoid s hs)

def componentOf (i : I) : Components s hs := Quotient.mk _ i
abbrev Component (c : Components s hs) := {i : I // componentOf s hs i = c}

theorem componentOf_succ (i : I) : componentOf s hs (s i) = componentOf s hs i :=
  Quotient.sound (Or.inr ⟨1,rfl⟩)

def nextComp (c : Components s hs) (i : Component s hs c) : Component s hs c :=
  ⟨s i.val,(componentOf_succ s hs i.val).trans i.property⟩

instance componentCountable (c : Components s hs) : Countable (Component s hs c) := by
  haveI := component_countable s hs c.out
  let f : Component s hs c → {i : I // Same s c.out i} := fun i =>
    ⟨i.val,Quotient.exact ((Quotient.out_eq c).trans i.property.symm)⟩
  exact Function.Injective.countable (f := f) (fun x y h => Subtype.ext (congrArg (fun z : {i : I // Same s c.out i} => z.val) h))

theorem nextComp_injective (c : Components s hs) : Injective (nextComp s hs c) :=
  fun x y h => Subtype.ext (hs (congrArg Subtype.val h))

theorem nextComp_iterate (c : Components s hs) (n : ℕ) (i : Component s hs c) :
    ((nextComp s hs c)^[n] i).val = s^[n] i.val := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply']; exact congrArg s ih

theorem nextComp_same (c : Components s hs) (i j : Component s hs c) :
    Same (nextComp s hs c) i j := by
  have h : Same s i.val j.val := Quotient.exact (i.property.trans j.property.symm)
  rcases h with ⟨n,hn⟩|⟨n,hn⟩
  · exact Or.inl ⟨n,Subtype.ext ((nextComp_iterate s hs c n i).trans hn)⟩
  · exact Or.inr ⟨n,Subtype.ext ((nextComp_iterate s hs c n j).trans hn)⟩

open SFml in
/-- Complete finite typed tuples for one component, storing the order of
entries so that an extension can append a witness without reindexing them. -/
structure ComponentTuple (R : M → M → Prop) (B : I → M) (c : Components s hs) where
  n : ℕ
  ρ : Fin n → Component s hs c
  v : Fin n → M
  w : Fin n → M
  typed : ∀ i, R (v i) (B (ρ i).val) ∧ R (w i) (B (s (ρ i).val))
  elementary : ∀ φ : SFml (nextComp s hs c) ρ,
    sat R (fun i => B i.val) φ v ↔ sat R (fun i => B (s i.val)) φ w

namespace ComponentTuple
variable {s hs} {R : M → M → Prop} {B : I → M} {c : Components s hs}
abbrev T := ComponentTuple s hs R B c

def has (t : T (s := s) (hs := hs) (R := R) (B := B) (c := c))
    (i : I) (x y : M) : Prop :=
  ∃ k : Fin t.n, (t.ρ k).val = i ∧ t.v k = x ∧ t.w k = y

theorem has_typed (t : T (s := s) (hs := hs) (R := R) (B := B) (c := c))
    {i x y} (h : t.has i x y) : R x (B i) ∧ R y (B (s i)) := by
  obtain ⟨k,rfl,rfl,rfl⟩ := h
  exact t.typed k

theorem has_component (t : T (s := s) (hs := hs) (R := R) (B := B) (c := c))
    {i x y} (h : t.has i x y) : componentOf s hs i = c := by
  obtain ⟨k,rfl,_,_⟩ := h
  exact (t.ρ k).property

theorem has_functional (t : T (s := s) (hs := hs) (R := R) (B := B) (c := c))
    {i x y z} (h : t.has i x y) (h' : t.has i x z) : y = z := by
  obtain ⟨k,hk,hx,hy⟩ := h
  obtain ⟨l,hl,hx',hz⟩ := h'
  have he : t.ρ k = t.ρ l := Subtype.ext (hk.trans hl.symm)
  have hh := (t.elementary (.eq k l he)).1 (hx.trans hx'.symm)
  exact hy.symm.trans (hh.trans hz)

theorem has_injective (t : T (s := s) (hs := hs) (R := R) (B := B) (c := c))
    {i x y z} (h : t.has i x z) (h' : t.has i y z) : x = y := by
  obtain ⟨k,hk,hx,hz⟩ := h
  obtain ⟨l,hl,hy,hz'⟩ := h'
  have he : t.ρ k = t.ρ l := Subtype.ext (hk.trans hl.symm)
  have hh := (t.elementary (.eq k l he)).2 (hz.trans hz'.symm)
  exact hx.symm.trans (hh.trans hy)

theorem has_coherent (t : T (s := s) (hs := hs) (R := R) (B := B) (c := c))
    {i x y u v} (h : t.has i x u) (h' : t.has (s i) y v) :
    R u v ↔ R x y := by
  obtain ⟨k,hk,hx,hu⟩ := h
  obtain ⟨l,hl,hy,hv⟩ := h'
  have he : t.ρ l = nextComp s hs c (t.ρ k) := Subtype.ext (hl.trans (congrArg s hk.symm))
  have hh := (t.elementary (.mem k l he)).symm
  simpa [SFml.sat,hx,hy,hu,hv] using hh

def empty (h : ∀ φ : SFml (nextComp s hs c) (Fin.elim0 : Fin 0 → Component s hs c),
    SFml.sat R (fun i => B i.val) φ Fin.elim0 ↔
      SFml.sat R (fun i => B (s i.val)) φ Fin.elim0) : T (s := s) (hs := hs) (R := R) (B := B) (c := c) :=
  ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => i.elim0,h⟩

/-- Append a matching pair to the complete typed tuple. -/
def append (t : T (s := s) (hs := hs) (R := R) (B := B) (c := c))
    (k : Component s hs c) (x y : M)
    (hx : R x (B k.val)) (hy : R y (B (s k.val)))
    (he : ∀ φ : SFml (nextComp s hs c) (Fin.snoc t.ρ k),
      SFml.sat R (fun i => B i.val) φ (Fin.snoc t.v x) ↔
      SFml.sat R (fun i => B (s i.val)) φ (Fin.snoc t.w y)) :
    T (s := s) (hs := hs) (R := R) (B := B) (c := c) where
  n := t.n+1
  ρ := Fin.snoc t.ρ k
  v := Fin.snoc t.v x
  w := Fin.snoc t.w y
  typed i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using And.intro hx hy
    · simpa using t.typed j
  elementary := he

theorem append_has (t : T (s := s) (hs := hs) (R := R) (B := B) (c := c))
    (k : Component s hs c) (x y : M) (hx hy he) :
    (t.append k x y hx hy he).has k.val x y := by
  exact ⟨Fin.last t.n,by simp [append],by simp [append],by simp [append]⟩

theorem append_preserves (t : T (s := s) (hs := hs) (R := R) (B := B) (c := c))
    (k : Component s hs c) (x y : M) (hx hy he) {i u v}
    (h : t.has i u v) : (t.append k x y hx hy he).has i u v := by
  obtain ⟨j,hj,hu,hv⟩ := h
  exact ⟨j.castSucc,by simpa [append] using hj,by simpa [append] using hu,by simpa [append] using hv⟩

end ComponentTuple

end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.ComponentTuple.has_coherent
