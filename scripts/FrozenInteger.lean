import StrictHomogeneity.IntegerOrdinalAudits
open StrictHomogeneity FirstOrder Language
open StrictHomogeneity.RealEmpty.IntegerHierarchy
open StrictHomogeneity.CoherentTagged (NFModel)
example (h : StrictHomogeneity.Marked.Rank.BoffaZF.IsSatisfiable) :
    ∃ M : Type, ∃ D : Data M,
      Function.Bijective D.F ∧
      (∀ x, (¬ ∃ i : ℤ, D.R x (D.N (.tier i))) → D.F x = x) ∧
      (letI := StrictHomogeneity.ExactFO.structureOn D.R D.N D.F; M ⊨ StrictHomogeneity.RealEmpty.IntegerHierarchy.Theory) ∧
      NFModel (fun x y : {x // D.R x (D.N (.tier 0))} => D.R x.val (D.F y.val)) ∧
      Set.Infinite {u : M | (¬ ∃ v, D.R v u) ∧ u ≠ D.N .zero ∧
        ¬ ∃ i : ℤ, D.R u (D.N (.tier i))} :=
  auditD7 h

-- Independently stated ordinal locks, with the actual membership predicate.
section OrdinalLocks
variable {M : Type} (D : Data M)

example (i : ℤ) (a : M)
    (ha : ∀ y, D.R y a → D.R y (D.N (.tier i)))
    (hw : WellFounded (fun x y : {u // D.R u a} => D.R x.val (D.F y.val)))
    (ht : ∀ x y z, D.R x a → D.R y a → D.R z a →
      D.R x (D.F y) → D.R y (D.F z) → D.R x (D.F z))
    (hl : ∀ x y, D.R x a → D.R y a → x ≠ y → D.R x (D.F y) ∨ D.R y (D.F x)) :
    Finite {y // D.R y a} :=
  D.well_order_finite i a ha ⟨hw,ht,hl⟩

example (i : ℤ) (n : ℕ) :
    ∃ x : {u // D.R u (D.N (.tier i))},
      ∃ e : Fin n ≃ {u : {v // D.R v (D.N (.tier i))} // D.R u.val (D.F x.val)},
      ∀ k l : Fin n, D.R (e k).val.val (D.F (e l).val.val) ↔ k < l :=
  ⟨D.ordCode i n,D.ordCode_equiv i n,D.ordCode_equiv_order i n⟩

example (i : ℤ) (x : {u // D.R u (D.N (.tier i))}) :
    ((∀ y z : {u // D.R u (D.N (.tier i))},
      D.R y.val (D.F x.val) → D.R z.val (D.F y.val) → D.R z.val (D.F x.val)) ∧
      WellFounded (fun a b : {u // D.R u (D.F x.val)} => D.R a.val (D.F b.val)) ∧
      (∀ a b c, D.R a (D.F x.val) → D.R b (D.F x.val) → D.R c (D.F x.val) →
        D.R a (D.F b) → D.R b (D.F c) → D.R a (D.F c)) ∧
      (∀ a b, D.R a (D.F x.val) → D.R b (D.F x.val) → a ≠ b →
        D.R a (D.F b) ∨ D.R b (D.F a))) ↔ ∃ n : ℕ, x = D.ordCode i n :=
  D.canonical_iff_code i x

example (i : ℤ) :
    ∃ e : ℕ ≃ {x : D.Tier i // D.Canonical i x}, ∀ n m,
      D.R (e n).val.val (D.F (e m).val.val) ↔ n < m :=
  ⟨D.canonicalEquiv i,D.canonicalEquiv_order i⟩

example (i : ℤ) :
    ¬ ∃ a : M, ∀ u, D.R u a ↔ ∃ n : ℕ, u = (D.ordCode i n).val :=
  hostile_ambient_ordinal_collection D i
end OrdinalLocks

example (h : StrictHomogeneity.Marked.Rank.BoffaZF.IsSatisfiable) :
    ∃ M : Type, ∃ D : Data M,
      Function.Bijective D.F ∧
      (∀ x, (¬ ∃ i : ℤ, D.R x (D.N (.tier i))) → D.F x = x) ∧
      (letI := StrictHomogeneity.ExactFO.structureOn D.R D.N D.F; M ⊨ StrictHomogeneity.RealEmpty.IntegerHierarchy.Theory) ∧
      NFModel (fun x y : {x // D.R x (D.N (.tier 0))} => D.R x.val (D.F y.val)) ∧
      Set.Infinite {u : M | (¬ ∃ v, D.R v u) ∧ u ≠ D.N .zero ∧
        ¬ ∃ i : ℤ, D.R u (D.N (.tier i))} ∧
      ∀ i : ℤ,
        (∀ x : D.Tier i, D.WellOrdered (D.F x.val) →
          Finite {u : D.Tier i // D.R u.val (D.F x.val)}) ∧
        (∃ e : ℕ ≃ {x : D.Tier i // D.Canonical i x}, ∀ n m,
          D.R (e n).val.val (D.F (e m).val.val) ↔ n < m) ∧
        (∀ a, ¬ (∀ u, D.R u a ↔ ∃ x : D.Tier i, u = x.val ∧ D.Canonical i x)) :=
  auditO7 h
