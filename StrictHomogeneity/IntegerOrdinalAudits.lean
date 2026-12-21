import StrictHomogeneity.IntegerOrdinals

/-! Frozen semantic probes for the ordinal extension. All order-theoretic
quantification here is external; the object-language formulas are checked
separately in O3. -/
namespace StrictHomogeneity.RealEmpty.IntegerHierarchy
open FirstOrder Language DefinableMaps
open CoherentTagged (NFModel)
variable {M : Type}

/-- O1: the coherent extension is exactly ambient membership in F(x),
and coherent membership is extensional on each tier. -/
theorem auditO1 (D : Data M) (i : ℤ) (x y : D.Tier i) :
    (D.E i x y ↔ D.R x.val (D.F y.val)) ∧
    ((∀ u : D.Tier i, D.R u.val (D.F x.val) ↔ D.R u.val (D.F y.val)) → x = y) :=
  ⟨Iff.rfl, D.E_ext i x y⟩

/-- O2: every finite order type occurs, including zero, with exact
coherent membership and no hidden nonstandard members. -/
theorem auditO2 (D : Data M) (i : ℤ) (n : ℕ) :
    ∃ x : D.Tier i, ∃ e : Fin n ≃ {u : D.Tier i // D.R u.val (D.F x.val)},
      (∀ k l : Fin n, D.R (e k).val.val (D.F (e l).val.val) ↔ k < l) ∧
      D.Canonical i x :=
  ⟨D.ordCode i n, D.ordCode_equiv i n,
    D.ordCode_equiv_order i n, D.ordCode_canonical i n⟩

/-- O3: endpoint tests and the family of predecessor intersections are
pure membership formulas with finitely many model parameters. -/
theorem auditO3 (D : Data M) (a root : M) :
    (∃ φ : Fml M 1, ∀ v : Fin 1 → M,
      φ.eval D.R id v ↔ BoundedEnd D.R root a (v 0)) ∧
    (∃ ψ : Fml M 1, ∀ v : Fin 1 → M, ψ.eval D.R id v ↔
      ∃ t, D.R t (D.F a) ∧ ∀ u, D.R u (v 0) ↔ D.R u a ∧ D.R u t) := by
  refine ⟨def_boundedEnd root a,?_⟩
  have h : Def D.R (fun v : Fin 1 → M =>
      ∃ t, D.R t (D.F a) ∧ InterCode D.R a (v 0) t) := by
    apply def_congr (def_ex (def_and (def_mem (.var 1) (.constant (D.F a)))
      (def_subst def_interCode ![.constant a,.var 0,.var 1])))
    intro v; rfl
  exact h

/-- O4: the ambient finite-size obstruction and the induced predecessor
obstruction require no coherent-separation axiom. -/
theorem auditO4 (D : Data M) (i : ℤ) (a : M) :
    ¬ ((∀ b, D.R b a → Finite {x // D.R x b}) ∧
      ∀ n : ℕ, ∃ b, D.R b a ∧ Nonempty (Fin (n+1) ↪ {x // D.R x b})) ∧
    ((∀ y, D.R y a → D.R y (D.N (.tier i))) →
    ¬ ((∀ y, D.R y a → Finite {x // D.R x a ∧ D.R x (D.F y)}) ∧
      ∀ n : ℕ, ∃ y, D.R y a ∧ Nonempty (Fin (n+1) ↪ {x // D.R x a ∧ D.R x (D.F y)}))) :=
  ⟨fun h => D.no_unbounded_finite a h.1 h.2,
    fun h hp => D.no_unbounded_pred i a h hp.1 hp.2⟩

/-- O5: explicitly quantified external strict well-orders, including
nontransitive ordinal representatives, are finite in every tier. -/
theorem auditO5 (D : Data M) (i : ℤ) (a : M)
    (ha : ∀ y, D.R y a → D.R y (D.N (.tier i)))
    (hw : WellFounded (fun x y : {u // D.R u a} => D.R x.val (D.F y.val)))
    (ht : ∀ x y z, D.R x a → D.R y a → D.R z a →
      D.R x (D.F y) → D.R y (D.F z) → D.R x (D.F z))
    (hl : ∀ x y, D.R x a → D.R y a → x ≠ y → D.R x (D.F y) ∨ D.R y (D.F x)) :
    Finite {y // D.R y a} :=
  D.well_order_finite i a ha ⟨hw,ht,hl⟩

/-- O6: canonical representatives are unique, ordered like ℕ, and not
represented all together by any ambient set. -/
theorem auditO6 (D : Data M) (i : ℤ) :
    (∀ x : D.Tier i, D.Canonical i x ↔ ∃! n : ℕ, x = D.ordCode i n) ∧
    (∃ e : ℕ ≃ {x : D.Tier i // D.Canonical i x},
      ∀ n m, D.R (e n).val.val (D.F (e m).val.val) ↔ n < m) ∧
    (∀ a : M, ¬ (∀ u, D.R u a ↔ ∃ x : D.Tier i, u = x.val ∧ D.Canonical i x)) := by
  refine ⟨?_,⟨D.canonicalEquiv i,D.canonicalEquiv_order i⟩,fun a => D.no_set_of_canonical i a⟩
  intro x
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := (D.canonical_iff_code i x).1 hx
    exact ⟨n,hn,fun m hm => D.ordCode_inj i (hm.symm.trans hn)⟩
  · rintro ⟨n,hn,_⟩
    exact (D.canonical_iff_code i x).2 ⟨n,hn⟩

/-- O7: the source consistency, NF interpretation and ordinal results
hold on the same witness, with no extra ordinal assumptions. -/
theorem auditO7 (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    ∃ M : Type, ∃ D : Data M,
      Function.Bijective D.F ∧ (∀ x, ¬ D.H x → D.F x = x) ∧
      (letI := ExactFO.structureOn D.R D.N D.F; M ⊨ Theory) ∧
      NFModel (fun x y : {x // D.R x (D.N (.tier 0))} => D.R x.val (D.F y.val)) ∧
      Set.Infinite {u : M | (¬ ∃ v, D.R v u) ∧ u ≠ D.N .zero ∧ ¬ D.H u} ∧
      ∀ i : ℤ,
        (∀ x : D.Tier i, D.WellOrdered (D.F x.val) →
          Finite {u : D.Tier i // D.R u.val (D.F x.val)}) ∧
        (∃ e : ℕ ≃ {x : D.Tier i // D.Canonical i x},
          ∀ n m, D.R (e n).val.val (D.F (e m).val.val) ↔ n < m) ∧
        (∀ a, ¬ (∀ u, D.R u a ↔ ∃ x : D.Tier i, u = x.val ∧ D.Canonical i x)) := by
  obtain ⟨M,D,hb,ho,ht,hn,he⟩ := auditD7 hb
  exact ⟨M,D,hb,ho,ht,hn,he,fun i =>
    ⟨fun x => D.coherent_ordinal_finite i x,
      ⟨D.canonicalEquiv i,D.canonicalEquiv_order i⟩,
      fun a => D.no_set_of_canonical i a⟩⟩

/-- Adversarial: even an arbitrary represented ω-like chain, with no
transitivity of the representing object, is impossible. -/
theorem hostile_omega_order (D : Data M) (i : ℤ) (a : M)
    (ha : ∀ y, D.R y a → D.R y (D.N (.tier i))) :
    ¬ ∃ e : ℕ ≃ {u // D.R u a}, ∀ n m,
      D.R (e n).val (D.F (e m).val) ↔ n < m := by
  rintro ⟨e,he⟩
  have hrel (x y : {u // D.R u a}) :
      D.R x.val (D.F y.val) ↔ e.symm x < e.symm y := by
    simpa using he (e.symm x) (e.symm y)
  have hw : WellFounded (fun x y : {u // D.R u a} => D.R x.val (D.F y.val)) := by
    apply WellFounded.mono (InvImage.wf e.symm Nat.lt_wfRel.wf)
    intro x y h
    exact (hrel x y).1 h
  have ht (x y z : M) (hx : D.R x a) (hy : D.R y a) (hz : D.R z a)
      (hxy : D.R x (D.F y)) (hyz : D.R y (D.F z)) : D.R x (D.F z) :=
    (hrel ⟨x,hx⟩ ⟨z,hz⟩).2
      (lt_trans ((hrel ⟨x,hx⟩ ⟨y,hy⟩).1 hxy) ((hrel ⟨y,hy⟩ ⟨z,hz⟩).1 hyz))
  have hl (x y : M) (hx : D.R x a) (hy : D.R y a) (hne : x ≠ y) :
      D.R x (D.F y) ∨ D.R y (D.F x) := by
    have h : e.symm ⟨x,hx⟩ ≠ e.symm ⟨y,hy⟩ := fun h =>
      hne (congrArg Subtype.val (e.symm.injective h))
    exact (lt_or_gt_of_ne h).imp ((hrel ⟨x,hx⟩ ⟨y,hy⟩).2) ((hrel ⟨y,hy⟩ ⟨x,hx⟩).2)
  letI := auditO5 D i a ha hw ht hl
  exact (Infinite.of_injective e e.injective).false

/-- Adversarial: weak ordinal representatives cannot be mistaken for one
linear sequence of canonical ordinals. -/
theorem hostile_weak_linearity (D : Data M) (i : ℤ) :
    ¬ ∀ x y : D.Tier i, D.WellOrdered (D.F x.val) → D.WellOrdered (D.F y.val) →
      x ≠ y → D.R x.val (D.F y.val) ∨ D.R y.val (D.F x.val) := by
  intro h
  obtain ⟨x,y,hne,hx,hy,hxy,hyx⟩ := D.weak_ordinal_not_linear i
  exact (h x y hx hy hne).elim hxy hyx

/-- Adversarial: external enumeration must not be promoted to an ambient set. -/
theorem hostile_ambient_ordinal_collection (D : Data M) (i : ℤ) :
    ¬ ∃ a : M, ∀ u, D.R u a ↔ ∃ n : ℕ, u = (D.ordCode i n).val := by
  rintro ⟨a,ha⟩
  apply D.no_set_of_canonical i a
  intro u
  rw [ha]
  constructor
  · rintro ⟨n,rfl⟩; exact ⟨D.ordCode i n,rfl,D.ordCode_canonical i n⟩
  · rintro ⟨x,rfl,hx⟩
    obtain ⟨n,rfl⟩ := (D.canonical_iff_code i x).1 hx
    exact ⟨n,rfl⟩

end StrictHomogeneity.RealEmpty.IntegerHierarchy
