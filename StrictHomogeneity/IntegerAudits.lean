import StrictHomogeneity.IntegerObstruction

namespace StrictHomogeneity.RealEmpty.IntegerHierarchy
open FirstOrder Language DefinableMaps
open CoherentTagged (NFModel)
open InternalTCObstruction (Desc)
variable {M : Type}

/-- D1: exact first-order syntax and realization. -/
theorem auditD1 [L.Structure M] (a : Clause) :
    M ⊨ formula a ↔ sem (ExactFO.rel (C := Name) M) (ExactFO.name M)
      (ExactFO.shift (C := Name) M) a := eval_formula a

/-- D2: each powerset is full for the model, including its designated empty. -/
theorem auditD2 (D : Data M) (i : ℤ) (x : M) :
    D.R x (D.N (.tier (i+1))) ↔
      ((∃ u, D.R u x) ∧ ∀ u, D.R u x → D.R u (D.N (.tier i))) ∨
        x = D.N (.marker (i+1)) := D.holds (.power i) x

/-- D3: both schemas range over the pure membership language. -/
theorem auditD3 (D : Data M) :
    PureSeparation D.R ∧
    ∀ n (φ : Fml Empty (n+2)),
      (ExactZF.fullReplacementSentence φ).eval D.R Empty.elim Fin.elim0 :=
  ⟨D.pureSep,fun n φ => D.holds (.ambient _ (.replacement n φ))⟩

/-- D4: a Boffa model really yields satisfiability of the integer core. -/
theorem auditD4 (hb : Marked.Rank.BoffaZF.IsSatisfiable) : Core.IsSatisfiable := by
  obtain ⟨M,⟨D⟩⟩ := boffa_to_tail hb
  exact core_satisfiable D

/-- D5: the patch is one bijection, fixed outside, and coherent on the union. -/
theorem auditD5 (D : Data M) :
    Function.Bijective D.patch ∧ (∀ x, ¬ D.H x → D.patch x = x) ∧
    ∀ x y, D.H x → D.H y → (D.R (D.patch x) (D.patch y) ↔ D.R x y) :=
  ⟨D.patch_bijective,fun _ h => D.patch_off h,fun _ _ hx hy => D.patch_automorphism hx hy⟩

/-- Disjointness is redundant: a finite chain of singletons creates
a strict descendant at the later tier. No shift or disjointness assumed. -/
theorem disjoint_from_tc {R : M → M → Prop} (P : ℤ → M)
    (pairs : HasPairs R)
    (step : ∀ i x, R x (P i) → R (sing pairs x) (P (i+1)))
    (tc : ∀ i x y, R x (P i) → R y (P i) → ¬ Desc R y x)
    {i j : ℤ} (h : i ≠ j) {x : M} (hi : R x (P i)) (hj : R x (P j)) : False := by
  have chain (k : ℤ) (n : ℕ) {a : M} (ha : R a (P k)) :
      ∃ y, R y (P (k+(n : ℤ))) ∧ InternalTCObstruction.Reach R a y := by
    induction n with
    | zero => exact ⟨a,by simpa using ha,Or.inl rfl⟩
    | succ n ih =>
      obtain ⟨y,hy,hr⟩ := ih
      exact ⟨sing pairs y,by simpa [Int.natCast_succ,add_assoc] using step _ _ hy,
        Or.inr (InternalTCObstruction.desc_trans_member hr ((sing_mem pairs _ _).2 rfl))⟩
  have ordered {a b : ℤ} (hab : a < b) (ha : R x (P a)) (hb : R x (P b)) : False := by
    let n := (b-a-1).toNat
    obtain ⟨y,hy,hr⟩ := chain a n ha
    have he : a+(n : ℤ)+1=b := by dsimp [n]; omega
    have hsy := step _ _ hy
    rw [he] at hsy
    exact tc b _ x hsy hb
      (InternalTCObstruction.desc_trans_member hr ((sing_mem pairs _ _).2 rfl))
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ordered hlt hi hj
  · exact ordered hgt hj hi

/-- D6: pairwise disjointness, descendant exclusion, and extra atoms. -/
theorem auditD6 (D : Data M) :
    (∀ i j : ℤ, i ≠ j → ∀ x, D.R x (D.N (.tier i)) → ¬ D.R x (D.N (.tier j))) ∧
    (∀ i x y, D.R x (D.N (.tier i)) → D.R y (D.N (.tier i)) → ¬ Desc D.R y x) ∧
    Set.Infinite {u : M | (¬ ∃ v, D.R v u) ∧ u ≠ D.N .zero ∧ ¬ D.H u} :=
  ⟨fun i j h x hx hy => disjoint_from_tc (fun k => D.N (.tier k)) D.hasPairs
    (fun k a ha => (D.holds (.power k) _).2 (Or.inl
      ⟨⟨a,(sing_mem D.hasPairs _ _).2 rfl⟩,
        fun u hu => ((sing_mem D.hasPairs _ _).1 hu).symm ▸ ha⟩))
    (fun k a b ha hb hd => D.holds (.tc k) a b ⟨ha,hd⟩ hb) h hx hy,
    fun i x y hx hy hd => D.holds (.tc i) x y ⟨hx,hd⟩ hy,D.infinitely_many_extra⟩

/-- D7: all conclusions concern the same FOL model, not unrelated witnesses. -/
theorem auditD7 (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    ∃ M : Type, ∃ D : Data M,
      Function.Bijective D.F ∧ (∀ x, ¬ D.H x → D.F x = x) ∧
      (letI := ExactFO.structureOn D.R D.N D.F; M ⊨ Theory) ∧
      NFModel (fun x y : {x // D.R x (D.N (.tier 0))} => D.R x.val (D.F y.val)) ∧
      Set.Infinite {u : M | (¬ ∃ v, D.R v u) ∧ u ≠ D.N .zero ∧ ¬ D.H u} := by
  obtain ⟨M,D,hb',ho,ht,hn⟩ := boffa_to_integer_and_NF hb
  exact ⟨M,D,hb',ho,ht,hn,D.infinitely_many_extra⟩

/-- Adversarial: the unique distinguished empty outside the hierarchy is impossible. -/
theorem hostile_unique_empty (D : Data M) :
    ¬ (∀ u, (¬ ∃ v, D.R v u) → ¬ D.H u → u = D.N .zero) := by
  intro h
  obtain ⟨u,he,hz,ho⟩ := D.infinitely_many_extra.nonempty
  exact hz (h u he ho)

/-- Adversarial: fixing the complement cannot be a global membership automorphism. -/
theorem hostile_global_automorphism (D : Data M) (hoff : ∀ x, ¬ D.H x → D.F x = x) :
    ¬ (∀ x y, D.R x y ↔ D.R (D.F x) (D.F y)) := by
  intro h
  let a := D.N (.marker 0)
  let z := D.N .zero
  let b := pair D.hasPairs a z
  have ha : D.R a (D.N (.tier 0)) := D.holds (.marker 0)
  have hb : ¬ D.H b := by
    rintro ⟨i,hi⟩
    have hz : D.R z b := (pair_mem D.hasPairs _ _ _).2 (Or.inr rfl)
    exact D.holds (.zeroOutside (i-1)) (D.member_prior hi hz)
  have hfa : D.R (D.F a) (D.N (.tier 1)) := D.holds (.range 0) a ha
  have hfab : D.R (D.F a) b := by
    have hh := (h a b).1 ((pair_mem D.hasPairs _ _ _).2 (Or.inl rfl))
    rwa [hoff b hb] at hh
  rcases (pair_mem D.hasPairs _ _ _).1 hfab with he|he
  · exact (by decide : (0 : ℤ) ≠ 1) (D.unique_tier ha (he ▸ hfa))
  · exact D.holds (.zeroOutside 1) (show D.R z (D.N (.tier 1)) by rw [← he]; exact hfa)

end StrictHomogeneity.RealEmpty.IntegerHierarchy
