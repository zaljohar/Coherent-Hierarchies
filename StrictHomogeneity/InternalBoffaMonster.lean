import StrictHomogeneity.InternalMonsterLimit

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language Filter DefinableMaps CoherentTagged Untagged Marked

/-- Elementary diagonal embedding into the fixed countably saturated ultrapower. -/
noncomputable def elementaryUltrapower {A : Language.{0,0}} {M : Type} [A.Structure M] [Nonempty M] :
    let u := Ultrafilter.of (Filter.atTop : Filter ℕ)
    let N := (u : Filter ℕ).Product (fun _ => M)
    letI : A.Structure N := Ultraproduct.structure
    M ↪ₑ[A] N := by
  dsimp only
  let u := Ultrafilter.of (Filter.atTop : Filter ℕ)
  let N := (u : Filter ℕ).Product (fun _ => M)
  let d : M → N := fun x => ((fun _ : ℕ => x) : N)
  exact ⟨d,fun n ψ v =>
    (Ultraproduct.realize_formula_cast (u := u) ψ (fun i _ => v i)).trans eventually_const⟩

/-- The original Boffa-ZF source theory has a countably saturated model,
by an elementary ultrapower. This does not demand an omega-standard model. -/
theorem saturatedBoffa (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    ∃ (M : Type) (_ : Nonempty M) (_ : L.Structure M),
      CountablySaturated L M ∧ M ⊨ Marked.Rank.BoffaZF := by
  obtain ⟨M⟩ := hb
  let u := Ultrafilter.of (Filter.atTop : Filter ℕ)
  let N := (u : Filter ℕ).Product (fun _ => M)
  letI : L.Structure N := Ultraproduct.structure
  let e : M ↪ₑ[L] N := elementaryUltrapower
  have hne : Nonempty N := ⟨e (Classical.arbitrary M)⟩
  refine ⟨N,hne,inferInstance,ultrapower_countablySaturated,?_⟩
  exact (e.elementarilyEquivalent.theory_model_iff).1 inferInstance

/-- Semantic seed extraction *in the given saturated source*; retaining
the structure, rather than choosing a different existential model. -/
theorem seed_in_model {M : Type} [Nonempty M] [L.Structure M]
    (h : M ⊨ Marked.Rank.BoffaZF) :
    ∃ (K : ZFKit (ExactFO.rel (C := Empty) M)) (a : M) (j : M ≃ M),
      (∀ x y, ExactFO.rel (C := Empty) M (j x) (j y) ↔ ExactFO.rel (C := Empty) M x y) ∧
      Equinumerous K.pair (j a) (full K a) := by
  letI := h
  open ExactFO ExactFO.Source in
  have hreal {φ : ExactFO.Source.A 0} (ha : ExactFO.Source.Axiom Marked.Rank.rankCmp φ) : M ⊨ φ :=
    Theory.realize_sentence_of_mem Marked.Rank.BoffaZF ha
  let E := ExactFO.rel (C := Empty) M
  have hS : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0 := by
    intro φ hφ
    exact (ExactFO.eval_pure φ).1 (hreal (.ambient hφ))
  obtain ⟨K⟩ := kit_of_ZF hS
  let j : M ≃ M := Equiv.ofBijective (ExactFO.shift (C := Empty) M)
    ((ExactFO.Source.eval_bijectiveAx).1 (hreal .bijective))
  have hj : ∀ x y, E (j x) (j y) ↔ E x y :=
    fun x y => ((ExactFO.Source.eval_automorphismAx).1 (hreal .automorphism) x y).symm
  have hc := hreal (ExactFO.Source.Axiom.cardinal (cmp := Marked.Rank.rankCmp))
  open ExactFO ExactFO.Source in
  rw [ExactFO.sentence_eval] at hc
  open ExactFO ExactFO.Source in
  simp only [cardinalAx,sat_ex,sat_inf,sat_mem,sat_scottFO K.pair K.ext,sat_powerFO,val_v,val_f] at hc
  have hh : ScottShift K.pair (fun x y => Marked.Rank.rankCmp.eval E Empty.elim ![x,y]) j := by
    simpa [ScottShift,E,j,Fin.snoc] using hc
  obtain ⟨κ,a,p,ha,hκ,hp',hjκ⟩ := hh
  obtain ⟨g,hg⟩ := ((hjκ.2 (j a)).1 ((hj _ _).2 ha)).1
  have heq : p = full K a := K.ext _ _ (fun x => (hp' x).trans (full_spec K a x).symm)
  let f : InternalBijection E (j a) p := codedToInternal K.pair K.ext hg
  have hf := K.equinoOfInternal f
  rw [heq] at hf
  exact ⟨K,a,j,hj,hf⟩

end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.saturatedBoffa
#print axioms StrictHomogeneity.InternalModelTheory.seed_in_model
