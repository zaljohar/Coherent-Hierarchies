import StrictHomogeneity.InternalEmptyTiers

namespace StrictHomogeneity.RealEmpty
open DefinableMaps CoherentTagged Untagged Marked

/-- Extract the actual Boffa seed from the first-order source theory,
and construct uniform ambiguity over every internal natural. -/
theorem internal_boffa_ambiguity (hb : Marked.Rank.BoffaZF.IsSatisfiable) :
    ∃ (M : Type) (hne : Nonempty M) (E : M → M → Prop) (K : ZFKit E) (a : M),
    ∀ (φ : TypedFml (Fin.elim0 : Fin 0 → ℕ)) (n : {x // E x (@ZFKit.natDomain M E K hne).w}),
      TypedFml.sentenceAt (E := E) φ ((@ZFKit.natDomain M E K hne).powAt a n) ↔
      TypedFml.sentenceAt (E := E) φ a := by
  obtain ⟨M,hne,E,hZF,hp,j,hj,hshift⟩ := ExactFO.Source.model_to_semantics Marked.Rank.rankCmp hb
  letI := hne
  obtain ⟨K⟩ := kit_of_ZF hZF
  obtain ⟨κ,a,p,ha,hκ,hp',hjκ⟩ := hshift
  obtain ⟨g,hg⟩ := ((hjκ.2 (j a)).1 ((hj _ _).2 ha)).1
  have heq : p = full K a := K.ext _ _ (fun x => (hp' x).trans (full_spec K a x).symm)
  let f : InternalBijection E (j a) p := codedToInternal hp K.ext hg
  have hf := K.equinoOfInternal f
  rw [heq] at hf
  exact ⟨M,hne,E,K,a,fun φ n => K.natDomain.all_internal_ambiguity j hj a hf φ n⟩
end StrictHomogeneity.RealEmpty

#print axioms StrictHomogeneity.RealEmpty.internal_boffa_ambiguity
