import StrictHomogeneity.InternalBoffaEndpoint

namespace StrictHomogeneity.RealEmpty
open DefinableMaps CoherentTagged Untagged Marked
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E) (a : M)

abbrev Level (n : Idx K) := {x // R K x (PInternal K a n)}
noncomputable abbrev S (n : Idx K) := K.natDomain.succN n

/-- The exact remaining model-theoretic obligation, indexed over the
entire internal omega, not the external standard naturals. -/
structure InternalShift where
  step : ∀ n : Idx K, Level K a n ≃ Level K a (S K n)
  coherent : ∀ n (x : Level K a n) (y : Level K a (S K n)),
    R K (step n x).val (step (S K n) y).val ↔ R K x.val y.val

theorem internal_unique_level {i j : Idx K} {x : M}
    (hi : R K x (PInternal K a i)) (hj : R K x (PInternal K a j)) : i = j := by
  rcases K.natDomain.trichotomy i.property j.property with h|h|h
  · exact Subtype.ext h
  · exact False.elim (internal_disjoint K a i j h x ⟨hi,hj⟩)
  · exact False.elim (internal_disjoint K a j i h x ⟨hj,hi⟩)

variable (H : InternalShift K a)
noncomputable def allF (x : M) : M := by
  classical
  exact if hx : ∃ n : Idx K, R K x (PInternal K a n) then
    (H.step (Classical.choose hx) ⟨x,Classical.choose_spec hx⟩).val
  else x

theorem allF_step (n : Idx K) (x : Level K a n) :
    allF K a H x.val = (H.step n x).val := by
  classical
  unfold allF
  let hx : ∃ i : Idx K, R K x.val (PInternal K a i) := ⟨n,x.property⟩
  rw [dif_pos hx]
  have he := internal_unique_level K a (Classical.choose_spec hx) x.property
  have aux (m : Idx K) (hm : R K x.val (PInternal K a m)) (hh : m = n) :
      (H.step m ⟨x.val,hm⟩).val = (H.step n x).val := by
    subst m
    rfl
  exact aux _ _ he

theorem allF_outside (x : M) (hx : ¬ ∃ n : Idx K, R K x (PInternal K a n)) :
    allF K a H x = x := by
  classical
  simp [allF,hx]

theorem allF_range (n : Idx K) (x : M) (hx : R K x (PInternal K a n)) :
    R K (allF K a H x) (PInternal K a (S K n)) := by
  rw [allF_step K a H n ⟨x,hx⟩]
  exact (H.step n ⟨x,hx⟩).property

theorem allF_injective (n : Idx K) (x y : M) (hx : R K x (PInternal K a n))
    (hy : R K y (PInternal K a n)) (he : allF K a H x = allF K a H y) : x = y := by
  rw [allF_step K a H n ⟨x,hx⟩,allF_step K a H n ⟨y,hy⟩] at he
  exact congrArg Subtype.val ((H.step n).injective (Subtype.ext he))

theorem allF_surjective (n : Idx K) (y : M) (hy : R K y (PInternal K a (S K n))) :
    ∃ x, R K x (PInternal K a n) ∧ allF K a H x = y := by
  obtain ⟨x,hx⟩ := (H.step n).surjective ⟨y,hy⟩
  exact ⟨x.val,x.property,(allF_step K a H n x).trans (congrArg Subtype.val hx)⟩

theorem internal_sub (n : Idx K) (y : M) (hy : R K y (PInternal K a (S K n))) :
    ∀ x, R K x y → R K x (PInternal K a n) := by
  rcases (internal_tier K a n y).1 hy with ⟨_,hs⟩|he
  · exact hs
  · exact fun x hx => False.elim (emptyAt_empty K n.property x (he ▸ hx))

theorem allF_coherence (n : Idx K) (y : M) (hy : R K y (PInternal K a (S K n))) (u : M) :
    R K u (allF K a H y) ↔ ∃ x, R K x y ∧ allF K a H x = u := by
  rw [allF_step K a H (S K n) ⟨y,hy⟩]
  let Y := H.step (S K n) ⟨y,hy⟩
  constructor
  · intro hu
    have hut := internal_sub K a (S K n) Y.val Y.property u hu
    obtain ⟨x,hx⟩ := (H.step n).surjective ⟨u,hut⟩
    refine ⟨x.val,(H.coherent n x ⟨y,hy⟩).1 ?_,(allF_step K a H n x).trans (congrArg Subtype.val hx)⟩
    rw [hx]
    exact hu
  · rintro ⟨x,hx,he⟩
    have hxt := internal_sub K a n y hy x hx
    rw [allF_step K a H n ⟨x,hxt⟩] at he
    rw [← he]
    exact (H.coherent n ⟨x,hxt⟩ ⟨y,hy⟩).2 hx

theorem allF_empty (n : Idx K) :
    allF K a H (emptyAt K n.val) = emptyAt K (S K n).val := by
  have hm := (internal_tier K a n _).2 (Or.inr rfl)
  have hr := allF_range K a H (S K n) _ hm
  rcases (internal_tier K a (S K n) _).1 hr with ⟨⟨x,hx⟩,_⟩|he
  · obtain ⟨z,hz,_⟩ := (allF_coherence K a H n _ hm x).1 hx
    exact False.elim (emptyAt_empty K n.property z hz)
  · exact he

theorem allF_tier (n : Idx K) : allF K a H (PInternal K a n) = PInternal K a (S K n) := by
  have hm := (internal_tier K a n _).2 (Or.inr rfl)
  obtain ⟨x,hx,_⟩ := allF_surjective K a H n _ hm
  have hp : R K (PInternal K a n) (PInternal K a (S K n)) :=
    (internal_tier K a n _).2 (Or.inl ⟨⟨x,hx⟩,fun _ h => h⟩)
  apply r_ext K _ _
  refine ⟨allF K a H x,(allF_coherence K a H n _ hp _).2 ⟨x,hx,rfl⟩⟩
  intro u
  exact (allF_coherence K a H n _ hp u).trans
    ⟨fun ⟨v,hv,he⟩ => he ▸ allF_range K a H n v hv,allF_surjective K a H n u⟩

/-- External standard part, used only for the interpretation of NF. -/
noncomputable def standardIndex : ℕ → Idx K
  | 0 => K.natDomain.zeroN
  | n+1 => S K (standardIndex n)

noncomputable def allNames : Exact.Name → M
  | .tier i => PInternal K a (standardIndex K i)
  | .emptyCode i => emptyAt K (standardIndex K i).val

theorem standard_distinct (i j : ℕ) (hij : i < j) :
    E (standardIndex K i).val (standardIndex K j).val := by
  induction j with
  | zero => omega
  | succ j ih =>
    change E (standardIndex K i).val (K.succ (standardIndex K j).val)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h|rfl
    · exact (K.succ_mem _ _).2 (Or.inl (ih h))
    · exact (K.succ_mem _ _).2 (Or.inr rfl)

theorem realize_standard (σ : Exact.A 0) (hσ : Exact.Axiom σ) :
    letI := ExactFO.structureOn (R K) (allNames K a) (allF K a H)
    M ⊨ σ := by
  letI := ExactFO.structureOn (R K) (allNames K a) (allF K a H)
  have hrel : ExactFO.rel (C := Exact.Name) M = R K := rfl
  have hname : ExactFO.name M = allNames K a := rfl
  have hf : ExactFO.shift (C := Exact.Name) M = allF K a H := rfl
  open ExactFO Exact in
  cases hσ with
  | ambient ha => exact (eval_pure _).2 (Exact.ambient K ha)
  | ext => simpa [ExactFO.sentence_eval,Exact.extAx,Exact.nonemptyFO,hrel,Fin.snoc] using r_ext K
  | empty i =>
    simpa [ExactFO.sentence_eval,Exact.emptyAx,Exact.nonemptyFO,Exact.e,hrel,hname,allNames,Fin.snoc] using
      emptyAt_empty K (standardIndex K i).property
  | marker i =>
    simp [ExactFO.sentence_eval,Exact.markerAx,Exact.e,Exact.P,hrel,hname,allNames]
    exact (internal_tier K a (standardIndex K i) _).2 (Or.inr rfl)
  | distinct i j hij =>
    simp [ExactFO.sentence_eval,Exact.distinctAx,Exact.e,hname,allNames]
    intro he
    have he' := emptyAt_inj K (standardIndex K i).property he
    exact K.no_self _ (he' ▸ standard_distinct K i j hij)
  | power i =>
    simpa [ExactFO.sentence_eval,Exact.powerAx,Exact.nonemptyFO,subFO,Exact.e,Exact.P,hrel,hname,allNames,Fin.snoc] using
      internal_tier K a (standardIndex K i)
  | disjoint i j hij =>
    simp [ExactFO.sentence_eval,Exact.disjointAx,Exact.P,hrel,hname,allNames,Fin.snoc]
    exact fun x hx hy => internal_disjoint K a _ _ (standard_distinct K i j hij) x ⟨hx,hy⟩
  | range i =>
    simpa [ExactFO.sentence_eval,Exact.rangeAx,Exact.P,hrel,hname,allNames,hf,Fin.snoc] using
      allF_range K a H (standardIndex K i)
  | inject i =>
    simp [ExactFO.sentence_eval,Exact.injectAx,Exact.P,hrel,hname,allNames,hf,Fin.snoc]
    exact fun x y hx hy he => allF_injective K a H (standardIndex K i) x y hx hy he
  | surject i =>
    simpa [ExactFO.sentence_eval,Exact.surjectAx,Exact.P,hrel,hname,allNames,hf,Fin.snoc] using
      allF_surjective K a H (standardIndex K i)
  | coherence i =>
    simpa [ExactFO.sentence_eval,Exact.coherenceAx,Exact.P,hrel,hname,allNames,hf,Fin.snoc] using
      allF_coherence K a H (standardIndex K i)

theorem allF_interprets_NF : NFModel (fun x y : Level K a K.natDomain.zeroN =>
    R K x.val (allF K a H y.val)) := by
  letI := ExactFO.structureOn (R K) (allNames K a) (allF K a H)
  exact Exact.interpret_model (M := M) (realize_standard K a H)

end StrictHomogeneity.RealEmpty

#print axioms StrictHomogeneity.RealEmpty.allF_coherence
#print axioms StrictHomogeneity.RealEmpty.allF_tier
#print axioms StrictHomogeneity.RealEmpty.allF_empty
#print axioms StrictHomogeneity.RealEmpty.allF_interprets_NF
