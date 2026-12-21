import StrictHomogeneity.InternalComponentFirstStep

namespace StrictHomogeneity.RealEmpty
open Function DefinableMaps CoherentTagged Untagged Marked
open InternalModelTheory.SourceComponents (pow_window_ambiguity)
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E) (a : M)

noncomputable def windowIdx (i : Idx K) : ℕ → Idx K
  | 0 => i
  | n+1 => S K (windowIdx i n)

theorem windowIdx_eq (i : Idx K) (n : ℕ) : windowIdx K i n = (S K)^[n] i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [windowIdx,ih,iterate_succ_apply']

theorem tierStep_eq_img (t : Idx K) :
    img K (nextAt K t.val) (def_nextAt_map K t.val) (full K (TInternal K a t)) =
        TInternal K a (S K t) := by
  apply K.ext
  intro z
  rw [TInternal_step K a t z,img_mem K (nextAt K t.val) (def_nextAt_map K t.val) (full K (TInternal K a t)) z]
  exact exists_congr (fun x => and_congr_left (fun _ => full_spec K _ x))

noncomputable def nextBij (t : Idx K) :=
    imgBij K (nextAt K t.val) (def_nextAt_map K t.val) (full K (TInternal K a t))
      (fun x y _ _ he => by
        have hh := congrArg (RealEmpty.h K) he
        simpa only [nextAt_payload K t.property] using hh)

noncomputable def recStep (t : Idx K) {b : M} {c : M} (hp : IsPowerSet E c b)
    (f : InternalBijection E b (TInternal K a t)) :
    InternalBijection E c (TInternal K a (S K t)) :=
  tierStep_eq_img K a t ▸ (WeakBoffa.powerLift K.ext K.sep hp (full_spec K _) f).trans (nextBij K a t)

theorem recStep_val (t : Idx K) {b c : M} (hp : IsPowerSet E c b)
    (f : InternalBijection E b (TInternal K a t)) (x : {x // E x c}) :
    (recStep K a t hp f |>.equiv x).val =
      nextAt K t.val ((WeakBoffa.powerLift K.ext K.sep hp (full_spec K _) f).equiv x).val := by
  have aux {d d' : M} (he : d = d') (g : InternalBijection E c d) :
      ((he ▸ g : InternalBijection E c d').equiv x).val = (g.equiv x).val := by
    cases he
    rfl
  unfold recStep
  rw [aux]
  rfl

noncomputable def windowRec (i : Idx K) : ∀ n : ℕ,
    InternalBijection E (K.natDomain.powAt a (windowIdx K i n)) (TInternal K a (windowIdx K i n))
  | 0 => Classical.choice ((K.equino_iff _ _).1 (internal_equino K a i))
  | n+1 => recStep K a (windowIdx K i n) (K.natDomain.powAt_power a _) (windowRec i n)

theorem windowRec_mem (i : Idx K) (n : ℕ)
    (x : {x // E x (K.natDomain.powAt a (windowIdx K i n))})
    (y : {y // E y (K.natDomain.powAt a (windowIdx K i (n+1)))}) :
    R K ((windowRec K a i n).equiv x).val ((windowRec K a i (n+1)).equiv y).val ↔ E x.val y.val := by
  change R K ((windowRec K a i n).equiv x).val
    ((recStep K a (windowIdx K i n) (K.natDomain.powAt_power a _) (windowRec K a i n)).equiv y).val ↔ _
  rw [recStep_val]
  change E _ (RealEmpty.h K (nextAt K (windowIdx K i n).val _)) ↔ _
  rw [nextAt_payload K (windowIdx K i n).property]
  exact WeakBoffa.powerLift_mem K.ext K.sep (K.natDomain.powAt_power a _) (full_spec K _)
    (windowRec K a i n) y x

def RecRel {B C : ℕ → M} {Q : M → M → Prop}
    (f : ∀ i, {x // E x (B i)} ≃ {x // Q x (C i)}) (i : ℕ) (x y : M) : Prop :=
  ∃ h : E x (B i), (f i ⟨x,h⟩).val = y

-- This auxiliary lemma compares two *different* membership relations
-- along a finite coherent recoding, rather than assuming they coincide.
theorem sat_iso_rel {B C : ℕ → M} {Q : M → M → Prop}
    (f : ∀ i, {x // E x (B i)} ≃ {x // Q x (C i)})
    (hmem : ∀ i (x : {x // E x (B i)}) (y : {y // E y (B (i+1))}),
      Q (f i x).val (f (i+1) y).val ↔ E x.val y.val)
    {n : ℕ} {ρ : Fin n → ℕ} (φ : TypedFml ρ) (v w : Fin n → M)
    (hv : ∀ i, RecRel f (ρ i) (v i) (w i)) :
    TypedFml.sat E B φ v ↔ TypedFml.sat Q C φ w := by
  induction φ with
  | bot => rfl
  | @eq n ρ i j he =>
    simp only [TypedFml.sat]
    have hi := hv i
    have hj := hv j
    rw [← he] at hj
    obtain ⟨hi,hi'⟩ := hi
    obtain ⟨hj,hj'⟩ := hj
    rw [← hi',← hj']
    exact ⟨fun h => congrArg (fun x => (f (ρ i) x).val) (Subtype.ext h),
      fun h => congrArg Subtype.val ((f (ρ i)).injective (Subtype.ext h))⟩
  | @mem n ρ i j he =>
    simp only [TypedFml.sat]
    have hi := hv i
    have hj := hv j
    rw [he] at hj
    obtain ⟨hi,hi'⟩ := hi
    obtain ⟨hj,hj'⟩ := hj
    rw [← hi',← hj']
    exact (hmem (ρ i) ⟨v i,hi⟩ ⟨v j,hj⟩).symm
  | imp p q ip iq => exact imp_congr (ip v w hv) (iq v w hv)
  | @all n ρ k φ ih =>
    simp only [TypedFml.sat]
    constructor
    · intro h y hy
      obtain ⟨x,hx⟩ := (f k).surjective ⟨y,hy⟩
      have hrel : ∀ i, RecRel f (Fin.snoc (α := fun _ => ℕ) ρ k i)
        (Fin.snoc (α := fun _ => M) v x.val i) (Fin.snoc (α := fun _ => M) w y i) := by
        intro i
        refine Fin.lastCases ?_ (fun z => ?_) i
        · simp only [Fin.snoc_last]
          exact ⟨x.property,congrArg Subtype.val hx⟩
        · simp only [Fin.snoc_castSucc]
          exact hv z
      exact (ih _ _ hrel).1 (h _ x.property)
    · intro h x hx
      let y := f k ⟨x,hx⟩
      have hrel : ∀ i, RecRel f (Fin.snoc (α := fun _ => ℕ) ρ k i)
        (Fin.snoc (α := fun _ => M) v x i) (Fin.snoc (α := fun _ => M) w y.val i) := by
        intro i
        refine Fin.lastCases ?_ (fun z => ?_) i
        · simp only [Fin.snoc_last]
          exact ⟨hx,rfl⟩
        · simp only [Fin.snoc_castSucc]
          exact hv z
      exact (ih _ _ hrel).2 (h _ y.property)

theorem recoded_window_truth (i : Idx K) (φ : TypedFml (Fin.elim0 : Fin 0 → ℕ)) :
    TypedFml.sat E (fun n => K.natDomain.powAt a ((S K)^[n] i)) φ Fin.elim0 ↔
      TypedFml.sat (R K) (fun n => PInternal K a ((S K)^[n] i)) φ Fin.elim0 := by
  let ff (n : ℕ) : {x // E x (TInternal K a (windowIdx K i n))} ≃
      {x // R K x (PInternal K a (windowIdx K i n))} :=
    ⟨fun x => ⟨x.val,(PInternal_mem K a _ _).2 x.property⟩,
      fun x => ⟨x.val,(PInternal_mem K a _ _).1 x.property⟩,fun _ => rfl,fun _ => rfl⟩
  let f (n : ℕ) := (windowRec K a i n).equiv.trans (ff n)
  have hh := sat_iso_rel f (fun n x y => by change R K ((windowRec K a i n).equiv x).val ((windowRec K a i (n+1)).equiv y).val ↔ E x.val y.val; exact windowRec_mem K a i n x y) φ Fin.elim0 Fin.elim0 (fun i => i.elim0)
  simpa only [windowIdx_eq] using hh

theorem recoded_window_ambiguity (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (ha : Equinumerous K.pair (j a) (full K a)) (i : Idx K)
    (q : TypedFml (Fin.elim0 : Fin 0 → ℕ)) :
    TypedFml.sat (R K) (fun n => PInternal K a ((S K)^[n] i)) q Fin.elim0 ↔
      TypedFml.sat (R K) (fun n => PInternal K a (S K ((S K)^[n] i))) q Fin.elim0 := by
  have he : ∀ n, (S K)^[n] (S K i) = S K ((S K)^[n] i) := by
    intro n; rw [← iterate_succ_apply,iterate_succ_apply']
  exact (recoded_window_truth K a i q).symm.trans
    ((pow_window_ambiguity K j hj a ha i q).trans (by simpa only [he] using recoded_window_truth K a (S K i) q))

open InternalModelTheory InternalModelTheory.SourceComponents in
theorem full_recoded_component_ambiguity (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (ha : Equinumerous K.pair (j a) (full K a)) (i : Idx K)
    (q : SFml (compS K i) (Fin.elim0 : Fin 0 → Comp K i)) :
    SFml.sat (R K) (fun n => PInternal K a n.val) q Fin.elim0 ↔
      SFml.sat (R K) (fun n => PInternal K a (RealEmpty.S K n.val)) q Fin.elim0 := by
  classical
  let b : Comp K i := ⟨i,Or.inl (reach_refl _ _)⟩
  apply SFml.component_closed (compS_inj K i) (comp_iterate_inj K i) b (R K) _ _ q
    (fun k _ => comp_same K i b k)
  intro c hc φ
  simp only [comp_iterate K i c]
  exact recoded_window_ambiguity K a j hj ha c.val φ

end StrictHomogeneity.RealEmpty

#print axioms StrictHomogeneity.RealEmpty.windowRec
#print axioms StrictHomogeneity.RealEmpty.sat_iso_rel

#print axioms StrictHomogeneity.RealEmpty.windowRec_mem
#print axioms StrictHomogeneity.RealEmpty.recoded_window_ambiguity

#print axioms StrictHomogeneity.RealEmpty.full_recoded_component_ambiguity
