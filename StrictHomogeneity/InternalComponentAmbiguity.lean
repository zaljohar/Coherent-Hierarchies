import StrictHomogeneity.InternalSortedTypes

namespace StrictHomogeneity.InternalModelTheory
open Function DefinableMaps CoherentTagged Untagged

variable {I : Type} (s : I → I)
def Reach (i j : I) := ∃ k : ℕ, s^[k] i = j
def Same (i j : I) := Reach s i j ∨ Reach s j i

theorem reach_refl (i : I) : Reach s i i := ⟨0,rfl⟩
theorem reach_trans {i j k : I} (h : Reach s i j) (h' : Reach s j k) : Reach s i k := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  exact ⟨n+m,by rw [iterate_add_apply,hm,hn]⟩

theorem reach_compare (hs : Injective s) {i j k : I} (h : Reach s i k) (h' : Reach s j k) :
    Same s i j := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  rcases le_total m n with hmn|hnm
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hmn
    right
    exact ⟨d,(hs.iterate m) (by rw [← iterate_add_apply,hn,hm])⟩
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnm
    left
    exact ⟨d,(hs.iterate n) (by rw [← iterate_add_apply,hm,hn])⟩

theorem same_trans (hs : Injective s) {i j k : I} (h : Same s i j) (h' : Same s j k) :
    Same s i k := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact Or.inl (reach_trans s h h')
  · exact reach_compare s hs h h'
  · obtain ⟨m,hm⟩ := h
    obtain ⟨n,hn⟩ := h'
    rcases le_total m n with hmn|hnm
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact Or.inl ⟨d,by rw [← hm,← iterate_add_apply,Nat.add_comm,hn]⟩
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact Or.inr ⟨d,by rw [← hn,← iterate_add_apply,Nat.add_comm,hm]⟩
  · exact Or.inr (reach_trans s h' h)

theorem component_window (hs : Injective s) (a : I) (t : Finset I)
    (ht : ∀ i ∈ t, Same s a i) :
    ∃ b, Same s a b ∧ ∀ i ∈ t, Reach s b i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨a,Or.inl (reach_refl s a),by simp⟩
  | @insert i t hi ih =>
    obtain ⟨b,hb,hw⟩ := ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    have hbi := same_trans s hs (hb.symm) (ht i (Finset.mem_insert_self _ _))
    rcases hbi with hbi|hib
    · exact ⟨b,hb,fun j hj => (Finset.mem_insert.1 hj).elim (fun he => he ▸ hbi) (hw j)⟩
    · exact ⟨i,ht i (Finset.mem_insert_self _ _),fun j hj =>
        (Finset.mem_insert.1 hj).elim (fun he => he ▸ reach_refl s i) (fun hj => reach_trans s hib (hw j hj))⟩

namespace SFml
variable {s} [DecidableEq I]
def support : {n : ℕ} → {ρ : Fin n → I} → SFml s ρ → Finset I
  | _,_,.bot => ∅
  | _,ρ,.eq i j _ => {ρ i,ρ j}
  | _,ρ,.mem i j _ => {ρ i,ρ j}
  | _,_,.imp p q => support p ∪ support q
  | _,_,.all k p => insert k (support p)

theorem translate {M : Type} (f : I → ℕ) {n : ℕ} {ρ : Fin n → I} (p : SFml s ρ)
    (hm : ∀ i j, i ∈ p.support → j ∈ p.support → j = s i → f j = f i + 1) :
    ∃ q : TypedFml (f ∘ ρ), ∀ (E : M → M → Prop) (B : I → M) (D : ℕ → M),
      (∀ i ∈ p.support, B i = D (f i)) → ∀ v, sat E B p v ↔ TypedFml.sat E D q v := by
  induction p with
  | bot => exact ⟨.bot,fun _ _ _ _ _ => Iff.rfl⟩
  | eq i j he => exact ⟨.eq i j (congrArg f he),fun _ _ _ _ _ => Iff.rfl⟩
  | mem i j he =>
    exact ⟨.mem i j (hm _ _ (by simp [support]) (by simp [support]) he),fun _ _ _ _ _ => Iff.rfl⟩
  | imp p q ihp ihq =>
    obtain ⟨p',hp⟩ := ihp (fun i j hi hj => hm i j (by simp [support,hi]) (by simp [support,hj]))
    obtain ⟨q',hq⟩ := ihq (fun i j hi hj => hm i j (by simp [support,hi]) (by simp [support,hj]))
    exact ⟨.imp p' q',fun E B D hd v => imp_congr
      (hp E B D (fun i hi => hd i (by simp [support,hi])) v)
      (hq E B D (fun i hi => hd i (by simp [support,hi])) v)⟩
  | @all n ρ k p ih =>
    obtain ⟨p',hp⟩ := ih (fun i j hi hj => hm i j (by simp [support,hi]) (by simp [support,hj]))
    have he : f ∘ Fin.snoc ρ k = Fin.snoc (f ∘ ρ) (f k) := Fin.comp_snoc f ρ k
    let p'' : TypedFml (Fin.snoc (f ∘ ρ) (f k)) := he ▸ p'
    refine ⟨.all (f k) p'',fun E B D hd v => ?_⟩
    simp only [sat,TypedFml.sat]
    rw [hd k (by simp [support])]
    apply forall_congr'
    intro x
    apply imp_congr Iff.rfl
    have aux : ∀ (r t : Fin (n+1) → ℕ) (h : r = t) (q : TypedFml r), TypedFml.sat E D (h ▸ q) (Fin.snoc v x) ↔ TypedFml.sat E D q (Fin.snoc v x) := by
      intro r t h q; cases h; rfl
    have hc := aux _ _ he p'
    exact (hp E B D (fun i hi => hd i (by simp [support,hi])) _).trans hc.symm

/-- Every finite typed sentence confined to a successor component reduces to
a common finite standard window. No assumption of standardness of the base. -/
theorem component_closed {M : Type} (hs : Injective s)
    (ha : ∀ i, Injective (fun n : ℕ => s^[n] i))
    (a : I) (E : M → M → Prop) (B C : I → M)
    (p : SFml s (Fin.elim0 : Fin 0 → I))
    (hp : ∀ i ∈ p.support, Same s a i)
    (h : ∀ b, Same s a b → ∀ q : TypedFml (Fin.elim0 : Fin 0 → ℕ),
      TypedFml.sat E (fun n => B (s^[n] b)) q Fin.elim0 ↔
      TypedFml.sat E (fun n => C (s^[n] b)) q Fin.elim0) :
    sat E B p Fin.elim0 ↔ sat E C p Fin.elim0 := by
  classical
  obtain ⟨b,hb,hw⟩ := component_window s hs a p.support hp
  let f (i : I) : ℕ := if hi : i ∈ p.support then Classical.choose (hw i hi) else 0
  have hf (i : I) (hi : i ∈ p.support) : s^[f i] b = i := by
    simpa [f,hi] using Classical.choose_spec (hw i hi)
  have hm (i j : I) (hi : i ∈ p.support) (hj : j ∈ p.support) (he : j = s i) :
      f j = f i + 1 := by
    apply ha b
    change s^[f j] b = s^[f i + 1] b
    rw [hf j hj,Function.iterate_succ_apply',hf i hi,he]
  obtain ⟨q,hq⟩ := translate (M := M) f p hm
  have hB := hq E B (fun n => B (s^[n] b)) (fun i hi => congrArg B (hf i hi).symm) Fin.elim0
  have hC := hq E C (fun n => C (s^[n] b)) (fun i hi => congrArg C (hf i hi).symm) Fin.elim0
  have he : f ∘ (Fin.elim0 : Fin 0 → I) = (Fin.elim0 : Fin 0 → ℕ) := Subsingleton.elim _ _
  have hh : TypedFml.sat E (fun n => B (s^[n] b)) q Fin.elim0 ↔
      TypedFml.sat E (fun n => C (s^[n] b)) q Fin.elim0 := by
    have aux : ∀ r : Fin 0 → ℕ, ∀ q : TypedFml r,
        TypedFml.sat E (fun n => B (s^[n] b)) q Fin.elim0 ↔
        TypedFml.sat E (fun n => C (s^[n] b)) q Fin.elim0 := by
      intro r q
      have he : r = Fin.elim0 := Subsingleton.elim _ _
      subst r
      exact h b hb q
    exact aux _ q
  exact hB.trans (hh.trans hC.symm)

end SFml
namespace SourceComponents
open RealEmpty
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E)
noncomputable abbrev S := RealEmpty.S K

theorem S_inj : Injective (S K) := by
  intro x y h
  exact Subtype.ext (K.succ_injective (congrArg Subtype.val h))

theorem S_iterate_mem (i : Idx K) (n : ℕ) :
    E i.val ((S K)^[n+1] i).val := by
  induction n with
  | zero => exact (K.succ_mem _ _).2 (Or.inr rfl)
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (K.succ_mem _ _).2 (Or.inl ih)

theorem S_iterate_inj (i : Idx K) : Injective (fun n : ℕ => (S K)^[n] i) := by
  intro m n h
  change (S K)^[m] i = (S K)^[n] i at h
  rcases lt_trichotomy m n with hlt|he|hlt
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hd' : n = (d+1)+m := by omega
    rw [hd',iterate_add_apply] at h
    exact False.elim (K.no_self _ (h.symm ▸ S_iterate_mem K ((S K)^[m] i) d))
  · exact he
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hd' : m = (d+1)+n := by omega
    rw [hd',iterate_add_apply] at h
    exact False.elim (K.no_self _ (h ▸ S_iterate_mem K ((S K)^[n] i) d))

theorem pow_window (a : M) (i : Idx K) :
    ∀ n, IsPowerSet E (K.natDomain.powAt a ((S K)^[n+1] i)) (K.natDomain.powAt a ((S K)^[n] i)) := by
  intro n
  rw [iterate_succ_apply']
  exact K.natDomain.powAt_power a _

theorem pow_window_ambiguity (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (a : M) (ha : Equinumerous K.pair (j a) (Marked.full K a))
    (i : Idx K) (q : TypedFml (Fin.elim0 : Fin 0 → ℕ)) :
    TypedFml.sat E (fun n => K.natDomain.powAt a ((S K)^[n] i)) q Fin.elim0 ↔
      TypedFml.sat E (fun n => K.natDomain.powAt a (S K ((S K)^[n] i))) q Fin.elim0 := by
  have h1 := q.relativize_eval (fun n => K.natDomain.powAt a ((S K)^[n] i)) (pow_window K a i) (Fin.elim0 : Fin 0 → M)
  have h2 := q.relativize_eval (fun n => K.natDomain.powAt a ((S K)^[n] (S K i))) (pow_window K a (S K i)) (Fin.elim0 : Fin 0 → M)
  have h₁ : ∀ (b : M), Fin.cons b (Fin.elim0 : Fin 0 → M) = ![b] := by
    intro b; funext k; fin_cases k; rfl
  simp only [iterate_zero, id_eq,h₁] at h1 h2
  have he : (fun n => K.natDomain.powAt a (S K ((S K)^[n] i))) =
      (fun n => K.natDomain.powAt a ((S K)^[n] (S K i))) := by
    funext n
    rw [← iterate_succ_apply,iterate_succ_apply']
  rw [he]
  exact h1.symm.trans ((K.natDomain.all_internal_ambiguity j hj a ha q i).trans
    ((K.natDomain.all_internal_ambiguity j hj a ha q (S K i)).symm.trans h2))

theorem source_component_ambiguity (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (a : M) (ha : Equinumerous K.pair (j a) (Marked.full K a))
    (i : Idx K) (q : SFml (S K) (Fin.elim0 : Fin 0 → Idx K))
    [DecidableEq (Idx K)] (hq : ∀ k ∈ q.support, Same (S K) i k) :
    SFml.sat E (fun n => K.natDomain.powAt a n) q Fin.elim0 ↔
    SFml.sat E (fun n => K.natDomain.powAt a (S K n)) q Fin.elim0 := by
  apply SFml.component_closed (S_inj K) (S_iterate_inj K) i E _ _ q hq
  intro b hb φ
  exact pow_window_ambiguity K j hj a ha b φ

/-- Actual sort type of one whole external successor component. -/
abbrev Comp (i : Idx K) := {k : Idx K // Same (S K) i k}

noncomputable def compS (i : Idx K) (k : Comp K i) : Comp K i :=
  ⟨S K k.val,same_trans (S K) (S_inj K) k.property (Or.inl ⟨1,rfl⟩)⟩

theorem compS_inj (i : Idx K) : Injective (compS K i) := by
  intro x y h
  exact Subtype.ext (S_inj K (congrArg Subtype.val h))

theorem comp_iterate (i : Idx K) (b : Comp K i) (n : ℕ) :
    ((compS K i)^[n] b).val = (S K)^[n] b.val := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply']; exact congrArg (S K) ih

theorem comp_iterate_inj (i : Idx K) (b : Comp K i) :
    Injective (fun n : ℕ => (compS K i)^[n] b) := by
  intro m n h
  change (compS K i)^[m] b = (compS K i)^[n] b at h
  apply S_iterate_inj K b.val
  change (S K)^[m] b.val = (S K)^[n] b.val
  rw [← comp_iterate K i b m,← comp_iterate K i b n,h]

theorem comp_same (i : Idx K) (b c : Comp K i) : Same (compS K i) b c := by
  have h := same_trans (S K) (S_inj K) b.property.symm c.property
  rcases h with ⟨n,hn⟩|⟨n,hn⟩
  · exact Or.inl ⟨n,Subtype.ext ((comp_iterate K i b n).trans hn)⟩
  · exact Or.inr ⟨n,Subtype.ext ((comp_iterate K i c n).trans hn)⟩

/-- Elementary equivalence of the two full many-sorted structures on a
successor component, including all its nonstandard types. -/
theorem full_component_ambiguity (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (a : M) (ha : Equinumerous K.pair (j a) (Marked.full K a))
    (i : Idx K) (q : SFml (compS K i) (Fin.elim0 : Fin 0 → Comp K i)) :
    SFml.sat E (fun n => K.natDomain.powAt a n.val) q Fin.elim0 ↔
      SFml.sat E (fun n => K.natDomain.powAt a (S K n.val)) q Fin.elim0 := by
  classical
  let b : Comp K i := ⟨i,Or.inl (reach_refl _ _)⟩
  apply SFml.component_closed (compS_inj K i) (comp_iterate_inj K i) b E _ _ q
    (fun k _ => comp_same K i b k)
  intro c hc φ
  simp only [comp_iterate K i c]
  exact pow_window_ambiguity K j hj a ha c.val φ

end SourceComponents
end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.SFml.component_closed
#print axioms StrictHomogeneity.InternalModelTheory.SourceComponents.source_component_ambiguity

#print axioms StrictHomogeneity.InternalModelTheory.SourceComponents.full_component_ambiguity
