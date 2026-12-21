import StrictHomogeneity.InternalElementaryChain

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language Cardinal

/-- Downward LS with named parameters, covering finite ambient models as
well as infinite ones. The ambient and resulting structures live in Type. -/
theorem countable_hull {L : Language.{0,0}} {M A : Type} [L.Structure M] [Nonempty M]
    [Countable A] (hL : L.card ≤ ℵ₀) (f : A → M) :
    ∃ S : L.ElementarySubstructure M, Countable S ∧ ∀ a, f a ∈ S := by
  classical
  by_cases hc : Countable M
  · exact ⟨⊤,Set.countable_univ.to_subtype,fun a => ElementarySubstructure.mem_top _⟩
  · have hm : ℵ₀ ≤ #M := (lt_of_not_ge (fun h => hc (mk_le_aleph0_iff.1 h))).le
    have hr : #(Set.range f) ≤ ℵ₀ := le_aleph0_iff_set_countable.2 (Set.countable_range f)
    obtain ⟨S,hS,hcard⟩ := exists_elementarySubstructure_card_eq L (Set.range f) (ℵ₀ : Cardinal.{0}) le_rfl
      (by simpa using hr) (by simpa using hL) (by simpa using hm)
    exact ⟨S,mk_le_aleph0_iff.1 (by simpa using hcard.le),fun a => hS (Set.mem_range_self a)⟩

/-- Restrict the witness elementary extension to a countable elementary hull
of the old model and the new realization. This is not an extra saturation
assumption. -/
theorem realize_type_countable {L : Language.{0,0}} {M I : Type} [L.Structure M]
    [Nonempty M] [Countable M] (hL : L.card ≤ ℵ₀)
    (φ : I → L.Formula (M ⊕ Unit))
    (hfin : ∀ s : Finset I, ∃ x : M, ∀ i ∈ s, (φ i).Realize (Sum.elim id (fun _ => x))) :
    ∃ (N : Type) (_ : L.Structure N) (_ : Countable N) (e : M ↪ₑ[L] N) (y : N),
      ∀ i, (φ i).Realize (Sum.elim e (fun _ => y)) := by
  obtain ⟨N,hN,e,y,hy⟩ := realize_type φ hfin
  letI := hN
  letI : Nonempty N := ⟨y⟩
  obtain ⟨S,hS,hmem⟩ := countable_hull hL (Sum.elim e (fun _ : Unit => y))
  let e' : M ↪ₑ[L] S :=
    ⟨fun x => ⟨e x,hmem (.inl x)⟩,by
      intro n p v
      have h := S.subtype.map_formula p (fun i => (⟨e (v i),hmem (.inl (v i))⟩ : S))
      exact h.symm.trans (e.map_formula p v)⟩
  let y' : S := ⟨y,hmem (.inr ())⟩
  refine ⟨S,inferInstance,hS,e',y',fun i => ?_⟩
  apply (S.subtype.map_formula (φ i) (Sum.elim e' (fun _ => y'))).1
  have hh : S.subtype ∘ Sum.elim e' (fun _ : Unit => y') = Sum.elim e (fun _ => y) := by
    funext a; cases a <;> rfl
  rw [hh]
  exact hy i

theorem source_card_le : (ExactFO.lang Empty).card ≤ ℵ₀ := by
  apply mk_le_aleph0_iff.2
  change Countable ((Σ l, ExactFO.Fn Empty l) ⊕ (Σ l, RelationSymbol l))
  haveI : Subsingleton (Σ l, ExactFO.Fn Empty l) := ⟨by
    intro x y
    rcases x with ⟨n,x⟩
    rcases y with ⟨m,y⟩
    cases x with
    | named z => exact z.elim
    | shift =>
      cases y with
      | named z => exact z.elim
      | shift => rfl⟩
  haveI : Subsingleton (Σ l, RelationSymbol l) := ⟨by
    intro x y
    rcases x with ⟨n,x⟩
    rcases y with ⟨m,y⟩
    cases x; cases y; rfl⟩
  infer_instance

/-- The one-point extension for an entire component can be chosen countable
when the current source model is countable. -/
theorem extend_tuple_countable {I M : Type} {s : I → I}
    [SFml.L.Structure M] [Nonempty M] [Countable M]
    (B C : I → M) {n : ℕ} {ρ : Fin n → I} (v w : Fin n → M)
    (h : ∀ φ : SFml s ρ, SFml.sat (ExactFO.rel (C := Empty) M) B φ v ↔
      SFml.sat (ExactFO.rel (C := Empty) M) C φ w)
    (k : I) (x : M) (hx : ExactFO.rel (C := Empty) M x (B k)) :
    ∃ (N : Type) (_ : SFml.L.Structure N) (_ : Countable N) (e : M ↪ₑ[SFml.L] N) (y : N),
      ExactFO.rel (C := Empty) N y (e (C k)) ∧
      ∀ φ : SFml s (Fin.snoc ρ k),
      SFml.sat (ExactFO.rel (C := Empty) M) B φ (Fin.snoc v x) ↔
      SFml.sat (ExactFO.rel (C := Empty) N) (e ∘ C) φ (Fin.snoc (e ∘ w) y) := by
  obtain ⟨N,hN,e,y,hy,hφ⟩ := SFml.extend_tuple B C v w h k x hx
  letI := hN
  letI : Nonempty N := ⟨y⟩
  obtain ⟨S,hS,hmem⟩ := countable_hull source_card_le (Sum.elim e (fun _ : Unit => y))
  let e' : M ↪ₑ[SFml.L] S :=
    ⟨fun x => ⟨e x,hmem (.inl x)⟩,by
      intro n p v
      have h := S.subtype.map_formula p (fun i => (⟨e (v i),hmem (.inl (v i))⟩ : S))
      exact h.symm.trans (e.map_formula p v)⟩
  let y' : S := ⟨y,hmem (.inr ())⟩
  have hcomp : S.subtype ∘ e' = e := rfl
  have hy' : S.subtype y' = y := rfl
  refine ⟨S,inferInstance,hS,e',y',?_,fun φ => ?_⟩
  · have hrel := S.subtype.map_rel RelationSymbol.membership ![y',e' (C k)]
    apply hrel.1
    have he : S.subtype ∘ ![y',e' (C k)] = ![y,e (C k)] := by funext z; fin_cases z <;> rfl
    rw [he]
    exact hy
  · have heval := S.subtype.map_boundedFormula (SFml.compile C φ) e' (Fin.snoc (e' ∘ w) y')
    rw [hcomp,Fin.comp_snoc,← Function.comp_assoc,hcomp,hy'] at heval
    exact (hφ φ).trans ((SFml.compile_eval C e φ _).symm.trans
      (heval.trans (SFml.compile_eval C e' φ _)))

end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.realize_type_countable

#print axioms StrictHomogeneity.InternalModelTheory.extend_tuple_countable
