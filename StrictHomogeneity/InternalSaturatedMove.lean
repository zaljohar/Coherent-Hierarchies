import StrictHomogeneity.InternalFormulaCountable

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language DefinableMaps
namespace SFml
variable {I M : Type} {s : I → I}

theorem saturated_recoded_tuple [L.Structure M] [Nonempty M] [Countable I]
    (hsat : CountablySaturated L M) (r : Fml M 2)
    (B C : I → M) {n : ℕ} {ρ : Fin n → I} (v w : Fin n → M)
    (h : ∀ φ : SFml s ρ, sat (recRel r id) B φ v ↔
      sat (recRel r id) C φ w)
    (k : I) (x : M) (hx : recRel r id x (B k)) :
    ∃ y : M, recRel r id y (C k) ∧
      ∀ φ : SFml s (Fin.snoc ρ k),
      sat (recRel r id) B φ (Fin.snoc v x) ↔
      sat (recRel r id) C φ (Fin.snoc w y) := by
  classical
  let E := recRel r id
  let T := {φ : SFml s (Fin.snoc ρ k) // sat E B φ (Fin.snoc v x)}
  let f : M ⊕ Fin (n+1) → M ⊕ Unit :=
    Sum.elim Sum.inl (Fin.lastCases (.inr ()) (fun i => .inl (w i)))
  let g : Fml M 1 := substFml r ![.var 0,.constant (C k)]
  let guard : L.Formula (M ⊕ Unit) :=
    (compileParam g).toFormula.relabel (Sum.elim Sum.inl (fun _ => Sum.inr ()))
  let F : Option T → L.Formula (M ⊕ Unit) := fun i => match i with
    | none => guard
    | some p => ((compileRec r C p.val).toFormula).relabel f
  have guard_eval {N : Type} [L.Structure N] (e : M → N) (y : N) :
      guard.Realize (Sum.elim e (fun _ => y)) ↔ recRel r e y (e (C k)) := by
    dsimp [guard]
    rw [Formula.realize_relabel,BoundedFormula.realize_toFormula]
    have hl : ((Sum.elim e (fun _ : Unit => y) ∘ Sum.elim Sum.inl (fun _ : Fin 1 => Sum.inr ())) ∘ Sum.inl) = e := rfl
    rw [hl,compileParam_eval]
    dsimp [g]
    rw [eval_substFml_general]
    have he : (fun i : Fin 2 => (![Atom.var 0,Atom.constant (C k)] i).eval e
        ((Sum.elim e (fun _ : Unit => y) ∘ Sum.elim Sum.inl (fun _ : Fin 1 => Sum.inr ())) ∘ Sum.inr)) =
          ![y,e (C k)] := by funext i; fin_cases i <;> rfl
    rw [he]
    rfl
  have formula_eval {N : Type} [L.Structure N] (e : M → N) (y : N) (p : T) :
      (F (some p)).Realize (Sum.elim e (fun _ => y)) ↔
        sat (recRel r e) (e ∘ C) p.val (Fin.snoc (e ∘ w) y) := by
    change (((compileRec r C p.val).toFormula).relabel f).Realize _ ↔ _
    rw [Formula.realize_relabel,BoundedFormula.realize_toFormula]
    have hl : ((Sum.elim e (fun _ : Unit => y) ∘ f) ∘ Sum.inl) = e := rfl
    have hr : ((Sum.elim e (fun _ : Unit => y) ∘ f) ∘ Sum.inr) = Fin.snoc (e ∘ w) y := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [f,Function.comp_def]
    rw [hl,hr]
    exact compileRec_eval r C e p.val _
  have hfin (t : Finset (Option T)) : ∃ y : M,
      ∀ i ∈ t, (F i).Realize (Sum.elim id (fun _ => y)) := by
    let t' := (t.biUnion fun i => match i with | none => ∅ | some p => {p.val})
    obtain ⟨p,hp⟩ := finite_conj (M := M) t'
    have hps : sat E B p (Fin.snoc v x) := (hp E B _).2 (by
      intro q hq
      obtain ⟨i,hi,hiq⟩ := Finset.mem_biUnion.1 hq
      cases i with
      | none => simp at hiq
      | some q' =>
        have he : q = q'.val := Finset.mem_singleton.1 hiq
        exact he.symm ▸ q'.property)
    have hex : sat E B (ex k p) v := (sat_ex k p E B v).2 ⟨x,hx,hps⟩
    obtain ⟨y,hy,hpy⟩ := (sat_ex k p E C w).1 ((h _).1 hex)
    refine ⟨y,fun i hi => ?_⟩
    cases i with
    | none => exact (guard_eval id y).2 hy
    | some q' =>
      apply (formula_eval id y q').2
      have hq := (hp E C _).1 hpy q'.val (Finset.mem_biUnion.2 ⟨some q',hi,Finset.mem_singleton_self _⟩)
      simpa using hq
  haveI : Countable (Option T) := inferInstance
  obtain ⟨enum,henum⟩ := countable_iff_exists_surjective.1 (inferInstance : Countable (Option T))
  have hf (n : ℕ) : ∃ y : M, ∀ i < n, (F (enum i)).Realize (Sum.elim id (fun _ => y)) := by
    obtain ⟨y,hy⟩ := hfin ((Finset.range n).image enum)
    exact ⟨y,fun i hi => hy (enum i) (Finset.mem_image.2 ⟨i,Finset.mem_range.2 hi,rfl⟩)⟩
  obtain ⟨y,hy'⟩ := hsat (F ∘ enum) hf
  have hy (i : Option T) : (F i).Realize (Sum.elim id (fun _ => y)) := by
    obtain ⟨n,rfl⟩ := henum i
    exact hy' n
  refine ⟨y,(guard_eval id y).1 (hy none),fun φ => ?_⟩
  constructor
  · intro hh
    exact (formula_eval id y ⟨φ,hh⟩).1 (hy (some ⟨φ,hh⟩))
  · intro hh
    by_contra hn
    have hneg := (sat_neg φ E B _).2 hn
    exact ((sat_neg φ _ _ _).1 ((formula_eval id y ⟨neg φ,hneg⟩).1
      (hy (some ⟨neg φ,hneg⟩)))) hh

end SFml
end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.SFml.saturated_recoded_tuple
