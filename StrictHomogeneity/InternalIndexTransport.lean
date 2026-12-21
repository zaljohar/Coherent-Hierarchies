import StrictHomogeneity.InternalRecodedMove

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language DefinableMaps

/-- A parameter-definable graph on an internal index set. -/
def graphTotal {C M : Type} [L.Structure M] (φ : Fml C 2) (p : C → M) (w : M) : Prop :=
  ∀ i, ExactFO.rel (C := Empty) M i w → ∃! y, φ.eval (ExactFO.rel (C := Empty) M) p ![i,y]

/-- The graph can be total and single-valued on all internal indices without
being defined at any non-index. Totality transfers to new indices as well. -/
theorem graphTotal_transport {M N : Type} [L.Structure M] [L.Structure N]
    (e : M ↪ₑ[L] N) (φ : Fml M 2) (w : M)
    (h : graphTotal φ id w) : graphTotal φ e (e w) := by
  let ψ : Fml M 0 := .all (.imp (.mem (.var 0) (.constant w))
    (.all (.imp (.equal (.var 0) (.var 1)) (.equal (.var 0) (.var 1)))))
  -- A direct formula for unique existence, using a third variable as competitor.
  let q : Fml M 1 := Fml.ex (.conj φ
    (.all (.imp (substFml φ ![.var 0,.var 2]) (.equal (.var 1) (.var 2)))))
  let sentence : Fml M 0 := .all (.imp (.mem (.var 0) (.constant w)) q)
  have hq {A : Type} [L.Structure A] (f : M → A) (i : A) :
      q.eval (ExactFO.rel (C := Empty) A) f ![i] ↔
       ∃! y, φ.eval (ExactFO.rel (C := Empty) A) f ![i,y] := by
    simp only [q,Fml.eval_ex,Fml.eval_conj,Fml.eval]
    constructor
    · rintro ⟨y,hy,huniq⟩
      have hiy : Fin.snoc ![i] y = ![i,y] := by funext j; fin_cases j <;> rfl
      refine ⟨y,by simpa only [← hiy] using hy,fun z hz => ?_⟩
      have hz' := huniq z
      rw [eval_substFml_general] at hz'
      have he : (fun j : Fin 2 => (![Atom.var 0,Atom.var 2] j).eval f (Fin.snoc (Fin.snoc ![i] y) z)) = ![i,z] := by
        funext j; fin_cases j <;> rfl
      rw [he] at hz'
      exact (hz' hz).symm
    · rintro ⟨y,hy,huniq⟩
      have hiy : Fin.snoc ![i] y = ![i,y] := by funext j; fin_cases j <;> rfl
      refine ⟨y,by simpa only [hiy] using hy,fun z hz => ?_⟩
      rw [eval_substFml_general] at hz
      have he : (fun j : Fin 2 => (![Atom.var 0,Atom.var 2] j).eval f (Fin.snoc (Fin.snoc ![i] y) z)) = ![i,z] := by
        funext j; fin_cases j <;> rfl
      rw [he] at hz
      exact (huniq z hz).symm
  have hs {A : Type} [L.Structure A] (f : M → A) :
      sentence.eval (ExactFO.rel (C := Empty) A) f Fin.elim0 ↔ graphTotal φ f (f w) := by
    simp only [sentence,Fml.eval,Atom.eval]
    apply forall_congr'
    intro i
    have hi : Fin.snoc (Fin.elim0 : Fin 0 → A) i = ![i] := by funext j; fin_cases j; rfl
    rw [hi]
    exact imp_congr Iff.rfl (hq f i)
  have he := param_elementary e sentence id Fin.elim0
  have hv : e ∘ (Fin.elim0 : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
  rw [hv] at he
  exact (hs e).1 (he.1 ((hs id).2 h))

noncomputable def graphValue {M C : Type} [L.Structure M] (φ : Fml C 2)
    (p : C → M) (w : M) (h : graphTotal φ p w) (i : {i // ExactFO.rel (C := Empty) M i w}) : M :=
  Classical.choose (h i.val i.property)

theorem graphValue_spec {M C : Type} [L.Structure M] (φ : Fml C 2)
    (p : C → M) (w : M) (h : graphTotal φ p w) (i : {i // ExactFO.rel (C := Empty) M i w}) :
    φ.eval (ExactFO.rel (C := Empty) M) p ![i.val,graphValue φ p w h i] :=
  (Classical.choose_spec (h i.val i.property)).1

def liftIndex {M N : Type} [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) (w : M)
    (i : {i // ExactFO.rel (C := Empty) M i w}) : {i // ExactFO.rel (C := Empty) N i (e w)} :=
  ⟨e i.val,by
    have h := e.map_rel RelationSymbol.membership ![i.val,w]
    have hv : e ∘ ![i.val,w] = ![e i.val,e w] := by funext j; fin_cases j <;> rfl
    rw [hv] at h
    exact h.2 i.property⟩

theorem graphValue_transport {M N : Type} [L.Structure M] [L.Structure N]
    (e : M ↪ₑ[L] N) (φ : Fml M 2) (w : M) (h : graphTotal φ id w)
    (i : {i // ExactFO.rel (C := Empty) M i w}) :
    graphValue φ e (e w) (graphTotal_transport e φ w h) (liftIndex e w i) =
      e (graphValue φ id w h i) := by
  have hq := param_elementary e φ id ![i.val,graphValue φ id w h i]
  have hv : e ∘ ![i.val,graphValue φ id w h i] = ![e i.val,e (graphValue φ id w h i)] := by
    funext j; fin_cases j <;> rfl
  rw [hv] at hq
  exact ((Classical.choose_spec
    (graphTotal_transport e φ w h (liftIndex e w i).val (liftIndex e w i).property)).2 _
      (hq.1 (graphValue_spec φ id w h i))).symm

open Untagged RealEmpty Marked in
/-- The tier and empty-object graphs are definable in the pure source
language, including at nonstandard indices. -/
theorem recoded_graphs_definable {M : Type} [L.Structure M] [Nonempty M]
    (K : ZFKit (ExactFO.rel (C := Empty) M)) (a : M) :
    ∃ p q : Fml M 2,
      (∀ i : Idx K, ∀ y, p.eval (ExactFO.rel (C := Empty) M) id ![i.val,y] ↔ PInternal K a i = y) ∧
      (∀ i : Idx K, ∀ y, q.eval (ExactFO.rel (C := Empty) M) id ![i.val,y] ↔ emptyAt K i.val = y) := by
  let b := img K (baseMap K) (def_baseMap K) a
  have hp : Def (ExactFO.rel (C := Empty) M) (fun v : Fin 2 → M =>
    ∃ t, K.RecValue (TierStep K) b (v 0) t ∧ g K t = v 1) := by
    apply def_congr (def_ex (def_and
      (def_subst (K.def_recValue (def_tierStep K)) ![.constant b,.var 0,.var 2])
      (def_rel_apply (def_g K) (.var 2) (.var 1))))
    intro v; rfl
  have hq : Def (ExactFO.rel (C := Empty) M) (fun v : Fin 2 → M => emptyAt K (v 0) = v 1) :=
    def_congr (def_subst (def_code K) ![.var 0,.constant K.zero,.var 1]) (fun _ => Iff.rfl)
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  refine ⟨p,q,fun i y => ?_,fun i y => hq ![i.val,y]⟩
  rw [hp (![i.val,y])]
  change (∃ t, K.RecValue (TierStep K) b i.val t ∧ g K t = y) ↔ PInternal K a i = y
  constructor
  · rintro ⟨t,ht,hy⟩
    exact congrArg (g K) ((TInternal_iff K a i t).1 ht) |>.trans hy
  · intro h
    exact ⟨TInternal K a i,TInternal_spec K a i,h⟩

end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.graphTotal_transport
#print axioms StrictHomogeneity.InternalModelTheory.graphValue_transport
#print axioms StrictHomogeneity.InternalModelTheory.recoded_graphs_definable
