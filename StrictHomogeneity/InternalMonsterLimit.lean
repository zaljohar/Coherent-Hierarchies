import StrictHomogeneity.InternalMonsterCoverage

namespace StrictHomogeneity.InternalModelTheory
open FirstOrder Language Function Cardinal
variable {M : Type} {A : Language.{0,0}} [A.Structure M]

/-- An increasing union of elementary substructures is elementary. -/
noncomputable def hullUnion (H : ℕ → A.ElementarySubstructure M)
    (hm : ∀ i j, i ≤ j → ∀ x, x ∈ H i → x ∈ H j) : A.ElementarySubstructure M := by
  let G (i : ℕ) : A.Substructure M := (H i).toSubstructure
  have hd : Directed (· ≤ ·) G := fun i j =>
    ⟨max i j,fun x hx => hm i _ (le_max_left _ _) x hx,fun x hx => hm j _ (le_max_right _ _) x hx⟩
  let S := ⨆ i, G i
  have hs (x : M) : x ∈ S ↔ ∃ i, x ∈ H i := Substructure.mem_iSup_of_directed hd
  apply S.toElementarySubstructure
  intro n φ x a ha
  have hstage (j : Fin n) : ∃ i, (x j).val ∈ H i := (hs _).1 (x j).property
  let t (j : Fin n) := Classical.choose (hstage j)
  let i := Finset.univ.sup t
  have hi (j : Fin n) : (x j).val ∈ H i :=
    hm (t j) i (Finset.le_sup (Finset.mem_univ j)) _ (Classical.choose_spec (hstage j))
  let v : Fin n → H i := fun j => ⟨(x j).val,hi j⟩
  have he : (H i).subtype ∘ v = Subtype.val ∘ x := rfl
  have h : φ.ex.Realize default ((H i).subtype ∘ v) := BoundedFormula.realize_ex.2 ⟨a,ha⟩
  have h' := ((H i).subtype.map_boundedFormula φ.ex (default : Empty → H i) v).1
    (by simpa only [Unique.eq_default ((H i).subtype ∘ (default : Empty → H i))] using h)
  obtain ⟨b,hb⟩ := BoundedFormula.realize_ex.1 h'
  have hb' := ((H i).subtype.map_boundedFormula φ (default : Empty → H i) (Fin.snoc v b)).2 hb
  rw [Fin.comp_snoc,he] at hb'
  refine ⟨⟨b.val,(hs _).2 ⟨i,b.property⟩⟩,?_⟩
  simpa only [Unique.eq_default ((H i).subtype ∘ (default : Empty → H i))] using hb'

theorem mem_hullUnion (H : ℕ → A.ElementarySubstructure M)
    (hm : ∀ i j, i ≤ j → ∀ x, x ∈ H i → x ∈ H j) (x : M) :
    x ∈ hullUnion H hm ↔ ∃ i, x ∈ H i := by
  unfold hullUnion
  change x ∈ (⨆ i, (H i).toSubstructure) ↔ _
  exact Substructure.mem_iSup_of_directed (fun i j =>
    ⟨max i j,fun x hx => hm i _ (le_max_left _ _) x hx,fun x hx => hm j _ (le_max_right _ _) x hx⟩)

namespace MonsterState
variable {I : Type} {s : I → I} {hs : Injective s}
variable {R : M → M → Prop} {B : I → M}
variable [Nonempty M]

/-- The shift graph in the limit covers both sides at every index lying in the
limit. There is no external standardness restriction on its index. -/
structure Covered (iv : I ↪ M) where
  hull : A.ElementarySubstructure M
  p : I → M → M → Prop
  typed : ∀ i x y, p i x y → R x (B i) ∧ R y (B (s i))
  within : ∀ i x y, p i x y → x ∈ hull ∧ y ∈ hull
  functional : ∀ i x y z, p i x y → p i x z → y = z
  injective : ∀ i x y z, p i x z → p i y z → x = y
  coherent : ∀ i x y u v, p i x u → p (s i) y v → (R u v ↔ R x y)
  domain : ∀ i, iv i ∈ hull → ∀ x, x ∈ hull → R x (B i) → ∃ y, p i x y
  range : ∀ i, iv i ∈ hull → ∀ y, y ∈ hull → R y (B (s i)) → ∃ x, p i x y

/-- The actual covering construction: apply the diagonal scheduler, take
the elementary union, and take the union of the partial graphs. -/
noncomputable def cover (moves : MoveLaws (s := s) (hs := hs) (R := R) (B := B))
    (iv : I ↪ M) (hA : A.card ≤ ℵ₀) (t₀ : State (A := A) (R := R) (B := B) hs) :
    Covered (A := A) (R := R) (B := B) (s := s) iv := by
  classical
  let P := problem moves iv hA
  let t := P.chain t₀
  have hm : ∀ i j, i ≤ j → t i ≤ t j := fun i j h => P.chain_mono t₀ h
  let H (n : ℕ) := (t n).hull
  have hH : ∀ i j, i ≤ j → ∀ x, x ∈ H i → x ∈ H j := fun i j h => (hm i j h).1
  let U := hullUnion H hH
  let p (i : I) (x y : M) := ∃ n, (t n).graph i x y
  refine ⟨U,p,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro i x y ⟨n,hn⟩
    exact (t n).graph_typed hn
  · rintro i x y ⟨n,hn⟩
    obtain ⟨hx,hy⟩ := (t n).graph_within hn
    exact ⟨(mem_hullUnion H hH _).2 ⟨n,hx⟩,(mem_hullUnion H hH _).2 ⟨n,hy⟩⟩
  · rintro i x y z ⟨m,hm'⟩ ⟨n,hn⟩
    exact (t (max m n)).graph_functional ((hm m _ (le_max_left _ _)).2 _ _ _ hm')
      ((hm n _ (le_max_right _ _)).2 _ _ _ hn)
  · rintro i x y z ⟨m,hm'⟩ ⟨n,hn⟩
    exact (t (max m n)).graph_injective ((hm m _ (le_max_left _ _)).2 _ _ _ hm')
      ((hm n _ (le_max_right _ _)).2 _ _ _ hn)
  · rintro i x y u v ⟨m,hm'⟩ ⟨n,hn⟩
    exact (t (max m n)).graph_coherent ((hm m _ (le_max_left _ _)).2 _ _ _ hm')
      ((hm n _ (le_max_right _ _)).2 _ _ _ hn)
  · intro i hi x hx hxt
    obtain ⟨m,hm'⟩ := (mem_hullUnion H hH _).1 hi
    obtain ⟨n,hn⟩ := (mem_hullUnion H hH _).1 hx
    let k := max m n
    let r : Request iv (t k) := ⟨⟨i,hH m k (le_max_left _ _) _ hm'⟩,
      .inl ⟨x,hH n k (le_max_right _ _) _ hn,hxt⟩⟩
    obtain ⟨j,hkj,hd⟩ := P.chain_covers t₀ k r
    obtain ⟨y,hy⟩ := hd
    exact ⟨y,j,hy⟩
  · intro i hi y hy hyt
    obtain ⟨m,hm'⟩ := (mem_hullUnion H hH _).1 hi
    obtain ⟨n,hn⟩ := (mem_hullUnion H hH _).1 hy
    let k := max m n
    let r : Request iv (t k) := ⟨⟨i,hH m k (le_max_left _ _) _ hm'⟩,
      .inr ⟨y,hH n k (le_max_right _ _) _ hn,hyt⟩⟩
    obtain ⟨j,hkj,hd⟩ := P.chain_covers t₀ k r
    obtain ⟨x,hx⟩ := hd
    exact ⟨x,j,hx⟩

end MonsterState
end StrictHomogeneity.InternalModelTheory

#print axioms StrictHomogeneity.InternalModelTheory.hullUnion
#print axioms StrictHomogeneity.InternalModelTheory.MonsterState.cover
