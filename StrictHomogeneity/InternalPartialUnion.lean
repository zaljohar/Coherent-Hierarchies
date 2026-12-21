import StrictHomogeneity.InternalCountableExtension

namespace StrictHomogeneity.RealEmpty
open CoherentTagged Untagged
variable {M : Type} [Nonempty M] {E : M → M → Prop} (K : ZFKit E) (a : M)

/-- The atomic conditions on a partial shift graph, on the full index set. -/
structure PartialGood (p : Idx K → M → M → Prop) : Prop where
  typed : ∀ n x y, p n x y → R K x (PInternal K a n) ∧ R K y (PInternal K a (S K n))
  functional : ∀ n x y z, p n x y → p n x z → y = z
  injective : ∀ n x y z, p n x z → p n y z → x = y
  coherent : ∀ n x y u v, p n x u → p (S K n) y v → (R K u v ↔ R K x y)

variable (p : ℕ → Idx K → M → M → Prop)
def unionGraph (n : Idx K) (x y : M) := ∃ t, p t n x y

theorem union_good (hg : ∀ t, PartialGood K a (p t))
    (hm : ∀ i j, i ≤ j → ∀ n x y, p i n x y → p j n x y) :
    PartialGood K a (unionGraph K p) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro n x y ⟨t,ht⟩
    exact (hg t).typed n x y ht
  · rintro n x y z ⟨i,hi⟩ ⟨j,hj⟩
    exact (hg (max i j)).functional n x y z
      (hm i _ (le_max_left _ _) n x y hi) (hm j _ (le_max_right _ _) n x z hj)
  · rintro n x y z ⟨i,hi⟩ ⟨j,hj⟩
    exact (hg (max i j)).injective n x y z
      (hm i _ (le_max_left _ _) n x z hi) (hm j _ (le_max_right _ _) n y z hj)
  · rintro n x y u v ⟨i,hi⟩ ⟨j,hj⟩
    exact (hg (max i j)).coherent n x y u v
      (hm i _ (le_max_left _ _) n x u hi) (hm j _ (le_max_right _ _) (S K n) y v hj)

/-- Once every requested domain and range element is eventually covered,
the union is an actual global coherent shift. -/
noncomputable def shiftOfCoveredChain (hg : ∀ t, PartialGood K a (p t))
    (hm : ∀ i j, i ≤ j → ∀ n x y, p i n x y → p j n x y)
    (hdom : ∀ n x, R K x (PInternal K a n) → ∃ t y, p t n x y)
    (hran : ∀ n y, R K y (PInternal K a (S K n)) → ∃ t x, p t n x y) :
    InternalShift K a := by
  classical
  let q := unionGraph K p
  have hq := union_good K a p hg hm
  have htotal : ∀ n x, R K x (PInternal K a n) → ∃ y, q n x y := by
    intro n x hx
    obtain ⟨t,y,hy⟩ := hdom n x hx
    exact ⟨y,t,hy⟩
  let f (n : Idx K) (x : Level K a n) : Level K a (S K n) :=
    ⟨Classical.choose (htotal n x.val x.property),
      (hq.typed _ _ _ (Classical.choose_spec (htotal n x.val x.property))).2⟩
  have hf (n : Idx K) (x : Level K a n) : q n x.val (f n x).val :=
    Classical.choose_spec (htotal n x.val x.property)
  have hbij (n : Idx K) : Function.Bijective (f n) := by
    constructor
    · intro x z he
      apply Subtype.ext
      exact hq.injective n x.val z.val (f n z).val (he ▸ hf n x) (hf n z)
    · intro y
      obtain ⟨t,x,hx⟩ := hran n y.val y.property
      have hq' : q n x y.val := ⟨t,hx⟩
      let X : Level K a n := ⟨x,(hq.typed _ _ _ hq').1⟩
      exact ⟨X,Subtype.ext (hq.functional _ _ _ _ (hf n X) hq')⟩
  exact ⟨fun n => Equiv.ofBijective (f n) (hbij n),fun n x y => hq.coherent _ _ _ _ _ (hf n x) (hf (S K n) y)⟩

end StrictHomogeneity.RealEmpty

#print axioms StrictHomogeneity.RealEmpty.union_good
#print axioms StrictHomogeneity.RealEmpty.shiftOfCoveredChain
