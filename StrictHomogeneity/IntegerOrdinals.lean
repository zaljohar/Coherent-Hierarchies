import StrictHomogeneity.IntegerAudits

namespace StrictHomogeneity.RealEmpty.IntegerHierarchy
open FirstOrder Language DefinableMaps
open InternalTCObstruction (Desc Trans Reach)
open InternalReduced (Edge)
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
variable {M : Type} (D : Data M)

/-- The witness is a set of downward-union iterates, with endpoint q. -/
def Chain (R : M → M → Prop) (root q s : M) : Prop :=
  R root s ∧ R q s ∧ (∀ x, R x s → Reach R q x) ∧
  ∀ x, R x s → x ≠ q → ∃ y, R y s ∧ UnionOf R x y

/-- A set-coded relation assigns each member of s a member of b,
and no target has two distinct sources. -/
def Bounds (R : M → M → Prop) (s b g : M) : Prop :=
  (∀ x, R x s → ∃ y, R y b ∧ Edge R g x y) ∧
  ∀ x x' y, R x s → R x' s → R y b → Edge R g x y → Edge R g x' y → x = x'

def BoundedEnd (R : M → M → Prop) (root a q : M) : Prop :=
  ∃ s b g, R b a ∧ Chain R root q s ∧ Bounds R s b g

theorem def_edge' {R : M → M → Prop} :
    Def R (fun v : Fin 3 → M => Edge R (v 0) (v 1) (v 2)) := by
  refine ⟨(Marked.Rank.edgeF (.var 0) (.var 1) (.var 2) : Fml Empty 3).mapConsts Empty.elim,?_⟩
  intro v
  rw [Fml.eval_mapConsts]
  have he : id ∘ (Empty.elim : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [he,Marked.Rank.eval_edgeF]
  rfl

theorem def_chain {R : M → M → Prop} :
    Def R (fun v : Fin 3 → M => Chain R (v 0) (v 1) (v 2)) := by
  apply def_congr (def_and (def_mem (.var 0) (.var 2))
    (def_and (def_mem (.var 1) (.var 2))
      (def_and (def_all (def_imp (def_mem (.var 3) (.var 2))
        (def_or (def_eq (.var 1) (.var 3)) (def_rel_apply def_desc (.var 1) (.var 3)))))
        (def_all (def_imp (def_mem (.var 3) (.var 2))
          (def_imp (def_not (def_eq (.var 3) (.var 1)))
            (def_ex (def_and (def_mem (.var 4) (.var 2))
              (def_rel_apply def_unionOf (.var 3) (.var 4))))))))))
  intro v
  rfl

theorem def_bounds {R : M → M → Prop} :
    Def R (fun v : Fin 3 → M => Bounds R (v 0) (v 1) (v 2)) := by
  apply def_congr (def_and
    (def_all (def_imp (def_mem (.var 3) (.var 0))
      (def_ex (def_and (def_mem (.var 4) (.var 1))
        (def_subst def_edge' ![.var 2,.var 3,.var 4])))))
    (def_all (def_all (def_all (def_imp (def_mem (.var 3) (.var 0))
      (def_imp (def_mem (.var 4) (.var 0))
        (def_imp (def_mem (.var 5) (.var 1))
          (def_imp (def_subst def_edge' ![.var 2,.var 3,.var 5])
            (def_imp (def_subst def_edge' ![.var 2,.var 4,.var 5]) (def_eq (.var 3) (.var 4)))))))))))
  intro v
  rfl

theorem def_boundedEnd {R : M → M → Prop} (root a : M) :
    Def R (fun v : Fin 1 → M => BoundedEnd R root a (v 0)) := by
  apply def_congr (def_ex (def_ex (def_ex (def_and (def_mem (.var 2) (.constant a))
    (def_and (def_subst def_chain ![.constant root,.var 0,.var 1])
      (def_subst def_bounds ![.var 1,.var 2,.var 3]))))))
  intro v
  rfl

theorem Data.edge_iff (g x y : M) :
    Edge D.R g x y ↔ D.R (ordered D.hasPairs x y) g := by
  unfold Edge
  constructor
  · rintro ⟨p,hp,hpg⟩
    have he := (InternalReduced.ord_iff
      (fun a b hn h => D.holds .ext a b ⟨hn,h⟩)
      (fun x y => pair_mem D.hasPairs x y) p x y).1 hp
    change D.R (pair D.hasPairs (pair D.hasPairs x x) (pair D.hasPairs x y)) g
    rw [he]
    exact hpg
  · intro h
    exact ⟨_,(InternalReduced.ord_iff
      (fun a b hn h => D.holds .ext a b ⟨hn,h⟩)
      (fun x y => pair_mem D.hasPairs x y) _ x y).2 rfl,h⟩

theorem Data.bounds_of_inj {s b : M} [Finite {x // D.R x s}]
    (f : {x // D.R x s} → {y // D.R y b}) (hf : Function.Injective f) :
    ∃ g, Bounds D.R s b g := by
  classical
  letI := Fintype.ofFinite {x // D.R x s}
  let code : {x // D.R x s} → M := fun x => ordered D.hasPairs x.val (f x).val
  obtain ⟨g,hg⟩ := D.finiteContainer (Finset.univ.image code)
  have hcode (x y : M) : Edge D.R g x y ↔
      ∃ u : {x // D.R x s}, u.val = x ∧ (f u).val = y := by
    rw [D.edge_iff,hg,Finset.mem_image]
    simp only [Finset.mem_univ,true_and]
    constructor
    · rintro ⟨u,he⟩
      have h := ordered_injective D.hasPairs (a₁ := (u.val,(f u).val)) (a₂ := (x,y)) he
      exact ⟨u,congrArg Prod.fst h,congrArg Prod.snd h⟩
    · rintro ⟨u,hx,hy⟩
      exact ⟨u,by simp [code,hx,hy]⟩
  refine ⟨g,?_,?_⟩
  · intro x hx
    exact ⟨(f ⟨x,hx⟩).val,(f ⟨x,hx⟩).property,(hcode _ _).2 ⟨⟨x,hx⟩,rfl,rfl⟩⟩
  · intro x x' y hx hx' hy h h'
    obtain ⟨u,hu,huy⟩ := (hcode _ _).1 h
    obtain ⟨v,hv,hvy⟩ := (hcode _ _).1 h'
    have huv := hf (Subtype.ext (huy.trans hvy.symm))
    exact hu.symm.trans (huv ▸ hv)

theorem Data.finite_of_bounds {s b g : M} (h : Bounds D.R s b g)
    (hb : Finite {y // D.R y b}) : Finite {x // D.R x s} := by
  classical
  letI := hb
  let f : {x // D.R x s} → {y // D.R y b} :=
    fun x => ⟨Classical.choose (h.1 x.val x.property),
      (Classical.choose_spec (h.1 x.val x.property)).1⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  have hx := (Classical.choose_spec (h.1 x.val x.property)).2
  have hy := (Classical.choose_spec (h.1 y.val y.property)).2
  exact h.2 _ _ _ x.property y.property (f x).property hx
    ((congrArg Subtype.val he).symm ▸ hy)

theorem Data.chain_standard (n : ℕ) :
    Chain D.R (D.down 0) (D.down n) (D.initialSegment n) := by
  obtain ⟨_,s,hr,hq,hd,hs⟩ := D.good_standard (D.N .zero)
    (fun u hu => False.elim (D.holds .zero ⟨u,hu⟩)) n
  -- use the explicit prefix, not the existential witness
  refine ⟨(D.initialSegment_mem _ _).2 ⟨0,by omega,rfl⟩,
    (D.initialSegment_mem _ _).2 ⟨n,le_rfl,rfl⟩,?_,?_⟩
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := (D.initialSegment_mem _ _).1 hx
    by_cases he : k = n
    · exact Or.inl (congrArg D.down he.symm)
    · exact Or.inr (D.down_desc (by omega))
  · intro x hx he
    obtain ⟨k,hk,rfl⟩ := (D.initialSegment_mem _ _).1 hx
    have hk' : k < n := by
      by_contra h
      exact he (congrArg D.down (by omega))
    exact ⟨D.down (k+1),(D.initialSegment_mem _ _).2 ⟨k+1,by omega,rfl⟩,D.down_union k⟩

theorem Data.prefix_equiv (n : ℕ) :
    Nonempty (Fin (n+1) ≃ {x // D.R x (D.initialSegment n)}) := by
  let f : Fin (n+1) → {x // D.R x (D.initialSegment n)} :=
    fun k => ⟨D.down k,(D.initialSegment_mem _ _).2 ⟨k,by omega,rfl⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y h
    apply Fin.ext
    by_contra hn
    exact D.down_ne hn (congrArg Subtype.val h)
  · intro x
    obtain ⟨k,hk,he⟩ := (D.initialSegment_mem _ _).1 x.property
    exact ⟨⟨k,by omega⟩,Subtype.ext he.symm⟩

/-- No ambient set can consist exclusively of externally finite sets of
unbounded finite sizes. This is a consequence of the external Z-tower
and pure Separation and Foundation, not of F-definability. -/
theorem Data.no_unbounded_finite (a : M)
    (hfin : ∀ b, D.R b a → Finite {y // D.R y b})
    (hlarge : ∀ n : ℕ, ∃ b, D.R b a ∧ Nonempty (Fin (n+1) ↪ {y // D.R y b})) : False := by
  classical
  have hstandard (n : ℕ) : BoundedEnd D.R (D.down 0) a (D.down n) := by
    obtain ⟨b,hb,⟨f⟩⟩ := hlarge n
    obtain ⟨e⟩ := D.prefix_equiv n
    letI : Finite {x // D.R x (D.initialSegment n)} := Finite.of_injective e.symm e.symm.injective
    obtain ⟨g,hg⟩ := D.bounds_of_inj (f ∘ e.symm) (f.injective.comp e.symm.injective)
    exact ⟨D.initialSegment n,b,g,hb,D.chain_standard n,hg⟩
  have hall (q : M) (hq : BoundedEnd D.R (D.down 0) a q) : ∃ n, q = D.down n := by
    obtain ⟨s,b,g,hb,hs,hbg⟩ := hq
    letI := D.finite_of_bounds hbg (hfin b hb)
    by_contra h
    have hne (n : ℕ) : q ≠ D.down n := fun he => h ⟨n,he⟩
    have hnodes (n : ℕ) : D.R (D.down n) s := by
      induction n with
      | zero => exact hs.1
      | succ n ih =>
        obtain ⟨y,hy,hyu⟩ := hs.2.2.2 _ ih (Ne.symm (hne n))
        have he : D.down (n+1) = y := D.union_unique (D.down_union n) hyu
          ⟨_, D.holds (.marker (-(↑(n+1) : ℤ)))⟩
        exact he.symm ▸ hy
    let f : ℕ → {x // D.R x s} := fun n => ⟨D.down n,hnodes n⟩
    have hinj : Function.Injective f := by
      intro n m he
      by_contra hh
      exact D.down_ne hh (congrArg Subtype.val he)
    exact (Infinite.of_injective f hinj).false
  have hself : ¬ Desc D.R (D.down 0) (D.down 0) :=
    fun h => D.holds (.tc 1) _ _ ⟨D.tier_in_next 0,h⟩ (D.tier_in_next 0)
  have hbound : ∃ t, Trans D.R t ∧ InternalReduced.Sub D.R (D.down 0) t := by
    by_contra h
    exact hself (fun t ht hs => False.elim (h ⟨t,ht,hs⟩))
  obtain ⟨t,ht,hsub⟩ := hbound
  letI : Nonempty M := ⟨D.N .zero⟩
  obtain ⟨s,hs⟩ := Untagged.separate_def D.pureSep
    (p := fun q => BoundedEnd D.R (D.down 0) a q)
    (def_boundedEnd (D.down 0) a) (D.adj t (D.down 0))
  have hS (q : M) : D.R q s ↔ BoundedEnd D.R (D.down 0) a q := by
    rw [hs q]
    refine ⟨And.right,fun hg => ⟨?_,hg⟩⟩
    obtain ⟨w,b,g,hb,hc,hh⟩ := hg
    exact (D.adj_mem _ _ _).2 ((hc.2.2.1 _ hc.1).elim Or.inr (fun hd => Or.inl (hd t ht hsub)))
  obtain ⟨q,hq,hmin⟩ := D.foundation s ⟨D.down 0,(hS _).2 (hstandard 0)⟩
  obtain ⟨n,rfl⟩ := hall q ((hS _).1 hq)
  exact hmin (D.down (n+1)) (D.down_mem n) ((hS _).2 (hstandard (n+1)))

def Data.Coh (x y : M) : Prop := D.R x (D.F y)

def Data.Pred (a y : M) := {x // D.R x a ∧ D.Coh x y}

def InterCode (R : M → M → Prop) (a c t : M) : Prop :=
  ∀ u, R u c ↔ R u a ∧ R u t

theorem def_interCode {R : M → M → Prop} :
    Def R (fun v : Fin 3 → M => InterCode R (v 0) (v 1) (v 2)) := by
  apply def_congr (def_all (def_iff (def_mem (.var 3) (.var 1))
    (def_and (def_mem (.var 3) (.var 0)) (def_mem (.var 3) (.var 2)))))
  intro v
  rfl

theorem Data.inter_exists (a t : M) : ∃ c, InterCode D.R a c t := by
  letI : Nonempty M := ⟨D.N .zero⟩
  obtain ⟨c,hc⟩ := Untagged.separate_def D.pureSep (p := fun u => D.R u t)
    (def_mem (.var 0) (.constant t)) a
  exact ⟨c,hc⟩

def Data.inter_equiv {a c y : M} (hc : InterCode D.R a c (D.F y)) :
    {u // D.R u c} ≃ D.Pred a y where
  toFun u := ⟨u.val,(hc _).1 u.property⟩
  invFun u := ⟨u.val,(hc _).2 u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A represented subset of a tier cannot have all predecessor sections
externally finite with unbounded sizes. The predecessor sections are
collected by pure Separation from the powerset of a, using F(a) as a
parameter. No occurrence of F is in that Separation formula. -/
theorem Data.no_unbounded_pred (i : ℤ) (a : M)
    (ha : ∀ y, D.R y a → D.R y (D.N (.tier i)))
    (hfin : ∀ y, D.R y a → Finite (D.Pred a y))
    (hlarge : ∀ n : ℕ, ∃ y, D.R y a ∧ Nonempty (Fin (n+1) ↪ D.Pred a y)) : False := by
  letI : Nonempty M := ⟨D.N .zero⟩
  have hane : ∃ y, D.R y a := by
    obtain ⟨y,hy,_⟩ := hlarge 0
    exact ⟨y,hy⟩
  have hat : D.R a (D.N (.tier (i+1))) :=
    (D.holds (.power i) a).2 (Or.inl ⟨hane,ha⟩)
  have himage (t : M) : D.R t (D.F a) ↔ ∃ y, D.R y a ∧ D.F y = t :=
    D.holds (.coherence (i+1)) a hat t
  obtain ⟨p,hp⟩ := (eval_powerSetSentence D.R).1
    (D.holds (.ambient powerSetSentence .power)) a
  have hdef : Def D.R (fun v : Fin 1 → M =>
      ∃ t, D.R t (D.F a) ∧ InterCode D.R a (v 0) t) := by
    apply def_congr (def_ex (def_and (def_mem (.var 1) (.constant (D.F a)))
      (def_subst def_interCode ![.constant a,.var 0,.var 1])))
    intro v
    rfl
  obtain ⟨b,hb⟩ := Untagged.separate_def D.pureSep (p := fun c => ∃ t, D.R t (D.F a) ∧ InterCode D.R a c t) hdef p
  apply D.no_unbounded_finite b
  · intro c hc
    obtain ⟨_,t,ht,hi⟩ := (hb c).1 hc
    obtain ⟨y,hy,rfl⟩ := (himage _).1 ht
    letI := hfin y hy
    exact Finite.of_injective (D.inter_equiv hi) (D.inter_equiv hi).injective
  · intro n
    obtain ⟨y,hy,⟨f⟩⟩ := hlarge n
    obtain ⟨c,hc⟩ := D.inter_exists a (D.F y)
    have hcp := (hp c).2 (fun u hu => ((hc _).1 hu).1)
    refine ⟨c,(hb _).2 ⟨hcp,D.F y,(himage _).2 ⟨y,hy,rfl⟩,hc⟩,?_⟩
    exact ⟨f.trans (D.inter_equiv hc).symm.toEmbedding⟩

/-- Purely external strict total, transitive well-order on a represented
subset of a tier. This definition does not require transitivity of the
represented set in the coherent membership universe. -/
def Data.WellOrdered (a : M) : Prop :=
  WellFounded (fun x y : {u // D.R u a} => D.Coh x.val y.val) ∧
  (∀ x y z, D.R x a → D.R y a → D.R z a → D.Coh x y → D.Coh y z → D.Coh x z) ∧
  (∀ x y, D.R x a → D.R y a → x ≠ y → D.Coh x y ∨ D.Coh y x)

theorem Data.wellOrdered_inter {a y c : M} (hw : D.WellOrdered a)
    (hy : D.R y a) (hc : InterCode D.R a c (D.F y)) : D.WellOrdered c := by
  let f : {u // D.R u c} → {u // D.R u a} :=
    fun x => ⟨x.val,((hc _).1 x.property).1⟩
  refine ⟨InvImage.wf f hw.1,?_,?_⟩
  · intro x y z hx hy hz
    exact hw.2.1 x y z ((hc _).1 hx).1 ((hc _).1 hy).1 ((hc _).1 hz).1
  · intro x y hx hy
    exact hw.2.2 x y ((hc _).1 hx).1 ((hc _).1 hy).1

def Data.pred_equiv_restrict {a c y z : M} (hw : D.WellOrdered a)
    (hy : D.R y a) (hz : D.R z c) (hc : InterCode D.R a c (D.F y)) :
    D.Pred c z ≃ D.Pred a z := by
  let f : D.Pred c z → D.Pred a z := fun u => ⟨u.val,((hc _).1 u.property.1).1,u.property.2⟩
  let g : D.Pred a z → D.Pred c z := fun u =>
    ⟨u.val,(hc _).2 ⟨u.property.1,
      hw.2.1 _ _ _ u.property.1 ((hc _).1 hz).1 hy u.property.2 ((hc _).1 hz).2⟩,u.property.2⟩
  exact ⟨f,g,fun _ => rfl,fun _ => rfl⟩

/-- If all predecessor sections of an infinite strict total order are
finite, it has arbitrarily large finite predecessor sections. -/
theorem Data.unbounded_of_infinite (a : M) (hw : D.WellOrdered a)
    (hfin : ∀ y, D.R y a → Finite (D.Pred a y)) (hinf : Infinite {u // D.R u a}) :
    ∀ n : ℕ, ∃ y, D.R y a ∧ Nonempty (Fin (n+1) ↪ D.Pred a y) := by
  classical
  letI := hinf
  have habove (y : {u // D.R u a}) : ∃ z : {u // D.R u a}, D.Coh y.val z.val := by
    by_contra h
    letI := hfin y.val y.property
    let f : {u // D.R u a} → Option (D.Pred a y.val) :=
      fun u => if he : u.val = y.val then none else
        some ⟨u.val,u.property,(hw.2.2 _ _ u.property y.property he).resolve_right
          (fun hh => h ⟨u,hh⟩)⟩
    have hf : Function.Injective f := by
      intro u v hv
      by_cases hu : u.val = y.val <;> by_cases hv' : v.val = y.val
      · exact Subtype.ext (hu.trans hv'.symm)
      · simp [f,hu,hv'] at hv
      · simp [f,hu,hv'] at hv
      · simp [f,hu,hv'] at hv
        exact Subtype.ext (congrArg (fun w : D.Pred a y.val => w.val) hv)
    exact (Infinite.of_injective f hf).false
  let next (y : {u // D.R u a}) := Classical.choose (habove y)
  have hnext (y : {u // D.R u a}) : D.Coh y.val (next y).val :=
    Classical.choose_spec (habove y)
  let f : ℕ → {u // D.R u a} := fun n => Nat.rec (Classical.choice (inferInstance : Nonempty {u // D.R u a})) (fun _ y => next y) n
  have hstep (n : ℕ) : D.Coh (f n).val (f (n+1)).val := hnext (f n)
  have hlt {n m : ℕ} (h : n < m) : D.Coh (f n).val (f m).val := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases he : n = m
      · subst m; exact hstep n
      · exact hw.2.1 _ _ _ (f n).property (f m).property (f (m+1)).property
          (ih (by omega)) (hstep m)
  have hf : Function.Injective f := by
    intro n m he
    by_contra hh
    rcases lt_or_gt_of_ne hh with h|h
    · have hself : D.Coh (f m).val (f m).val := by
        have hnm := hlt h
        rwa [he] at hnm
      exact hw.1.asymmetric (f m) (f m) hself hself
    · have hself : D.Coh (f n).val (f n).val := by
        have hmn := hlt h
        rwa [← he] at hmn
      exact hw.1.asymmetric (f n) (f n) hself hself
  intro n
  let g : Fin (n+1) → D.Pred a (f (n+1)).val := fun k =>
    ⟨(f k).val,(f k).property,hlt k.isLt⟩
  refine ⟨(f (n+1)).val,(f (n+1)).property,⟨g,?_⟩⟩
  intro k l he
  apply Fin.ext
  apply hf
  apply Subtype.ext
  exact congrArg (fun u : D.Pred a (f (n+1)).val => u.val) he

/-- Every externally well-ordered represented subset of each tier is finite. -/
theorem Data.well_order_finite (i : ℤ) (a : M)
    (ha : ∀ y, D.R y a → D.R y (D.N (.tier i)))
    (hw : D.WellOrdered a) : Finite {y // D.R y a} := by
  classical
  have aux (b : M) (hb : ∀ y, D.R y b → D.R y (D.N (.tier i)))
      (hw : D.WellOrdered b) (hfin : ∀ y, D.R y b → Finite (D.Pred b y)) :
      Finite {y // D.R y b} := by
    by_contra h
    have hi : Infinite {y // D.R y b} := not_finite_iff_infinite.1 h
    exact D.no_unbounded_pred i b hb hfin (D.unbounded_of_infinite b hw hfin hi)
  apply aux a ha hw
  intro y hy
  have h := hw.1.induction (C := fun y : {u // D.R u a} => Finite (D.Pred a y.val))
    (a := ⟨y,hy⟩)
    (fun z ih => by
      obtain ⟨c,hc⟩ := D.inter_exists a (D.F z.val)
      have hf := aux c (fun u hu => ha u ((hc _).1 hu).1)
        (D.wellOrdered_inter hw z.property hc) (fun u hu => by
          letI := ih ⟨u,((hc _).1 hu).1⟩ ((hc _).1 hu).2
          let e := D.pred_equiv_restrict hw z.property hu hc
          exact Finite.of_injective e e.injective)
      letI := hf
      let e := D.inter_equiv hc
      exact Finite.of_injective e.symm e.symm.injective)
  exact h


abbrev Data.Tier (i : ℤ) := {x // D.R x (D.N (.tier i))}

def Data.E (i : ℤ) (x y : D.Tier i) := D.Coh x.val y.val

theorem Data.E_ext (i : ℤ) (x y : D.Tier i)
    (h : ∀ u : D.Tier i, D.E i u x ↔ D.E i u y) : x = y := by
  have hx := D.holds (.range i) x.val x.property
  have hy := D.holds (.range i) y.val y.property
  have hm (u : M) : D.R u (D.F x.val) ↔ D.R u (D.F y.val) := by
    constructor
    · intro hu
      exact (h ⟨u,by simpa using D.member_prior hx hu⟩).1 hu
    · intro hu
      exact (h ⟨u,by simpa using D.member_prior hy hu⟩).2 hu
  apply Subtype.ext
  apply D.holds (.inject i) x.val y.val
  refine ⟨x.property,y.property,?_⟩
  by_cases hn : ∃ u, D.R u (D.F x.val)
  · exact D.holds .ext _ _ ⟨hn,hm⟩
  · have he₁ : D.F x.val = D.N (.marker (i+1)) :=
      ((D.holds (.power i) _).1 hx).resolve_left (fun h => hn h.1)
    have he₂ : D.F y.val = D.N (.marker (i+1)) :=
      ((D.holds (.power i) _).1 hy).resolve_left (fun h => hn ⟨_,(hm _).2 h.1.choose_spec⟩)
    exact he₁.trans he₂.symm

def Data.eZero (i : ℤ) : D.Tier i := ⟨D.N (.marker i),D.holds (.marker i)⟩

theorem Data.eZero_mem (i : ℤ) (x : D.Tier i) : ¬ D.E i x (D.eZero i) := by
  intro h
  obtain ⟨u,hu,_⟩ := (D.holds (.coherence i) _ (D.eZero i).property _).1 h
  exact D.holds (.empty i) ⟨u,hu⟩

theorem Data.eSucc_exists (i : ℤ) (x : D.Tier i) :
    ∃ y : D.Tier i, ∀ u : D.Tier i, D.E i u y ↔ D.E i u x ∨ u = x := by
  let b := D.adj (D.F x.val) x.val
  have hb : D.R b (D.N (.tier (i+1))) := by
    apply (D.holds (.power i) _).2
    refine Or.inl ⟨⟨x.val,(D.adj_mem _ _ _).2 (Or.inr rfl)⟩,?_⟩
    intro u hu
    rcases (D.adj_mem _ _ _).1 hu with h|h
    · simpa using D.member_prior (D.holds (.range i) x.val x.property) h
    · exact h.symm ▸ x.property
  obtain ⟨y,hy,he⟩ := D.holds (.surject i) b hb
  refine ⟨⟨y,hy⟩,?_⟩
  intro u
  change D.R u.val (D.F y) ↔ D.R u.val (D.F x.val) ∨ u = x
  rw [he,D.adj_mem]
  exact or_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩

noncomputable def Data.eSucc (i : ℤ) (x : D.Tier i) : D.Tier i :=
  Classical.choose (D.eSucc_exists i x)

theorem Data.eSucc_mem (i : ℤ) (x u : D.Tier i) :
    D.E i u (D.eSucc i x) ↔ D.E i u x ∨ u = x :=
  Classical.choose_spec (D.eSucc_exists i x) u

noncomputable def Data.ordCode (i : ℤ) : ℕ → D.Tier i
  | 0 => D.eZero i
  | n+1 => D.eSucc i (ordCode i n)

theorem Data.ordCode_mem (i : ℤ) (n : ℕ) (u : D.Tier i) :
    D.E i u (D.ordCode i n) ↔ ∃ k < n, u = D.ordCode i k := by
  induction n with
  | zero => simp [Data.ordCode,D.eZero_mem]
  | succ n ih =>
    rw [Data.ordCode,D.eSucc_mem,ih]
    constructor
    · rintro (⟨k,hk,rfl⟩|rfl)
      · exact ⟨k,by omega,rfl⟩
      · exact ⟨n,by omega,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      by_cases h : k < n
      · exact Or.inl ⟨k,h,rfl⟩
      · exact Or.inr (congrArg (D.ordCode i) (by omega))

theorem Data.ordCode_not_self (i : ℤ) (n : ℕ) :
    ¬ D.E i (D.ordCode i n) (D.ordCode i n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    obtain ⟨k,hk,he⟩ := (D.ordCode_mem i n _).1 h
    exact ih k hk (he ▸ h)

theorem Data.ordCode_inj (i : ℤ) : Function.Injective (D.ordCode i) := by
  intro n m he
  by_contra h
  rcases lt_or_gt_of_ne h with hn|hm
  · have hh := (D.ordCode_mem i m _).2 ⟨n,hn,rfl⟩
    exact D.ordCode_not_self i m (he ▸ hh)
  · have hh := (D.ordCode_mem i n _).2 ⟨m,hm,rfl⟩
    exact D.ordCode_not_self i n (he.symm ▸ hh)

theorem Data.ordCode_order (i : ℤ) (k n : ℕ) :
    D.E i (D.ordCode i k) (D.ordCode i n) ↔ k < n := by
  rw [D.ordCode_mem]
  exact ⟨fun ⟨j,hj,he⟩ => D.ordCode_inj i he ▸ hj,fun h => ⟨k,h,rfl⟩⟩

/-- The canonical ordinal of size n has exactly the strict order Fin n. -/
noncomputable def Data.ordCode_equiv (i : ℤ) (n : ℕ) :
    Fin n ≃ {u : D.Tier i // D.E i u (D.ordCode i n)} := by
  let f : Fin n → {u : D.Tier i // D.E i u (D.ordCode i n)} := fun k =>
    ⟨D.ordCode i k,(D.ordCode_order i k n).2 k.isLt⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro k l he
    exact Fin.ext (D.ordCode_inj i (congrArg Subtype.val he))
  · intro u
    obtain ⟨k,hk,he⟩ := (D.ordCode_mem i n u.val).1 u.property
    exact ⟨⟨k,hk⟩,Subtype.ext he.symm⟩

theorem Data.ordCode_equiv_order (i : ℤ) (n : ℕ) (k l : Fin n) :
    D.E i (D.ordCode_equiv i n k).val (D.ordCode_equiv i n l).val ↔ k < l :=
  D.ordCode_order i k l

/-- The canonical (transitive) notion singles out a unique representative of
each order type. The weak isomorphism-only notion need not do so. -/
def Data.Canonical (i : ℤ) (x : D.Tier i) : Prop :=
  (∀ y z : D.Tier i, D.E i y x → D.E i z y → D.E i z x) ∧
  D.WellOrdered (D.F x.val)

theorem Data.code_of_finite_transitive (i : ℤ) (x : D.Tier i)
    (ht : ∀ y z : D.Tier i, D.E i y x → D.E i z y → D.E i z x)
    (hf : Finite {u : D.Tier i // D.E i u x})
    (hc : ∀ y : D.Tier i, D.E i y x → ∃ n, y = D.ordCode i n) :
    ∃ n, x = D.ordCode i n := by
  classical
  letI := hf
  have hm : ∃ n, ¬ D.E i (D.ordCode i n) x := by
    by_contra h
    push_neg at h
    let f : ℕ → {u : D.Tier i // D.E i u x} := fun n => ⟨D.ordCode i n,h n⟩
    exact (Infinite.of_injective f (fun a b he => D.ordCode_inj i (congrArg Subtype.val he))).false
  let n := Nat.find hm
  have hnm : ¬ D.E i (D.ordCode i n) x := Nat.find_spec hm
  have hbefore (k : ℕ) : D.E i (D.ordCode i k) x ↔ k < n := by
    constructor
    · intro h
      by_contra hh
      by_cases he : k = n
      · exact hnm (he ▸ h)
      · exact hnm (ht _ _ h ((D.ordCode_order i n k).2 (by omega)))
    · intro h
      exact not_not.mp (fun hn => (Nat.not_lt_of_ge (Nat.find_min' hm hn)) h)
  refine ⟨n,D.E_ext i x _ ?_⟩
  intro y
  rw [D.ordCode_mem]
  constructor
  · intro hy
    obtain ⟨k,rfl⟩ := hc y hy
    exact ⟨k,(hbefore k).1 hy,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    exact (hbefore k).2 hk


def Data.extensionEquiv (i : ℤ) (x : D.Tier i) :
    {u : D.Tier i // D.E i u x} ≃ {u // D.R u (D.F x.val)} where
  toFun u := ⟨u.val.val,u.property⟩
  invFun u := ⟨⟨u.val,by
    simpa using D.member_prior (D.holds (.range i) x.val x.property) u.property⟩,u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Data.ordCode_canonical (i : ℤ) (n : ℕ) :
    D.Canonical i (D.ordCode i n) := by
  constructor
  · intro y z hy hz
    obtain ⟨k,hk,rfl⟩ := (D.ordCode_mem i n _).1 hy
    obtain ⟨l,hl,rfl⟩ := (D.ordCode_mem i k _).1 hz
    exact (D.ordCode_order i l n).2 (lt_trans hl hk)
  · let a := D.F (D.ordCode i n).val
    let e := (D.ordCode_equiv i n).trans (D.extensionEquiv i (D.ordCode i n))
    have he (k l : Fin n) : D.Coh (e k).val (e l).val ↔ k < l :=
      D.ordCode_equiv_order i n k l
    have hrel (x y : {u // D.R u a}) :
        D.Coh x.val y.val ↔ e.symm x < e.symm y := by
      have h := he (e.symm x) (e.symm y)
      simpa [e.apply_symm_apply] using h
    refine ⟨?_,?_,?_⟩
    · apply WellFounded.mono (InvImage.wf e.symm wellFounded_lt)
      intro x y h
      exact (hrel x y).1 h
    · intro x y z hx hy hz hxy hyz
      exact (hrel ⟨x,hx⟩ ⟨z,hz⟩).2
        (lt_trans ((hrel ⟨x,hx⟩ ⟨y,hy⟩).1 hxy) ((hrel ⟨y,hy⟩ ⟨z,hz⟩).1 hyz))
    · intro x y hx hy hne
      have he' : e.symm ⟨x,hx⟩ ≠ e.symm ⟨y,hy⟩ := fun h =>
        hne (congrArg Subtype.val (e.symm.injective h))
      exact (lt_or_gt_of_ne he').imp ((hrel ⟨x,hx⟩ ⟨y,hy⟩).2) ((hrel ⟨y,hy⟩ ⟨x,hx⟩).2)

theorem Data.canonical_iff_code (i : ℤ) (x : D.Tier i) :
    D.Canonical i x ↔ ∃ n, x = D.ordCode i n := by
  constructor
  · intro hc
    have hsub (u : M) (hu : D.R u (D.F x.val)) : D.R u (D.N (.tier i)) := by
      simpa using D.member_prior (D.holds (.range i) x.val x.property) hu
    letI := D.well_order_finite i (D.F x.val) hsub hc.2
    have hf : Finite {u : D.Tier i // D.E i u x} :=
      Finite.of_injective (D.extensionEquiv i x) (D.extensionEquiv i x).injective
    apply D.code_of_finite_transitive i x hc.1 hf
    intro y hy
    let a := D.F x.val
    let T := {u // D.R u a}
    let lift (z : T) : D.Tier i := ⟨z.val,hsub z.val z.property⟩
    have h (z : T) : ∃ n, lift z = D.ordCode i n := by
      induction z using hc.2.1.induction with
      | h z ih =>
        have hz : D.E i (lift z) x := z.property
        have ht (u v : D.Tier i) (hu : D.E i u (lift z)) (hv : D.E i v u) :
            D.E i v (lift z) := by
          have hu' := hc.1 _ _ hz hu
          have hv' := hc.1 _ _ hu' hv
          exact hc.2.2.1 _ _ _ hv' hu' hz hv hu
        have hfin : Finite {u : D.Tier i // D.E i u (lift z)} := by
          let f : {u : D.Tier i // D.E i u (lift z)} → T :=
            fun u => ⟨u.val.val,hc.1 _ _ hz u.property⟩
          exact Finite.of_injective f (fun u v he =>
            Subtype.ext (Subtype.ext (congrArg (fun w : T => w.val) he)))
        apply D.code_of_finite_transitive i (lift z) ht hfin
        intro u hu
        exact ih ⟨u.val,hc.1 _ _ hz hu⟩ hu
    exact h ⟨y.val,hy⟩
  · rintro ⟨n,rfl⟩
    exact D.ordCode_canonical i n

/-- The external collection of all canonical coherent ordinals of a tier
is order-isomorphic to the ordinary natural numbers. -/
noncomputable def Data.canonicalEquiv (i : ℤ) :
    ℕ ≃ {x : D.Tier i // D.Canonical i x} := by
  let f : ℕ → {x : D.Tier i // D.Canonical i x} :=
    fun n => ⟨D.ordCode i n,D.ordCode_canonical i n⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro n m he
    exact D.ordCode_inj i (congrArg Subtype.val he)
  · intro x
    obtain ⟨n,he⟩ := (D.canonical_iff_code i x.val).1 x.property
    exact ⟨n,Subtype.ext he.symm⟩

theorem Data.canonicalEquiv_order (i : ℤ) (n m : ℕ) :
    D.E i (D.canonicalEquiv i n).val (D.canonicalEquiv i m).val ↔ n < m :=
  D.ordCode_order i n m

/-- There is no ambient set whose extension is exactly the external
collection of canonical coherent ordinals at a tier. -/
theorem Data.no_set_of_canonical (i : ℤ) (a : M)
    (ha : ∀ u, D.R u a ↔ ∃ x : D.Tier i, u = x.val ∧ D.Canonical i x) : False := by
  classical
  let e := D.canonicalEquiv i
  let f : ℕ → {u // D.R u a} :=
    fun n => ⟨(e n).val.val,(ha _).2 ⟨(e n).val,rfl,(e n).property⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro n m he
      apply e.injective
      exact Subtype.ext (Subtype.ext (congrArg (fun w : {u // D.R u a} => w.val) he))
    · intro u
      obtain ⟨x,hx,hc⟩ := (ha _).1 u.property
      obtain ⟨n,hn⟩ := e.surjective ⟨x,hc⟩
      exact ⟨n,Subtype.ext (show (f n).val = u.val by
        change (e n).val.val = u.val
        rw [hn]
        exact hx.symm)⟩
  let q := Equiv.ofBijective f hf
  have hrel (x y : {u // D.R u a}) : D.Coh x.val y.val ↔ q.symm x < q.symm y := by
    have he (n m : ℕ) : D.Coh (q n).val (q m).val ↔ n < m :=
      D.canonicalEquiv_order i n m
    simpa using he (q.symm x) (q.symm y)
  have hw : D.WellOrdered a := by
    refine ⟨?_,?_,?_⟩
    · apply WellFounded.mono (InvImage.wf q.symm Nat.lt_wfRel.wf)
      intro x y h
      exact (hrel x y).1 h
    · intro x y z hx hy hz hxy hyz
      exact (hrel ⟨x,hx⟩ ⟨z,hz⟩).2
        (lt_trans ((hrel ⟨x,hx⟩ ⟨y,hy⟩).1 hxy) ((hrel ⟨y,hy⟩ ⟨z,hz⟩).1 hyz))
    · intro x y hx hy hne
      have he' : q.symm ⟨x,hx⟩ ≠ q.symm ⟨y,hy⟩ := fun h =>
        hne (congrArg Subtype.val (q.symm.injective h))
      exact (lt_or_gt_of_ne he').imp ((hrel ⟨x,hx⟩ ⟨y,hy⟩).2) ((hrel ⟨y,hy⟩ ⟨x,hx⟩).2)
  letI := D.well_order_finite i a (fun u hu => by
    obtain ⟨x,rfl,_⟩ := (ha _).1 hu
    exact x.property) hw
  exact (Infinite.of_injective f hf.injective).false

/-- The exact isomorphism-only formulation for an object of a tier:
if its coherent extension is externally well-ordered, it is finite. -/
theorem Data.coherent_ordinal_finite (i : ℤ) (x : D.Tier i)
    (hw : D.WellOrdered (D.F x.val)) : Finite {u : D.Tier i // D.E i u x} := by
  have hsub (u : M) (hu : D.R u (D.F x.val)) : D.R u (D.N (.tier i)) := by
    simpa using D.member_prior (D.holds (.range i) x.val x.property) hu
  letI := D.well_order_finite i (D.F x.val) hsub hw
  exact Finite.of_injective (D.extensionEquiv i x) (D.extensionEquiv i x).injective

/-- A singleton of a canonical ordinal exists at the same coherent tier. -/
theorem Data.eSingleton_exists (i : ℤ) (z : D.Tier i) :
    ∃ x : D.Tier i, ∀ u : D.Tier i, D.E i u x ↔ u = z := by
  let b := sing D.hasPairs z.val
  have hb : D.R b (D.N (.tier (i+1))) :=
    (D.holds (.power i) _).2 (Or.inl
      ⟨⟨z.val,(sing_mem D.hasPairs _ _).2 rfl⟩,
        fun u hu => ((sing_mem D.hasPairs _ _).1 hu).symm ▸ z.property⟩)
  obtain ⟨x,hx,he⟩ := D.holds (.surject i) b hb
  refine ⟨⟨x,hx⟩,?_⟩
  intro u
  change D.R u.val (D.F x) ↔ u = z
  rw [he]
  rw [show D.R u.val b ↔ u.val = z.val from sing_mem D.hasPairs z.val u.val]
  exact ⟨Subtype.ext,congrArg Subtype.val⟩

theorem Data.singleton_well_ordered (i : ℤ) (z x : D.Tier i)
    (hz : ¬ D.E i z z)
    (hx : ∀ u : D.Tier i, D.E i u x ↔ u = z) :
    D.WellOrdered (D.F x.val) := by
  have hval (u : M) (hu : D.R u (D.F x.val)) : u = z.val := by
    have ht : D.R u (D.N (.tier i)) := by
      simpa using D.member_prior (D.holds (.range i) x.val x.property) hu
    exact congrArg Subtype.val ((hx ⟨u,ht⟩).1 hu)
  have hn (u v : M) (hu : D.R u (D.F x.val)) (hv : D.R v (D.F x.val)) :
      ¬ D.Coh u v := by
    rw [hval u hu,hval v hv]
    exact hz
  refine ⟨⟨fun u => Acc.intro u (fun v h => False.elim (hn _ _ v.property u.property h))⟩,?_,?_⟩
  · intro u v w hu hv hw h
    exact False.elim (hn _ _ hu hv h)
  · intro u v hu hv hne
    exact False.elim (hne ((hval _ hu).trans (hval _ hv).symm))

/-- Under the weaker isomorphism-only definition the representatives
are not even linearly ordered by coherent membership. -/
theorem Data.weak_ordinal_not_linear (i : ℤ) :
    ∃ x y : D.Tier i, x ≠ y ∧
      D.WellOrdered (D.F x.val) ∧ D.WellOrdered (D.F y.val) ∧
      ¬ D.E i x y ∧ ¬ D.E i y x := by
  let z := D.ordCode i 2
  let w := D.ordCode i 3
  obtain ⟨x,hx⟩ := D.eSingleton_exists i z
  obtain ⟨y,hy⟩ := D.eSingleton_exists i w
  have hne : z ≠ w := fun he => (by decide : (2 : ℕ) ≠ 3) (D.ordCode_inj i he)
  have hnot (v u : D.Tier i) (hv : ∀ t : D.Tier i, D.E i t v ↔ t = u)
      (n : ℕ) (hn : 1 < n) : v ≠ D.ordCode i n := by
    intro he
    have h0 : D.E i (D.ordCode i 0) v := he.symm ▸ (D.ordCode_order i 0 n).2 (by omega)
    have h1 : D.E i (D.ordCode i 1) v := he.symm ▸ (D.ordCode_order i 1 n).2 hn
    exact (by decide : (0 : ℕ) ≠ 1) (D.ordCode_inj i (((hv _).1 h0).trans ((hv _).1 h1).symm))
  refine ⟨x,y,?_,D.singleton_well_ordered i z x (D.ordCode_not_self i 2) hx,
    D.singleton_well_ordered i w y (D.ordCode_not_self i 3) hy,?_,?_⟩
  · intro he
    exact hne ((hy z).1 (he ▸ (hx z).2 rfl))
  · intro h
    exact hnot x z hx 3 (by decide) ((hy _).1 h)
  · intro h
    exact hnot y w hy 2 (by decide) ((hx _).1 h)

end StrictHomogeneity.RealEmpty.IntegerHierarchy
#print axioms StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.no_unbounded_finite
#print axioms StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.well_order_finite
#print axioms StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.ordCode_equiv_order
#print axioms StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.canonicalEquiv_order
#print axioms StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.canonical_iff_code
#print axioms StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.no_set_of_canonical
#print axioms StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.coherent_ordinal_finite
#print axioms StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.weak_ordinal_not_linear
