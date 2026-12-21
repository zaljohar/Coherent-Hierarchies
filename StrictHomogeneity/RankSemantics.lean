import StrictHomogeneity.MarkedRank
import StrictHomogeneity.InternalRecursion

/-! Semantic audit of the pure rank formula. No external well-foundedness
of the membership relation of a (possibly nonstandard) model is assumed. -/
namespace StrictHomogeneity.Marked.Rank
open FirstOrder Language
variable {M : Type} {E : M → M → Prop}

def Sub (E : M → M → Prop) (a b : M) := ∀ x, E x a → E x b
def Trans (E : M → M → Prop) (a : M) := ∀ x, E x a → Sub E x a
def IsOrdinal (E : M → M → Prop) (a : M) :=
  Trans E a ∧ (∀ x, E x a → Trans E x) ∧
  ∀ x, E x a → ∀ y, E y a → x = y ∨ E x y ∨ E y x
def IsPair (E : M → M → Prop) (a b c : M) :=
  ∀ x, E x c ↔ x = a ∨ x = b
def IsOrdered (E : M → M → Prop) (a b c : M) :=
  ∃ s t, IsPair E a a s ∧ IsPair E a b t ∧ IsPair E s t c
def Edge (E : M → M → Prop) (f i v : M) :=
  ∃ c, IsOrdered E i v c ∧ E c f
def IsGraph (E : M → M → Prop) (f I : M) :=
  (∀ c, E c f → ∃ i, E i I ∧ ∃ v, IsOrdered E i v c) ∧
  ∀ i, E i I → ∃ v, ∀ z, Edge E f i z ↔ z = v
def HierarchyStep (E : M → M → Prop) (f i v : M) :=
  ∀ x, E x v ↔ ∃ j, E j i ∧ ∃ u, Edge E f j u ∧ Sub E x u
def History (E : M → M → Prop) (f I : M) :=
  IsOrdinal E I ∧ IsGraph E f I ∧
  ∀ i, E i I → ∀ v, Edge E f i v → HierarchyStep E f i v
def Level (E : M → M → Prop) (α V : M) :=
  ∃ I f, E α I ∧ History E f I ∧ Edge E f α V

@[simp] theorem wk_eval {n} (a : A n) (w : Fin n → M) (x : M) :
    (wk a).eval Empty.elim (Fin.snoc w x) = a.eval Empty.elim w := by
  cases a <;> simp [wk, Atom.rename, Atom.eval]
@[simp] theorem last_eval {n} (w : Fin n → M) (x : M) :
    (last : A (n+1)).eval Empty.elim (Fin.snoc w x) = x := by
  simp [last, Atom.eval]
@[simp] theorem eval_disj {n} (p q : F n) (w : Fin n → M) :
    (disj p q).eval E Empty.elim w ↔ p.eval E Empty.elim w ∨ q.eval E Empty.elim w := by
  classical
  simp [disj, Fml.eval]
  tauto
@[simp] theorem eval_ball {n} (a : A n) (p : F (n+1)) (w : Fin n → M) :
    (ball a p).eval E Empty.elim w ↔
    ∀ x, E x (a.eval Empty.elim w) → p.eval E Empty.elim (Fin.snoc w x) := by
  simp [ball, Fml.eval]
@[simp] theorem eval_bex {n} (a : A n) (p : F (n+1)) (w : Fin n → M) :
    (bex a p).eval E Empty.elim w ↔
    ∃ x, E x (a.eval Empty.elim w) ∧ p.eval E Empty.elim (Fin.snoc w x) := by
  simp only [bex, Fml.eval_ex, Fml.eval_conj, Fml.eval, wk_eval, last_eval]
@[simp] theorem eval_subF {n} (a b : A n) (w : Fin n → M) :
    (subF a b).eval E Empty.elim w ↔ Sub E (a.eval Empty.elim w) (b.eval Empty.elim w) := by
  simp only [subF, eval_ball, Fml.eval, wk_eval, last_eval, Sub]
@[simp] theorem eval_transF {n} (a : A n) (w : Fin n → M) :
    (transF a).eval E Empty.elim w ↔ Trans E (a.eval Empty.elim w) := by
  simp only [transF, eval_ball, eval_subF, wk_eval, last_eval, Trans]
@[simp] theorem eval_ordinalF {n} (a : A n) (w : Fin n → M) :
    (ordinalF a).eval E Empty.elim w ↔ IsOrdinal E (a.eval Empty.elim w) := by
  simp only [ordinalF, Fml.eval_conj, eval_transF, eval_ball, eval_disj,
    Fml.eval, wk_eval, last_eval, IsOrdinal]
@[simp] theorem eval_pairF {n} (a b c : A n) (w : Fin n → M) :
    (pairF a b c).eval E Empty.elim w ↔ IsPair E (a.eval Empty.elim w) (b.eval Empty.elim w) (c.eval Empty.elim w) := by
  simp only [pairF, Fml.eval, Fml.eval_iff', eval_disj, wk_eval, last_eval, IsPair]
@[simp] theorem eval_orderedF {n} (a b c : A n) (w : Fin n → M) :
    (orderedF a b c).eval E Empty.elim w ↔ IsOrdered E (a.eval Empty.elim w) (b.eval Empty.elim w) (c.eval Empty.elim w) := by
  simp only [orderedF, Fml.eval_ex, Fml.eval_conj, eval_pairF, wk_eval, last_eval, IsOrdered]
@[simp] theorem eval_edgeF {n} (f i v : A n) (w : Fin n → M) :
    (edgeF f i v).eval E Empty.elim w ↔ Edge E (f.eval Empty.elim w) (i.eval Empty.elim w) (v.eval Empty.elim w) := by
  simp only [edgeF, Fml.eval_ex, Fml.eval_conj, eval_orderedF, Fml.eval, wk_eval, last_eval, Edge]
@[simp] theorem eval_graphF {n} (f I : A n) (w : Fin n → M) :
    (graphF f I).eval E Empty.elim w ↔ IsGraph E (f.eval Empty.elim w) (I.eval Empty.elim w) := by
  simp only [graphF, Fml.eval_conj, eval_ball, eval_bex, Fml.eval_ex, eval_orderedF,
    Fml.eval_iff', eval_edgeF, Fml.eval, wk_eval, last_eval, IsGraph]
@[simp] theorem eval_nextF {n} (f i v : A n) (w : Fin n → M) :
    (nextF f i v).eval E Empty.elim w ↔ HierarchyStep E (f.eval Empty.elim w) (i.eval Empty.elim w) (v.eval Empty.elim w) := by
  simp only [nextF, Fml.eval, Fml.eval_iff', eval_bex, Fml.eval_ex, Fml.eval_conj,
    eval_edgeF, eval_subF, wk_eval, last_eval, HierarchyStep]
@[simp] theorem eval_historyF {n} (f I : A n) (w : Fin n → M) :
    (historyF f I).eval E Empty.elim w ↔ History E (f.eval Empty.elim w) (I.eval Empty.elim w) := by
  simp only [historyF, Fml.eval_conj, eval_ordinalF, eval_graphF, eval_ball,
    Fml.eval, eval_edgeF, eval_nextF, wk_eval, last_eval, History]
@[simp] theorem eval_levelF {n} (α V : A n) (w : Fin n → M) :
    (levelF α V).eval E Empty.elim w ↔ Level E (α.eval Empty.elim w) (V.eval Empty.elim w) := by
  simp only [levelF, Fml.eval_ex, Fml.eval_conj, Fml.eval, eval_historyF, eval_edgeF,
    wk_eval, last_eval, Level]

theorem rankCmp_eval (x y : M) :
    rankCmp.eval E Empty.elim ![x,y] ↔ ∃ α V, Level E α V ∧ E x V ∧ ¬ E y V := by
  simp [rankCmp, Fml.eval_ex, Fml.eval_conj, eval_levelF, Fml.eval, Atom.eval, Fin.snoc]


open CoherentTagged

def Foundation (E : M → M → Prop) :=
  ∀ a, (∃ x, E x a) → ∃ y, E y a ∧ ∀ z, E z y → ¬ E z a

theorem ordinal_member {a b : M} (ha : IsOrdinal E a) (hb : E b a) :
    IsOrdinal E b := by
  refine ⟨ha.2.1 b hb, ?_, ?_⟩
  · intro x hx
    exact ha.2.1 x (ha.1 b hb x hx)
  · intro x hx y hy
    exact ha.2.2 x (ha.1 b hb x hx) y (ha.1 b hb y hy)

theorem no_self (hp : DefinableMaps.HasPairs E) (hf : Foundation E) (x : M) :
    ¬ E x x :=
  DefinableMaps.no_self_of_foundation hp (DefinableMaps.eval_foundationSentence.2 hf) x

/-- A minimal element of the difference of two sets by internal Foundation. -/
theorem difference_min (hs : PureSeparation E) (hf : Foundation E) {a b : M}
    (h : ∃ x, E x a ∧ ¬ E x b) :
    ∃ p, E p a ∧ ¬ E p b ∧ ∀ z, E z p → E z a → E z b := by
  classical
  let φ : Fml Empty 2 := (Fml.mem (.var 1) (.var 0)).neg
  obtain ⟨d,hd⟩ := hs 1 φ a ![b]
  have hd' (x : M) : E x d ↔ E x a ∧ ¬ E x b := by
    simpa [φ, Fml.eval, Atom.eval] using hd x
  obtain ⟨x,hx⟩ := h
  obtain ⟨p,hp,hmin⟩ := hf d ⟨x,(hd' x).2 hx⟩
  refine ⟨p,(hd' p).1 hp |>.1,(hd' p).1 hp |>.2,?_⟩
  intro z hz hza
  by_contra hzb
  exact hmin z hz ((hd' z).2 ⟨hza,hzb⟩)

theorem min_difference_extension {a b p : M} (ha : IsOrdinal E a) (hb : IsOrdinal E b)
    (hp : E p a) (hpb : ¬ E p b)
    (hmin : ∀ z, E z p → E z a → E z b) :
    ∀ z, E z p ↔ E z a ∧ E z b := by
  intro z
  constructor
  · intro hz
    have hza := ha.1 p hp z hz
    exact ⟨hza,hmin z hz hza⟩
  · rintro ⟨hza,hzb⟩
    rcases ha.2.2 z hza p hp with h|h|h
    · exact False.elim (hpb (h ▸ hzb))
    · exact h
    · exact False.elim (hpb (hb.1 z hzb p h))

theorem ordinal_linear (he : Extensional E) (hs : PureSeparation E) (hf : Foundation E)
    {a b : M} (ha : IsOrdinal E a) (hb : IsOrdinal E b) :
    a = b ∨ E a b ∨ E b a := by
  classical
  by_cases hab : Sub E a b
  · by_cases hba : Sub E b a
    · exact Or.inl (he a b fun z => ⟨hab z,hba z⟩)
    · have hx : ∃ x, E x b ∧ ¬ E x a := by
        unfold Sub at hba
        push_neg at hba
        exact hba
      obtain ⟨p,hp,hpa,hmin⟩ := difference_min hs hf hx
      have h := min_difference_extension hb ha hp hpa hmin
      have hpa' : p = a := he p a fun z => (h z).trans ⟨And.right,fun hz => ⟨hab z hz,hz⟩⟩
      exact Or.inr (Or.inl (hpa' ▸ hp))
  · have hxa : ∃ x, E x a ∧ ¬ E x b := by
      unfold Sub at hab
      push_neg at hab
      exact hab
    obtain ⟨p,hp,hpb,hmin⟩ := difference_min hs hf hxa
    have hp' := min_difference_extension ha hb hp hpb hmin
    by_cases hba : Sub E b a
    · have hpb' : p = b := he p b fun z => (hp' z).trans ⟨And.right,fun hz => ⟨hba z hz,hz⟩⟩
      exact Or.inr (Or.inr (hpb' ▸ hp))
    · have hxb : ∃ x, E x b ∧ ¬ E x a := by
        unfold Sub at hba
        push_neg at hba
        exact hba
      obtain ⟨q,hq,hqa,hminq⟩ := difference_min hs hf hxb
      have hq' := min_difference_extension hb ha hq hqa hminq
      have hpq : p = q := he p q fun z => (hp' z).trans ((and_comm).trans (hq' z).symm)
      exact False.elim (hpb (hpq.symm ▸ hq))

/-- Ordinary cumulative rank: least ordinal whose level contains every
member of the object. Independent of the comparator. -/
def RankOf (E : M → M → Prop) (x r : M) :=
  ∃ V, Level E r V ∧ Sub E x V ∧
    ∀ β, E β r → ∀ W, Level E β W → ¬ Sub E x W

theorem level_ordinal {α V : M} (h : Level E α V) : IsOrdinal E α := by
  obtain ⟨I,f,hα,hf,_⟩ := h
  exact ordinal_member hf.1 hα

/-- Histories agree on their overlap by pure Separation and Foundation. -/
theorem histories_agree (he : Extensional E) (hs : PureSeparation E) (hfnd : Foundation E)
    {f g I J : M} (hf : History E f I) (hg : History E g J)
    {i u v : M} (hi : E i I) (hj : E i J)
    (hu : Edge E f i u) (hv : Edge E g i v) : u = v := by
  classical
  let φ : Fml Empty 4 := (Fml.mem (.var 3) (.var 2)).conj
    (.ex (.ex ((edgeF (.var 0) (.var 3) (.var 4)).conj
      ((edgeF (.var 1) (.var 3) (.var 5)).conj
        (Fml.equal (.var 4) (.var 5)).neg))))
  obtain ⟨d,hd⟩ := hs 3 φ I ![f,g,J]
  have hd' (t : M) : E t d ↔ E t I ∧ E t J ∧
      ∃ a b, Edge E f t a ∧ Edge E g t b ∧ a ≠ b := by
    simpa [φ, Fml.eval_conj, Fml.eval_ex, Fml.eval, Atom.eval, Fin.snoc] using hd t
  by_contra huv
  obtain ⟨k,hk,hmin⟩ := hfnd d ⟨i,(hd' i).2 ⟨hi,hj,u,v,hu,hv,huv⟩⟩
  obtain ⟨hkI,hkJ,a,b,ha,hb,hab⟩ := (hd' k).1 hk
  have agree (l : M) (hl : E l k) (s t : M) (hfs : Edge E f l s)
      (hgt : Edge E g l t) : s = t := by
    by_contra hne
    exact hmin l hl ((hd' l).2
      ⟨hf.1.1 k hkI l hl,hg.1.1 k hkJ l hl,s,t,hfs,hgt,hne⟩)
  apply hab
  apply he a b
  intro z
  rw [hf.2.2 k hkI a ha z,hg.2.2 k hkJ b hb z]
  constructor
  · rintro ⟨l,hl,s,hfs,hsub⟩
    obtain ⟨t,ht⟩ := hg.2.1.2 l (hg.1.1 k hkJ l hl)
    have hgt := (ht t).2 rfl
    exact ⟨l,hl,t,hgt,agree l hl s t hfs hgt ▸ hsub⟩
  · rintro ⟨l,hl,t,hgt,hsub⟩
    obtain ⟨s,hs'⟩ := hf.2.1.2 l (hf.1.1 k hkI l hl)
    have hfs := (hs' s).2 rfl
    exact ⟨l,hl,s,hfs,(agree l hl s t hfs hgt).symm ▸ hsub⟩

theorem level_unique (he : Extensional E) (hs : PureSeparation E) (hf : Foundation E)
    {α U V : M} (hU : Level E α U) (hV : Level E α V) : U = V := by
  obtain ⟨I,f,hi,hf',hu⟩ := hU
  obtain ⟨J,g,hj,hg',hv⟩ := hV
  exact histories_agree he hs hf hf' hg' hi hj hu hv

/-- Rank membership law without recursion on the external carrier. -/
theorem mem_level_iff (he : Extensional E) (hs : PureSeparation E) (hf : Foundation E)
    {x r α V : M} (hr : RankOf E x r) (hV : Level E α V) :
    E x V ↔ E r α := by
  obtain ⟨W,hW,hsub,hleast⟩ := hr
  obtain ⟨I,f,hα,hist,hfV⟩ := hV
  have hαord := ordinal_member hist.1 hα
  have hro := level_ordinal hW
  rw [hist.2.2 α hα V hfV x]
  constructor
  · rintro ⟨j,hj,U,hfU,hxU⟩
    have hjI := hist.1.1 α hα j hj
    have hU : Level E j U := ⟨I,f,hjI,hist,hfU⟩
    rcases ordinal_linear he hs hf hro (level_ordinal hU) with h|h|h
    · exact h.symm ▸ hj
    · exact hαord.1 j hj r h
    · exact False.elim (hleast j h U hU hxU)
  · intro h
    have hrI := hist.1.1 α hα r h
    obtain ⟨U,hU⟩ := hist.2.1.2 r hrI
    have hU' : Level E r U := ⟨I,f,hrI,hist,(hU U).2 rfl⟩
    exact ⟨r,h,U,(hU U).2 rfl,level_unique he hs hf hW hU' ▸ hsub⟩

/-- The exact syntax compares supplied ordinary ordinal ranks in arbitrary
models, not merely externally well-founded models. -/
theorem rankCmp_iff_rank_mem (he : Extensional E) (hs : PureSeparation E)
    (hf : Foundation E) (hp : DefinableMaps.HasPairs E)
    {x y r s : M} (hr : RankOf E x r) (hy : RankOf E y s) :
    rankCmp.eval E Empty.elim ![x,y] ↔ E r s := by
  rw [rankCmp_eval]
  constructor
  · rintro ⟨α,V,hV,hx,hyV⟩
    have h := (mem_level_iff he hs hf hr hV).1 hx
    have hy' : ¬ E s α := fun hh => hyV ((mem_level_iff he hs hf hy hV).2 hh)
    obtain ⟨W,hW,_,_⟩ := hr
    have hycopy := hy
    obtain ⟨U,hU,_,_⟩ := hycopy
    rcases ordinal_linear he hs hf (level_ordinal hW) (level_ordinal hU) with heq|hrs|hsr
    · exact False.elim (hy' (heq ▸ h))
    · exact hrs
    · exact False.elim (hy' ((level_ordinal hV).1 r h s hsr))
  · intro hrs
    have hycopy := hy
    obtain ⟨U,hU,_,_⟩ := hycopy
    exact ⟨s,U,hU,(mem_level_iff he hs hf hr hU).2 hrs,
      fun h => no_self hp hf s ((mem_level_iff he hs hf hy hU).1 h)⟩

theorem rankCmp_iff_rank_mem_of_ZF
    (hZF : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0)
    {x y r s : M} (hr : RankOf E x r) (hy : RankOf E y s) :
    rankCmp.eval E Empty.elim ![x,y] ↔ E r s := by
  have he : Extensional E := by
    simpa [extensionalitySentence, Fml.eval, Atom.eval, Fin.snoc, Extensional] using
      hZF _ ExactZF.Axiom.ext
  exact rankCmp_iff_rank_mem he
    (pureSeparation_of_axioms ExactZF.ZF (fun n φ => ExactZF.Axiom.separation n φ) hZF)
    (DefinableMaps.eval_foundationSentence.1 (hZF _ ExactZF.Axiom.foundation))
    (DefinableMaps.eval_pairingSentence.1 (hZF _ ExactZF.Axiom.pair)) hr hy


open DefinableMaps Untagged

variable (K : ZFKit E)

theorem ordered_iff (a b c : M) :
    IsOrdered E a b c ↔ c = ordered K.pair a b := by
  constructor
  · rintro ⟨s,t,hs,ht,hc⟩
    have h₁ := K.ext s (pair K.pair a a) (fun x => (hs x).trans (pair_mem K.pair a a x).symm)
    have h₂ := K.ext t (pair K.pair a b) (fun x => (ht x).trans (pair_mem K.pair a b x).symm)
    subst s; subst t
    exact K.ext _ _ fun x => (hc x).trans (pair_mem K.pair _ _ x).symm
  · rintro rfl
    exact ⟨_,_,pair_mem K.pair _ _,pair_mem K.pair _ _,pair_mem K.pair _ _⟩

theorem edge_iff (f i v : M) : Edge E f i v ↔ E (ordered K.pair i v) f := by
  simp [Edge, ordered_iff K]

theorem ordinal_succ {a : M} (ha : IsOrdinal E a) : IsOrdinal E (K.succ a) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx z hz
    rcases (K.succ_mem a x).1 hx with hx|rfl
    · exact (K.succ_mem a z).2 (Or.inl (ha.1 x hx z hz))
    · exact (K.succ_mem x z).2 (Or.inl hz)
  · intro x hx
    rcases (K.succ_mem a x).1 hx with hx|rfl
    · exact ha.2.1 x hx
    · exact ha.1
  · intro x hx y hy
    rcases (K.succ_mem a x).1 hx with hx|rfl <;>
      rcases (K.succ_mem _ y).1 hy with hy|rfl
    · exact ha.2.2 x hx y hy
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hy)
    · exact Or.inl rfl

variable (hZF : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0)

include hZF in
theorem replace_local (φ : Fml Empty 2) (a : M)
    (ht : ∀ x, E x a → ∃! y, φ.eval E Empty.elim ![x,y]) :
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ φ.eval E Empty.elim ![x,y] := by
  have hv (x y : M) : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) x) y = ![x,y] := by
    funext i; fin_cases i <;> rfl
  have h := (eval_closeAll _).1 (hZF _ (ExactZF.Axiom.replacement 0 φ))
    (Fin.snoc (Fin.elim0 : Fin 0 → M) a)
  have hh := (ExactZF.eval_localFunctional φ Fin.elim0 a).2 (fun x hx => by
    simpa only [hv] using ht x hx)
  simpa only [hv] using (ExactZF.eval_localConclusion φ Fin.elim0 a).1 (h hh)

include K hZF in
theorem level_step {a : M} (ha : IsOrdinal E a)
    (hprev : ∀ i, E i a → ∃ V, Level E i V) : ∃ V, Level E a V := by
  classical
  let φ : Fml Empty 2 := .ex ((levelF (.var 0) (.var 2)).conj
    (orderedF (.var 0) (.var 2) (.var 1)))
  have hφ (i c : M) : φ.eval E Empty.elim ![i,c] ↔
      ∃ V, Level E i V ∧ c = ordered K.pair i V := by
    simp [φ, Fml.eval_ex, Fml.eval_conj, Atom.eval, Fin.snoc, ordered_iff K]
  have hf : ∀ i, E i a → ∃! c, φ.eval E Empty.elim ![i,c] := by
    intro i hi
    obtain ⟨V,hV⟩ := hprev i hi
    refine ⟨ordered K.pair i V,(hφ _ _).2 ⟨V,hV,rfl⟩,?_⟩
    intro c hc
    obtain ⟨W,hW,rfl⟩ := (hφ _ _).1 hc
    rw [level_unique K.ext K.sep K.foundation hW hV]
  obtain ⟨f,hf⟩ := replace_local hZF φ a hf
  have hf' (c : M) : E c f ↔ ∃ i, E i a ∧ ∃ V, Level E i V ∧ c = ordered K.pair i V := by
    simp only [hf,hφ]
  have hedge (i V : M) : Edge E f i V ↔ E i a ∧ Level E i V := by
    rw [edge_iff K,hf']
    constructor
    · rintro ⟨j,hj,W,hW,heq⟩
      have hp : (i,V) = (j,W) := ordered_injective K.pair heq
      cases hp
      exact ⟨hj,hW⟩
    · rintro ⟨hi,hV⟩
      exact ⟨i,hi,V,hV,rfl⟩
  have hist : History E f a := by
    refine ⟨ha,⟨?_,?_⟩,?_⟩
    · intro c hc
      obtain ⟨i,hi,V,_,rfl⟩ := (hf' c).1 hc
      exact ⟨i,hi,V,(ordered_iff K _ _ _).2 rfl⟩
    · intro i hi
      obtain ⟨V,hV⟩ := hprev i hi
      exact ⟨V,fun z => (hedge i z).trans
        ⟨fun h => level_unique K.ext K.sep K.foundation h.2 hV,fun h => ⟨hi,h ▸ hV⟩⟩⟩
    · intro i hi V hV
      obtain ⟨J,g,hiJ,hg,hgV⟩ := (hedge i V).1 hV |>.2
      intro x
      rw [hg.2.2 i hiJ V hgV x]
      constructor
      · rintro ⟨j,hj,U,hgU,hsub⟩
        exact ⟨j,hj,U,(hedge j U).2 ⟨ha.1 i hi j hj,
          J,g,hg.1.1 i hiJ j hj,hg,hgU⟩,hsub⟩
      · rintro ⟨j,hj,U,hfU,hsub⟩
        have hjJ := hg.1.1 i hiJ j hj
        obtain ⟨W,hW⟩ := hg.2.1.2 j hjJ
        have he := level_unique K.ext K.sep K.foundation ((hedge j U).1 hfU).2
          ⟨J,g,hjJ,hg,(hW W).2 rfl⟩
        exact ⟨j,hj,W,(hW W).2 rfl,he ▸ hsub⟩
  -- Collect the powersets of the preceding values and take their union.
  let ψ : Fml Empty 2 := .ex ((levelF (.var 0) (.var 2)).conj
    (Fml.all ((Fml.mem (.var 3) (.var 1)).iff' (subF (.var 3) (.var 2)))))
  have hψ (i p : M) : ψ.eval E Empty.elim ![i,p] ↔
      ∃ V, Level E i V ∧ ∀ x, E x p ↔ Sub E x V := by
    simp [ψ, Fml.eval_ex, Fml.eval_conj, Fml.eval, Atom.eval, Fin.snoc]
  obtain ⟨ps,hps⟩ := replace_local hZF ψ a (by
    intro i hi
    obtain ⟨V,hV⟩ := hprev i hi
    obtain ⟨p,hp⟩ := K.power V
    refine ⟨p,(hψ i p).2 ⟨V,hV,hp⟩,?_⟩
    intro q hq
    obtain ⟨W,hW,hq⟩ := (hψ i q).1 hq
    have he := level_unique K.ext K.sep K.foundation hW hV
    exact K.ext q p fun x => (hq x).trans (he ▸ (hp x).symm))
  obtain ⟨V,hV⟩ := K.union ps
  have hstep : HierarchyStep E f a V := by
    intro x
    rw [hV]
    constructor
    · rintro ⟨p,hp,hxp⟩
      obtain ⟨i,hi,hφ⟩ := (hps p).1 hp
      obtain ⟨U,hU,hpU⟩ := (hψ i p).1 hφ
      exact ⟨i,hi,U,(hedge i U).2 ⟨hi,hU⟩,(hpU x).1 hxp⟩
    · rintro ⟨i,hi,U,hfU,hsub⟩
      obtain ⟨p,hp⟩ := K.power U
      exact ⟨p,(hps p).2 ⟨i,hi,(hψ i p).2 ⟨U,(hedge i U).1 hfU |>.2,hp⟩⟩,(hp x).2 hsub⟩
  let g := K.adj f (ordered K.pair a V)
  have hnew (i U : M) : Edge E g i U ↔ Edge E f i U ∨ (i = a ∧ U = V) := by
    rw [edge_iff K, K.adj_mem, edge_iff K]
    constructor
    · rintro (h|h)
      · exact Or.inl h
      · have hp : (i,U) = (a,V) := ordered_injective K.pair h
        cases hp; exact Or.inr ⟨rfl,rfl⟩
    · rintro (h|⟨rfl,rfl⟩)
      · exact Or.inl h
      · exact Or.inr rfl
  have hold (i U : M) (hi : E i a) : Edge E g i U ↔ Edge E f i U :=
    (hnew i U).trans ⟨fun h => h.elim id (fun h => False.elim (K.no_self a (h.1 ▸ hi))),Or.inl⟩
  have hlast (U : M) : Edge E g a U ↔ U = V := by
    rw [hnew,hedge]
    simp [K.no_self]
  refine ⟨V,K.succ a,g,(K.succ_mem a a).2 (Or.inr rfl),⟨ordinal_succ K ha,⟨?_,?_⟩,?_⟩,(hlast V).2 rfl⟩
  · intro c hc
    rcases (K.adj_mem f _ c).1 hc with hc|rfl
    · obtain ⟨i,hi,U,hc⟩ := hist.2.1.1 c hc
      exact ⟨i,(K.succ_mem a i).2 (Or.inl hi),U,hc⟩
    · exact ⟨a,(K.succ_mem a a).2 (Or.inr rfl),V,(ordered_iff K _ _ _).2 rfl⟩
  · intro i hi
    rcases (K.succ_mem a i).1 hi with hi|rfl
    · obtain ⟨U,hU⟩ := hist.2.1.2 i hi
      exact ⟨U,fun z => (hold i z hi).trans (hU z)⟩
    · exact ⟨V,hlast⟩
  · intro i hi U hgU x
    rcases (K.succ_mem a i).1 hi with hi|rfl
    · rw [hist.2.2 i hi U ((hold i U hi).1 hgU) x]
      exact exists_congr fun j => and_congr_right fun hj =>
        exists_congr fun W => and_congr ((hold j W (ha.1 i hi j hj)).symm) Iff.rfl
    · have he := (hlast U).1 hgU
      subst U
      rw [hstep x]
      exact exists_congr fun j => and_congr_right fun hj =>
        exists_congr fun W => and_congr ((hold j W hj).symm) Iff.rfl

include K hZF in
theorem level_exists {a : M} (ha : IsOrdinal E a) : ∃ V, Level E a V := by
  classical
  by_contra hn
  let φ : Fml Empty 1 := (Fml.ex (levelF (.var 0) (.var 1))).neg
  obtain ⟨b,hb⟩ := K.sep 0 φ (K.succ a) Fin.elim0
  have hb' (i : M) : E i b ↔ E i (K.succ a) ∧ ¬ ∃ V, Level E i V := by
    simpa [φ,Fml.eval_ex,Fml.eval,Atom.eval,Fin.snoc] using hb i
  obtain ⟨i,hi,hmin⟩ := K.foundation b ⟨a,(hb' a).2 ⟨(K.succ_mem a a).2 (Or.inr rfl),hn⟩⟩
  obtain ⟨hi',hni⟩ := (hb' i).1 hi
  have hord := ordinal_succ K ha
  apply hni
  apply level_step K hZF (ordinal_member hord hi')
  intro j hj
  by_contra hnj
  exact hmin j hj ((hb' j).2 ⟨hord.1 i hi' j hj,hnj⟩)


def boundF {n} (x r : A n) : F n :=
  .ex ((levelF (wk r) last).conj (subF (wk x) last))
def rankOfF {n} (x r : A n) : F n :=
  (boundF x r).conj (ball r (boundF (wk x) last).neg)

@[simp] theorem eval_boundF {n} (x r : A n) (w : Fin n → M) :
    (boundF x r).eval E Empty.elim w ↔
      ∃ V, Level E (r.eval Empty.elim w) V ∧ Sub E (x.eval Empty.elim w) V := by
  simp only [boundF,Fml.eval_ex,Fml.eval_conj,eval_levelF,eval_subF,wk_eval,last_eval]

@[simp] theorem eval_rankOfF {n} (x r : A n) (w : Fin n → M) :
    (rankOfF x r).eval E Empty.elim w ↔ RankOf E (x.eval Empty.elim w) (r.eval Empty.elim w) := by
  simp only [rankOfF,Fml.eval_conj,eval_boundF,eval_ball,Fml.eval_neg,wk_eval,last_eval,RankOf]
  constructor
  · rintro ⟨⟨V,hV,hs⟩,hh⟩
    exact ⟨V,hV,hs,fun β hβ W hW hsub => hh β hβ ⟨W,hW,hsub⟩⟩
  · rintro ⟨V,hV,hs,hh⟩
    exact ⟨⟨V,hV,hs⟩,fun β hβ ⟨W,hW,hsub⟩ => hh β hβ W hW hsub⟩

include K in
theorem rank_unique {x r s : M} (hr : RankOf E x r) (hs : RankOf E x s) : r = s := by
  obtain ⟨V,hV,hxV,hr⟩ := hr
  obtain ⟨W,hW,hxW,hs⟩ := hs
  rcases ordinal_linear K.ext K.sep K.foundation (level_ordinal hV) (level_ordinal hW) with h|h|h
  · exact h
  · exact False.elim (hs r h V hV hxV)
  · exact False.elim (hr s h W hW hxW)

include K in
theorem rank_of_bound {x a V : M} (hV : Level E a V) (hx : Sub E x V) :
    ∃ r, RankOf E x r := by
  classical
  let φ : Fml Empty 2 := boundF (.var 0) (.var 1)
  obtain ⟨b,hb⟩ := K.sep 1 φ (K.succ a) ![x]
  have hb' (r : M) : E r b ↔ E r (K.succ a) ∧ ∃ W, Level E r W ∧ Sub E x W := by
    simpa [φ,Atom.eval,Fin.snoc] using hb r
  obtain ⟨r,hr,hmin⟩ := K.foundation b ⟨a,(hb' a).2 ⟨(K.succ_mem a a).2 (Or.inr rfl),V,hV,hx⟩⟩
  obtain ⟨hr',W,hW,hxW⟩ := (hb' r).1 hr
  refine ⟨r,W,hW,hxW,?_⟩
  intro β hβ U hU hxU
  exact hmin β hβ ((hb' β).2 ⟨(ordinal_succ K (level_ordinal hV)).1 r hr' β hβ,U,hU,hxU⟩)

include K in
theorem union_ordinals {a b : M} (ha : ∀ r, E r a → IsOrdinal E r)
    (hb : UnionGraph E b a) : IsOrdinal E b := by
  refine ⟨?_,?_,?_⟩
  · intro x hx z hz
    obtain ⟨r,hr,hxr⟩ := (hb x).1 hx
    exact (hb z).2 ⟨r,hr,(ha r hr).1 x hxr z hz⟩
  · intro x hx
    obtain ⟨r,hr,hxr⟩ := (hb x).1 hx
    exact (ha r hr).2.1 x hxr
  · intro x hx y hy
    obtain ⟨r,hr,hxr⟩ := (hb x).1 hx
    obtain ⟨s,hs,hys⟩ := (hb y).1 hy
    exact ordinal_linear K.ext K.sep K.foundation (ordinal_member (ha r hr) hxr)
      (ordinal_member (ha s hs) hys)

include K hZF in
theorem rank_step (x : M) (hx : ∀ y, E y x → ∃ r, RankOf E y r) :
    ∃ r, RankOf E x r := by
  let φ : Fml Empty 2 := rankOfF (.var 0) (.var 1)
  have hφ (y r : M) : φ.eval E Empty.elim ![y,r] ↔ RankOf E y r := by
    simp [φ,Atom.eval]
  obtain ⟨a,ha⟩ := replace_local hZF φ x (by
    intro y hy
    obtain ⟨r,hr⟩ := hx y hy
    exact ⟨r,(hφ y r).2 hr,fun s hs => rank_unique K ((hφ y s).1 hs) hr⟩)
  obtain ⟨b,hb⟩ := K.union a
  have hbo := union_ordinals K (fun r hr => by
    obtain ⟨y,_,hyr⟩ := (ha r).1 hr
    obtain ⟨V,hV,_,_⟩ := (hφ y r).1 hyr
    exact level_ordinal hV) hb
  obtain ⟨V,hV⟩ := level_exists K hZF (ordinal_succ K hbo)
  apply rank_of_bound K hV
  intro y hy
  obtain ⟨r,hr⟩ := hx y hy
  have hra := (ha r).2 ⟨y,hy,(hφ y r).2 hr⟩
  have hrb : Sub E r b := fun z hz => (hb z).2 ⟨r,hra,hz⟩
  have hro : IsOrdinal E r := by
    obtain ⟨U,hU,_,_⟩ := hr
    exact level_ordinal hU
  have h : E r (K.succ b) := by
    rcases ordinal_linear K.ext K.sep K.foundation hro hbo with h|h|h
    · exact (K.succ_mem b r).2 (Or.inr h)
    · exact (K.succ_mem b r).2 (Or.inl h)
    · exact False.elim (K.no_self b (hrb b h))
  exact (mem_level_iff K.ext K.sep K.foundation hr hV).2 h

include K in
theorem transitive_container [Nonempty M] (a : M) :
    ∃ t, E a t ∧ Trans E t := by
  let N := K.natDomain
  let D : M → M → M → Prop := fun _ x y => UnionGraph E y x
  have hd : Def E (fun v : Fin 3 → M => D (v 0) (v 1) (v 2)) := by
    exact def_congr (def_all (def_iff (def_mem (.var 3) (.var 2))
      (def_ex (def_and (def_mem (.var 4) (.var 1)) (def_mem (.var 3) (.var 4)))))) (fun _ => Iff.rfl)
  have ht (i x : M) : ∃! y, D i x y := by
    obtain ⟨y,hy⟩ := K.union x
    exact ⟨y,hy,fun z hz => K.ext z y fun w => (hz w).trans (hy w).symm⟩
  let seed := sing K.pair a
  have hd' : Def E (fun v : Fin 2 → M => (E (v 0) N.w ∧ K.RecValue D seed (v 0) (v 1)) ∨ (¬ E (v 0) N.w ∧ v 1 = K.zero)) := def_or (def_and (def_mem (.var 0) (.constant N.w))
    (def_subst (K.def_recValue hd) ![.constant seed,.var 0,.var 1]))
    (def_and (def_not (def_mem (.var 0) (.constant N.w))) (def_eq (.var 1) (.constant K.zero)))
  obtain ⟨φ,hφ⟩ := hd'
  have hφ' (i y : M) : φ.eval E id ![i,y] ↔
      (E i N.w ∧ K.RecValue D seed i y) ∨ (¬ E i N.w ∧ y = K.zero) := by
    exact hφ ![i,y]
  have hfun (i : M) : ∃! y, φ.eval E id ![i,y] := by
    classical
    by_cases hi : E i N.w
    · obtain ⟨y,hy,hu⟩ := N.recValue_unique hd ht seed hi
      exact ⟨y,(hφ' i y).2 (Or.inl ⟨hi,hy⟩),fun z hz =>
        ((hφ' i z).1 hz).elim (fun h => hu z h.2) (fun h => False.elim (h.1 hi))⟩
    · exact ⟨K.zero,(hφ' i K.zero).2 (Or.inr ⟨hi,rfl⟩),fun z hz =>
        ((hφ' i z).1 hz).elim (fun h => False.elim (hi h.1)) And.right⟩
  obtain ⟨b,hb⟩ := K.rep φ hfun N.w
  have hb' (y : M) : E y b ↔ ∃ i, E i N.w ∧ K.RecValue D seed i y := by
    constructor
    · intro h
      obtain ⟨i,hi,hy⟩ := (hb y).1 h
      exact ((hφ' i y).1 hy).elim (fun h => ⟨i,hi,h.2⟩) (fun h => False.elim (h.1 hi))
    · rintro ⟨i,hi,hy⟩
      exact (hb y).2 ⟨i,hi,(hφ' i y).2 (Or.inl ⟨hi,hy⟩)⟩
  obtain ⟨t,ht'⟩ := K.union b
  obtain ⟨z,hz,_⟩ := N.recValue_unique hd ht seed N.zero_mem
  have he := ZFKit.NatDomain.recValue_zero seed z hz
  refine ⟨t,(ht' a).2 ⟨z,(hb' z).2 ⟨K.zero,N.zero_mem,hz⟩,
    he.symm ▸ (sing_mem K.pair a a).2 rfl⟩,?_⟩
  intro x hx y hy
  obtain ⟨u,hu,hxu⟩ := (ht' x).1 hx
  obtain ⟨i,hi,hiu⟩ := (hb' u).1 hu
  obtain ⟨v,hv,_⟩ := N.recValue_unique hd ht seed (N.succ_closed hi)
  have hstep := N.recValue_step ht seed hi hiu hv
  exact (ht' y).2 ⟨v,(hb' v).2 ⟨K.succ i,N.succ_closed hi,hv⟩,
    (hstep y).2 ⟨x,hxu,hy⟩⟩

include K hZF in
theorem rank_exists [Nonempty M] (x : M) : ∃ r, RankOf E x r := by
  classical
  by_contra hn
  obtain ⟨t,hxt,ht⟩ := transitive_container K x
  let φ : Fml Empty 1 := (Fml.ex (rankOfF (.var 0) (.var 1))).neg
  obtain ⟨b,hb⟩ := K.sep 0 φ t Fin.elim0
  have hb' (y : M) : E y b ↔ E y t ∧ ¬ ∃ r, RankOf E y r := by
    simpa [φ,Fml.eval_ex,Fml.eval_neg,Atom.eval,Fin.snoc] using hb y
  obtain ⟨y,hy,hmin⟩ := K.foundation b ⟨x,(hb' x).2 ⟨hxt,hn⟩⟩
  obtain ⟨hyt,hny⟩ := (hb' y).1 hy
  apply hny
  apply rank_step K hZF y
  intro z hz
  by_contra hnz
  exact hmin z hz ((hb' z).2 ⟨ht y hyt z hz,hnz⟩)

/-- The cumulative hierarchy itself is total and unique on all internal ordinals. -/
theorem level_exists_unique_of_ZF [Nonempty M]
    (h : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0)
    {a : M} (ha : IsOrdinal E a) : ∃! V, Level E a V := by
  obtain ⟨K⟩ := kit_of_ZF h
  obtain ⟨V,hV⟩ := level_exists K h ha
  exact ⟨V,hV,fun W hW => level_unique K.ext K.sep K.foundation hW hV⟩

/-- No rank witnesses or extra rank axioms need be assumed: their totality
follows from the exact nine ZF axiom groups. -/
theorem rank_exists_unique_of_ZF [Nonempty M]
    (h : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) (x : M) :
    ∃! r, RankOf E x r := by
  obtain ⟨K⟩ := kit_of_ZF h
  obtain ⟨r,hr⟩ := rank_exists K h x
  exact ⟨r,hr,fun s hs => rank_unique K hs hr⟩

/-- Unconditional semantic comparison theorem in every pure ZF model. -/
theorem rankCmp_ordinary_of_ZF [Nonempty M]
    (h : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) (x y : M) :
    rankCmp.eval E Empty.elim ![x,y] ↔ ∃ r s, RankOf E x r ∧ RankOf E y s ∧ E r s := by
  obtain ⟨r,hr,_⟩ := rank_exists_unique_of_ZF h x
  obtain ⟨s,hs,_⟩ := rank_exists_unique_of_ZF h y
  constructor
  · intro hh
    exact ⟨r,s,hr,hs,(rankCmp_iff_rank_mem_of_ZF h hr hs).1 hh⟩
  · rintro ⟨r',s',hr',hs',hh⟩
    exact (rankCmp_iff_rank_mem_of_ZF h hr' hs').2 hh

end StrictHomogeneity.Marked.Rank
