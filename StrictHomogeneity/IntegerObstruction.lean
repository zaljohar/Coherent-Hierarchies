import StrictHomogeneity.IntegerHierarchy

namespace StrictHomogeneity.RealEmpty.IntegerHierarchy
open FirstOrder Language DefinableMaps
open CoherentTagged (HasUnions)
open InternalTCObstruction (Desc Trans Reach desc_of_member desc_trans_member)
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
variable {M : Type} (D : Data M)

theorem Data.pureSep : PureSeparation D.R := by
  intro n φ a v
  exact (eval_separationOpen φ v a).1 ((eval_closeAll _).1
    (D.holds (.ambient (separationSentence φ) (.separation n φ))) (Fin.snoc v a))

theorem Data.hasPairs : HasPairs D.R :=
  (eval_pairingSentence).1 (D.holds (.ambient pairingSentence .pair))

theorem Data.hasUnions : HasUnions D.R :=
  CoherentTagged.eval_unionSentence.1 (D.holds (.ambient CoherentTagged.unionSentence .union))

theorem Data.foundation :
    ∀ a, (∃ x, D.R x a) → ∃ y, D.R y a ∧ ∀ v, D.R v y → ¬ D.R v a :=
  eval_foundationSentence.1 (D.holds (.ambient foundationSentence .foundation))

noncomputable def Data.adj (a x : M) : M :=
  Classical.choose (D.hasUnions (pair D.hasPairs a (sing D.hasPairs x)))

theorem Data.adj_mem (a x y : M) : D.R y (D.adj a x) ↔ D.R y a ∨ y = x := by
  rw [Data.adj,Classical.choose_spec (D.hasUnions _)]
  constructor
  · rintro ⟨b,hb,hy⟩
    rcases (pair_mem D.hasPairs _ _ _).1 hb with rfl|rfl
    · exact Or.inl hy
    · exact Or.inr ((sing_mem D.hasPairs _ _).1 hy)
  · rintro (h|he)
    · exact ⟨a,(pair_mem D.hasPairs _ _ _).2 (Or.inl rfl),h⟩
    · exact ⟨sing D.hasPairs x,(pair_mem D.hasPairs _ _ _).2 (Or.inr rfl),(sing_mem D.hasPairs _ _).2 he⟩

def UnionOf (R : M → M → Prop) (a b : M) : Prop :=
  ∀ u, R u b ↔ ∃ v, R v a ∧ R u v

theorem Data.union_prior (i : ℤ) : UnionOf D.R (D.N (.tier (i+1))) (D.N (.tier i)) := by
  intro u
  constructor
  · intro hu
    let x := sing D.hasPairs u
    have hx : D.R x (D.N (.tier (i+1))) :=
      (D.holds (.power i) x).2 (Or.inl ⟨⟨u,(sing_mem D.hasPairs _ _).2 rfl⟩,
        fun v hv => ((sing_mem D.hasPairs _ _).1 hv).symm ▸ hu⟩)
    exact ⟨x,hx,(sing_mem D.hasPairs _ _).2 rfl⟩
  · rintro ⟨v,hv,hu⟩
    have h := D.member_prior hv hu
    simpa using h

theorem Data.union_unique {a b c : M} (hb : UnionOf D.R a b) (hc : UnionOf D.R a c)
    (hn : ∃ u, D.R u b) : b = c :=
  D.holds .ext _ _ ⟨hn,fun u => (hb u).trans (hc u).symm⟩

theorem Data.tier_ne (i j : ℤ) (h : i ≠ j) : D.N (.tier i) ≠ D.N (.tier j) := by
  intro he
  exact h (D.unique_tier (D.holds (.marker i)) (he ▸ D.holds (.marker i)))

theorem desc_trans {R : M → M → Prop} {a b c : M}
    (ha : Desc R a b) (hb : Desc R b c) : Desc R a c := by
  intro t ht hs
  exact ha t ht (fun x hx => ht b x (hb t ht hs) hx)

def GoodEnd (R : M → M → Prop) (root z bad q : M) : Prop :=
  (∃ u, R u q ∧ (¬ ∃ v, R v u) ∧ u ≠ z ∧ ¬ R u bad) ∧
  ∃ s, R root s ∧ R q s ∧
    (∀ x, R x s → Reach R q x) ∧
    ∀ x, R x s → x ≠ q → ∃ y, R y s ∧ UnionOf R x y


theorem def_desc {R : M → M → Prop} : DefRel R (Desc R) := by
  refine ⟨(InternalTCObstruction.descF (.var 0) (.var 1) : Fml Empty 2).mapConsts Empty.elim,?_⟩
  intro v
  rw [Fml.eval_mapConsts]
  have he : id ∘ (Empty.elim : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [he,InternalTCObstruction.eval_descF]
  rfl

theorem def_unionOf {R : M → M → Prop} : DefRel R (UnionOf R) := by
  apply def_congr (def_all (def_iff (def_mem (.var 2) (.var 1))
    (def_ex (def_and (def_mem (.var 3) (.var 0)) (def_mem (.var 2) (.var 3))))))
  intro v
  simp [UnionOf,Atom.eval,Fin.snoc]

theorem def_goodEnd {R : M → M → Prop} (root z bad : M) :
    Def R (fun v : Fin 1 → M => GoodEnd R root z bad (v 0)) := by
  apply def_congr (def_and
    (def_ex (def_and (def_mem (.var 1) (.var 0))
      (def_and (def_not (def_ex (def_mem (.var 2) (.var 1))))
        (def_and (def_not (def_eq (.var 1) (.constant z)))
          (def_not (def_mem (.var 1) (.constant bad)))))))
    (def_ex (def_and (def_mem (.constant root) (.var 1))
      (def_and (def_mem (.var 0) (.var 1))
        (def_and (def_all (def_imp (def_mem (.var 2) (.var 1))
          (def_or (def_eq (.var 0) (.var 2)) (def_rel_apply def_desc (.var 0) (.var 2)))))
          (def_all (def_imp (def_mem (.var 2) (.var 1))
            (def_imp (def_not (def_eq (.var 2) (.var 0)))
              (def_ex (def_and (def_mem (.var 3) (.var 1))
                (def_rel_apply def_unionOf (.var 2) (.var 3))))))))))))
  intro v
  simp [GoodEnd,Reach,Atom.eval,Fin.snoc]

def Data.down (n : ℕ) : M := D.N (.tier (-(n : ℤ)))

theorem Data.down_mem (n : ℕ) : D.R (D.down (n+1)) (D.down n) := by
  have h := D.tier_in_next (-(↑(n+1) : ℤ))
  have he : -(↑(n+1) : ℤ)+1 = -(n : ℤ) := by omega
  rw [he] at h
  exact h

theorem Data.down_union (n : ℕ) : UnionOf D.R (D.down n) (D.down (n+1)) := by
  have h := D.union_prior (-(↑(n+1) : ℤ))
  rw [show -(↑(n+1) : ℤ)+1 = -(n : ℤ) by omega] at h
  exact h

theorem Data.down_ne {i j : ℕ} (h : i ≠ j) : D.down i ≠ D.down j :=
  D.tier_ne _ _ (by omega)

theorem Data.down_desc {i j : ℕ} (h : i < j) : Desc D.R (D.down j) (D.down i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst j; exact desc_of_member (D.down_mem i)
    · exact desc_trans (desc_of_member (D.down_mem j)) (ih (by omega))

noncomputable def Data.initialSegment : ℕ → M
  | 0 => sing D.hasPairs (D.down 0)
  | n+1 => D.adj (initialSegment n) (D.down (n+1))

theorem Data.initialSegment_mem (n : ℕ) (x : M) : D.R x (D.initialSegment n) ↔ ∃ k ≤ n, x = D.down k := by
  induction n with
  | zero => simp [Data.initialSegment,sing_mem]
  | succ n ih =>
    rw [Data.initialSegment,D.adj_mem,ih]
    constructor
    · rintro (⟨k,hk,rfl⟩|rfl)
      · exact ⟨k,by omega,rfl⟩
      · exact ⟨n+1,le_rfl,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      by_cases h : k ≤ n
      · exact Or.inl ⟨k,h,rfl⟩
      · exact Or.inr (congrArg D.down (by omega))

theorem Data.good_standard (b : M) (hb : ∀ u, D.R u b → ¬ D.H u) (n : ℕ) :
    GoodEnd D.R (D.down 0) (D.N .zero) b (D.down n) := by
  let i : ℤ := -(n : ℤ)
  have hmarker := D.holds (.marker i)
  have hnot : ¬ D.R (D.N (.marker i)) b := fun h => hb _ h ⟨i,hmarker⟩
  refine ⟨⟨D.N (.marker i),hmarker,D.holds (.empty i),D.holds (.distinctZero i),hnot⟩,
    D.initialSegment n,(D.initialSegment_mem _ _).2 ⟨0,by omega,rfl⟩,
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

theorem Data.desc_up (i : ℤ) (n : ℕ) {u : M} (h : Desc D.R u (D.N (.tier i))) :
    Desc D.R u (D.N (.tier (i + (n : ℤ)))) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have h' := desc_trans_member (Or.inr ih) (D.tier_in_next (i + (n : ℤ)))
    simpa [Int.natCast_succ, add_assoc] using h'

theorem Data.fresh_outside (b : M) (hb : ∀ u, D.R u b → ¬ D.H u) :
    ∃ u, (¬ ∃ v, D.R v u) ∧ u ≠ D.N .zero ∧ ¬ D.H u ∧ ¬ D.R u b := by
  classical
  have hself : ¬ Desc D.R (D.down 0) (D.down 0) :=
    fun h => D.holds (.tc 1) _ _ ⟨D.tier_in_next 0,h⟩ (D.tier_in_next 0)
  have hbound : ∃ t, Trans D.R t ∧ InternalReduced.Sub D.R (D.down 0) t := by
    by_contra h
    exact hself (fun t ht hs => False.elim (h ⟨t,ht,hs⟩))
  obtain ⟨t,ht,hsub⟩ := hbound
  letI : Nonempty M := ⟨D.N .zero⟩
  obtain ⟨s,hs⟩ := Untagged.separate_def D.pureSep
    (p := fun q => GoodEnd D.R (D.down 0) (D.N .zero) b q)
    (def_goodEnd (D.down 0) (D.N .zero) b) (D.adj t (D.down 0))
  have hS (q : M) : D.R q s ↔ GoodEnd D.R (D.down 0) (D.N .zero) b q := by
    rw [hs q]
    refine ⟨And.right,fun hg => ⟨?_,hg⟩⟩
    obtain ⟨_,g,hroot,_,hr,_⟩ := hg
    exact (D.adj_mem _ _ _).2 ((hr _ hroot).elim Or.inr (fun hd => Or.inl (hd t ht hsub)))
  obtain ⟨q,hq,hmin⟩ := D.foundation s ⟨D.down 0,(hS _).2 (D.good_standard b hb 0)⟩
  have hne (n : ℕ) : q ≠ D.down n := by
    intro he
    exact hmin (D.down (n+1)) (he.symm ▸ D.down_mem n) ((hS _).2 (D.good_standard b hb (n+1)))
  obtain ⟨⟨u,hu,hempty,huz,hub⟩,g,hroot,_,hreach,hstep⟩ := (hS q).1 hq
  have hnodes (n : ℕ) : D.R (D.down n) g := by
    induction n with
    | zero => exact hroot
    | succ n ih =>
      obtain ⟨y,hy,hyu⟩ := hstep _ ih (Ne.symm (hne n))
      have he : D.down (n+1) = y := D.union_unique (D.down_union n) hyu
        ⟨_, D.holds (.marker (-(↑(n+1) : ℤ)))⟩
      exact he.symm ▸ hy
  have hdesc (n : ℕ) : Desc D.R u (D.down n) :=
    desc_trans (desc_of_member hu) ((hreach _ (hnodes n)).resolve_left (hne n))
  refine ⟨u,hempty,huz,?_,hub⟩
  rintro ⟨i,hi⟩
  let k := (1-i).toNat
  let m := (i-1+(k : ℤ)).toNat
  have he : -(k : ℤ)+(m : ℤ) = i-1 := by dsimp [k,m]; omega
  have hd := D.desc_up (-(k : ℤ)) m (hdesc k)
  rw [he] at hd
  have hp := D.tier_in_next (i-1)
  rw [show i-1+1=i by omega] at hp
  exact D.holds (.tc i) _ _ ⟨hp,hd⟩ hi

theorem Data.finiteContainer (s : Finset M) : ∃ b, ∀ x, D.R x b ↔ x ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨D.N .zero,fun x => ⟨fun h => False.elim (D.holds .zero ⟨x,h⟩),fun h => False.elim (Finset.notMem_empty _ h)⟩⟩
  | insert a s ha ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨D.adj b a,fun x => by rw [D.adj_mem,hb,Finset.mem_insert,or_comm]⟩

theorem Data.infinitely_many_extra :
    Set.Infinite {u : M | (¬ ∃ v, D.R v u) ∧ u ≠ D.N .zero ∧ ¬ D.H u} := by
  classical
  intro hf
  obtain ⟨b,hb⟩ := D.finiteContainer hf.toFinset
  have hOff : ∀ u, D.R u b → ¬ D.H u := by
    intro u hu
    have hm := (Set.Finite.mem_toFinset hf).1 ((hb _).1 hu)
    exact hm.2.2
  obtain ⟨u,he,hz,ho,hn⟩ := D.fresh_outside b hOff
  exact hn ((hb _).2 ((Set.Finite.mem_toFinset hf).2 ⟨he,hz,ho⟩))

end StrictHomogeneity.RealEmpty.IntegerHierarchy

#print axioms StrictHomogeneity.RealEmpty.IntegerHierarchy.Data.infinitely_many_extra

