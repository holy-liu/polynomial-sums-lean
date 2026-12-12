import PolynomialSums.Exceptional

/-! A finite bound including all repetitions, for polynomials with a matching
bound away from a two-coloured exceptional set. -/
namespace Exceptional
open Finset CollisionBlocks SignedRowCover SignedSelection MatchingReduction
open scoped Classical
noncomputable section

def weight (P : Polynomial ℤ) (x : ℕ) := P.eval (x : ℤ)

def solutions (w : ℕ → ℤ) (A : Finset ℕ) :=
  (triples A ×ˢ triples A).filter fun p => total w p.1 = total w p.2

def common (w : ℕ → ℤ) (A : Finset ℕ) :=
  (solutions w A).filter fun p => w (p.1 2) = w (p.2 2)

def outside (w : ℕ → ℤ) (A : Finset ℕ) (T : Set ℤ) :=
  (solutions w A).filter fun p => corner w p 2 2 ∉ T

theorem common_bound (P : Polynomial ℤ) (A : Finset ℕ) :
    (common (weight P) A).card ≤ (reps (weight P) A 0).card * cnt P A 2 := by
  let shorter : Finset Short := Fintype.piFinset fun _ : Fin 2 => A
  let pairs := (shorter ×ˢ shorter).filter fun p =>
    (∑ i, weight P (p.1 i)) = ∑ i, weight P (p.2 i)
  change _ ≤ _ * pairs.card
  rw [← card_product]
  let key (p : Pair) : Edge × (Short × Short) :=
    ((p.1 2,p.2 2),![p.1 0,p.1 1],![p.2 0,p.2 1])
  apply card_le_card_of_injOn key
  · intro p hp
    obtain ⟨valid,matchLast⟩ := mem_filter.mp hp
    obtain ⟨inside,eqn⟩ := mem_filter.mp valid
    have l := Fintype.mem_piFinset.mp (mem_product.mp inside).1
    have r := Fintype.mem_piFinset.mp (mem_product.mp inside).2
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨l 2,r 2⟩,sub_eq_zero.mpr matchLast⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i <;> simp [key,l]
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i <;> simp [key,r]
    · simp only [total,Fin.sum_univ_three] at eqn
      simp [key,Fin.sum_univ_two]
      omega
  · intro p _ q _ he
    have first (i : Fin 2) := congrFun (congrArg (fun e => e.2.1) he) i
    have second (i : Fin 2) := congrFun (congrArg (fun e => e.2.2) he) i
    have data := And.intro (And.intro (first 0) (first 1)) (And.intro (second 0) (second 1))
    have last := congrArg Prod.fst he
    simp [key] at data last
    apply Prod.ext <;> funext i <;> fin_cases i <;> grind

theorem outside_bound (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree) (A : Finset ℕ)
    (T : Set ℤ) (K : ℕ) (hk : boundedOff P A K T) :
    (outside (weight P) A T).card ≤ 54*K*A.card*cnt P A 2 + 18*P.natDegree*A.card^3 := by
  let rows := (triples A).filter fun r => signed P r ∉ T
  have cover : covered P (rows.filter Function.Injective) (3*K) := by
    refine cover_off P A _ ?_ T ?_ K hk
    · intro r hr
      obtain ⟨ok,inj⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨(mem_filter.mp ok).1,inj⟩
    · exact fun _ hr => (mem_filter.mp (mem_filter.mp hr).1).2
  have bound := signed_subset P hP A rows (filter_subset _ _) (3*K) cover
  apply le_trans _ (bound.trans_eq (by ring :
    18*(3*K)*A.card*cnt P A 2 + 18*P.natDegree*A.card^3 =
    54*K*A.card*cnt P A 2 + 18*P.natDegree*A.card^3))
  apply card_le_card_of_injOn swapLast
  · intro p hp
    obtain ⟨valid,off⟩ := mem_filter.mp hp
    obtain ⟨inside,eqn⟩ := mem_filter.mp valid
    have l := Fintype.mem_piFinset.mp (mem_product.mp inside).1
    have r := Fintype.mem_piFinset.mp (mem_product.mp inside).2
    have left : signed P (swapLast p).1 = corner (weight P) p 2 2 := by
      simp [signed,swapLast,corner,total,weight,Fin.sum_univ_three]
    have right : signed P (swapLast p).2 = corner (weight P) p 2 2 := by
      unfold corner
      rw [eqn]
      simp [signed,swapLast,total,weight,Fin.sum_univ_three]
      ring
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨?_,left.symm ▸ off⟩,
      mem_filter.mpr ⟨?_,right.symm ▸ off⟩⟩,left.trans right.symm⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i <;> simp [swapLast,l,r]
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i <;> simp [swapLast,l,r]
  · intro p _ q _ he
    exact (recover p).symm.trans ((congrArg swapLast he).trans (recover q))

theorem classify (w : ℕ → ℤ) (A : Finset ℕ) (T : Set ℤ) :
    (solutions w A).card ≤
      9 * ((common w A).card + (outside w A T).card) + (residual w A T).card := by
  let codes := (univ : Finset (Fin 3 × Fin 3))
  let turn (s : Fin 3 × Fin 3) (p : Pair) : Pair := (rotate s.1 p.1,rotate s.2 p.2)
  let bad := common w A ∪ outside w A T
  let part (s : Fin 3 × Fin 3) := (solutions w A).filter fun p => turn s p ∈ bad
  have cover : solutions w A ⊆ codes.biUnion part ∪ residual w A T := by
    intro p hp
    obtain ⟨inside,eqn⟩ := mem_filter.mp hp
    have l := Fintype.mem_piFinset.mp (mem_product.mp inside).1
    have r := Fintype.mem_piFinset.mp (mem_product.mp inside).2
    apply mem_union.mpr
    by_cases h : ∃ i j, w (p.1 i) = w (p.2 j) ∨ corner w p i j ∉ T
    · left
      obtain ⟨i,j,cond⟩ := h
      obtain ⟨a,ha⟩ := (Equiv.addRight (2 : Fin 3)).surjective i
      obtain ⟨b,hb⟩ := (Equiv.addRight (2 : Fin 3)).surjective j
      change a + 2 = i at ha
      change b + 2 = j at hb
      have ok : turn (a,b) p ∈ solutions w A :=
        mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun k => l (a+k),
          Fintype.mem_piFinset.mpr fun k => r (b+k)⟩,
          (preserves w a p.1).trans (eqn.trans (preserves w b p.2).symm)⟩
      refine mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨hp,mem_union.mpr ?_⟩⟩
      rcases cond with equal|off
      · left
        exact mem_filter.mpr ⟨ok,by simpa only [turn,rotate,ha,hb] using equal⟩
      · right
        refine mem_filter.mpr ⟨ok,?_⟩
        change total w (rotate a p.1) - w (p.1 (a+2)) - w (p.2 (b+2)) ∉ T
        rw [preserves,ha,hb]
        exact off
    · right
      push Not at h
      exact mem_filter.mpr ⟨inside,eqn,fun i j => (h i j).1,fun i => (h i 0).2,
        fun j => (h 0 j).2⟩
  have each (s) (_ : s ∈ codes) : (part s).card ≤ (common w A).card + (outside w A T).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card_of_injOn (turn s)
    · exact fun _ hp => (mem_filter.mp hp).2
    · intro p _ q _ h
      exact Prod.ext (rotate_inj s.1 (congrArg Prod.fst h))
        (rotate_inj s.2 (congrArg Prod.snd h))
  apply (card_le_card cover).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_biUnion_le.trans ((sum_le_sum each).trans_eq (by simp [codes])))
    (Nat.le_refl _)

/-- All ordered solutions are counted, even when indices or polynomial values repeat. -/
theorem finite_bound (P : Polynomial ℤ) (hP : 1 ≤ P.natDegree) (A : Finset ℕ)
    (T : Set ℤ) (K : ℕ) (hk : boundedOff P A K T)
    (G : Finset ℤ) (c : ℤ → Bool) (hc : palette T G c) (hn : 0 ∉ G)
    (D : ℕ) (hd : smallFibers (weight P) A D) :
    let Z := (reps (weight P) A 0).card
    cnt P A 3 ≤ 9 * (Z * cnt P A 2 +
      (54*K*A.card*cnt P A 2 + 18*P.natDegree*A.card^3)) + 9 * (Z + G.card*D)^2 * D := by
  exact (classify (weight P) A T).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 9 (Nat.add_le_add (common_bound P A)
      (outside_bound P hP A T K hk))) (difference_bound _ A T G c hc hn D hd))

end
end Exceptional
