import PolynomialSums.Matching

/-! A two-colour bound for equal sums with exceptional signed targets.
Only one row and one column of the grid of targets are needed. -/
namespace Exceptional
open Finset CollisionBlocks
open scoped Classical
noncomputable section

abbrev Pair := Row × Row
abbrev Edge := ℕ × ℕ

def gap (w : ℕ → ℤ) (e : Edge) := w e.1 - w e.2

def reps (w : ℕ → ℤ) (A : Finset ℕ) (d : ℤ) :=
  (A ×ˢ A).filter fun e => gap w e = d

def smallFibers (w : ℕ → ℤ) (A : Finset ℕ) (D : ℕ) : Prop :=
  ∀ d : ℤ, d ≠ 0 → (reps w A d).card ≤ D

def edges (w : ℕ → ℤ) (A : Finset ℕ) (G : Finset ℤ) :=
  (A ×ˢ A).filter fun e => gap w e ∈ G

theorem count_edges (w : ℕ → ℤ) (A : Finset ℕ) (G : Finset ℤ) (D : ℕ)
    (hn : 0 ∉ G) (hd : smallFibers w A D) :
    (edges w A G).card ≤ G.card * D := by
  have onG (e) (he : e ∈ edges w A G) : gap w e ∈ G := (mem_filter.mp he).2
  rw [card_eq_sum_card_fiberwise onG]
  have one (d) (h : d ∈ G) :
      ((edges w A G).filter fun e => gap w e = d).card ≤ D := by
    apply le_trans _ (hd d (fun eq => hn (eq ▸ h)))
    apply card_le_card
    intro e he
    obtain ⟨inside,eqn⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp inside).1,eqn⟩
  exact (sum_le_sum one).trans_eq (by simp)

def total (w : ℕ → ℤ) (r : Row) := ∑ i, w (r i)
def corner (w : ℕ → ℤ) (p : Pair) (i j : Fin 3) :=
  total w p.1 - w (p.1 i) - w (p.2 j)

def marked (w : ℕ → ℤ) (A : Finset ℕ) (G : Finset ℤ) :=
  (triples A ×ˢ triples A).filter fun p =>
    total w p.1 = total w p.2 ∧ w (p.1 2) ≠ w (p.2 2) ∧
    w (p.1 0) - w (p.1 1) ∈ G ∧ w (p.2 0) - w (p.2 1) ∈ G

/-- Once two edges are fixed, the remaining two entries realize a nonzero difference. -/
theorem marked_bound (w : ℕ → ℤ) (A : Finset ℕ) (G : Finset ℤ)
    (D : ℕ) (hd : smallFibers w A D) :
    (marked w A G).card ≤ (edges w A G).card ^ 2 * D := by
  let choices := edges w A G ×ˢ edges w A G
  let key (p : Pair) : Edge × Edge := ((p.1 0,p.1 1),(p.2 0,p.2 1))
  have belongs (p) (hp : p ∈ marked w A G) : key p ∈ choices := by
    obtain ⟨inside,_,_,hx,hy⟩ := mem_filter.mp hp
    have l := Fintype.mem_piFinset.mp (mem_product.mp inside).1
    have r := Fintype.mem_piFinset.mp (mem_product.mp inside).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨l 0,l 1⟩,hx⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨r 0,r 1⟩,hy⟩⟩
  have small (e : Edge × Edge) (_ : e ∈ choices) :
      ((marked w A G).filter fun p => key p = e).card ≤ D := by
    let d := w e.2.1 + w e.2.2 - w e.1.1 - w e.1.2
    have info (p) (hp : p ∈ (marked w A G).filter fun p => key p = e) :
        (p.1 2,p.2 2) ∈ reps w A d ∧ d ≠ 0 := by
      obtain ⟨valid,he⟩ := mem_filter.mp hp
      obtain ⟨inside,eqn,ne,_⟩ := mem_filter.mp valid
      have l := Fintype.mem_piFinset.mp (mem_product.mp inside).1
      have r := Fintype.mem_piFinset.mp (mem_product.mp inside).2
      refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨l 2,r 2⟩,?_⟩,?_⟩ <;>
        simp only [gap,d,← he,key,total,Fin.sum_univ_three] at eqn ⊢ <;> omega
    by_cases h : d = 0
    · have empty : ((marked w A G).filter fun p => key p = e) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun p hp => (info p hp).2 h
      simp [empty]
    apply le_trans _ (hd d h)
    apply card_le_card_of_injOn (fun p => (p.1 2,p.2 2))
    · exact fun p hp => (info p hp).1
    · intro p hp q hq same
      have both := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      simp only [key,Prod.mk.injEq] at both same
      apply Prod.ext <;> funext i <;> fin_cases i <;> grind
  rw [card_eq_sum_card_fiberwise belongs]
  exact (sum_le_sum small).trans_eq (by simp [choices,sq])

def residual (w : ℕ → ℤ) (A : Finset ℕ) (T : Set ℤ) :=
  (triples A ×ˢ triples A).filter fun p =>
    total w p.1 = total w p.2 ∧
    (∀ i j, w (p.1 i) ≠ w (p.2 j)) ∧
    (∀ i, corner w p i 0 ∈ T) ∧ (∀ j, corner w p 0 j ∈ T)

def palette (T : Set ℤ) (G : Finset ℤ) (c : ℤ → Bool) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, u ≠ v → c u = c v → u-v ∈ G

private theorem cycle (f : Fin 3 → Bool) : ∃ i, f i = f (i+1) := by
  by_cases a : f 0 = f 1
  · exact ⟨0,a⟩
  by_cases b : f 1 = f 2
  · exact ⟨1,b⟩
  refine ⟨2,?_⟩
  change f 2 = f 0
  cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2 <;> simp_all

private theorem find_edge (T : Set ℤ) (G : Finset ℤ) (c : ℤ → Bool)
    (hc : palette T G c) (v : Fin 3 → ℤ)
    (a : ℤ) (ha : ∀ i, a - v i ∈ T) : ∃ i, v i - v (i+1) ∈ insert 0 G := by
  obtain ⟨i,eqn⟩ := cycle (fun i => c (a - v i))
  refine ⟨i,mem_insert.mpr ?_⟩
  by_cases diff : a - v (i+1) = a - v i
  · exact Or.inl (by omega)
  have h := hc _ (ha (i+1)) _ (ha i) diff eqn.symm
  right
  rwa [show a - v (i+1) - (a - v i) = v i - v (i+1) by omega] at h

def rotate (i : Fin 3) (r : Row) : Row := fun j => r (i+j)

theorem preserves (w : ℕ → ℤ) (i : Fin 3) (r : Row) :
    total w (rotate i r) = total w r :=
  Equiv.sum_comp (Equiv.addLeft i) (fun j => w (r j))

theorem rotate_inj (i : Fin 3) : Function.Injective (rotate i) := by
  intro r s eqn
  funext j
  obtain ⟨k,rfl⟩ := (Equiv.addLeft i).surjective j
  exact congrFun eqn k

/-- The two colours may have completely different sets of internal differences. -/
theorem two_colour (w : ℕ → ℤ) (A : Finset ℕ) (T : Set ℤ) (G : Finset ℤ)
    (c : ℤ → Bool) (hc : palette T G c) (D : ℕ) (hd : smallFibers w A D) :
    (residual w A T).card ≤ 9 * (edges w A (insert 0 G)).card ^ 2 * D := by
  let codes := (univ : Finset (Fin 3 × Fin 3))
  let turn (s : Fin 3 × Fin 3) (p : Pair) : Pair := (rotate s.1 p.1,rotate s.2 p.2)
  let part (s : Fin 3 × Fin 3) :=
    (residual w A T).filter fun p => turn s p ∈ marked w A (insert 0 G)
  have cover : residual w A T ⊆ codes.biUnion part := by
    intro p hp
    obtain ⟨inside,eqn,dis,col,row⟩ := mem_filter.mp hp
    have l := Fintype.mem_piFinset.mp (mem_product.mp inside).1
    have r := Fintype.mem_piFinset.mp (mem_product.mp inside).2
    obtain ⟨i,hi⟩ := find_edge T G c hc (w ∘ p.1) (total w p.1 - w (p.2 0))
      (fun i => by simpa only [Function.comp_apply,sub_right_comm (total w p.1) (w (p.2 0))]
        using (show total w p.1 - w (p.1 i) - w (p.2 0) ∈ T from col i))
    obtain ⟨j,hj⟩ := find_edge T G c hc (w ∘ p.2) (total w p.1 - w (p.1 0)) row
    refine mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hp,?_⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun k => l (i+k),
      Fintype.mem_piFinset.mpr fun k => r (j+k)⟩,?_,dis (i+2) (j+2),?_,?_⟩
    · exact (preserves w i p.1).trans (eqn.trans (preserves w j p.2).symm)
    · simpa only [turn,rotate,add_zero,Function.comp_apply] using hi
    · simpa only [turn,rotate,add_zero,Function.comp_apply] using hj
  have each (s) (_ : s ∈ codes) : (part s).card ≤ (edges w A (insert 0 G)).card^2 * D := by
    apply le_trans _ (marked_bound w A (insert 0 G) D hd)
    apply card_le_card_of_injOn (turn s)
    · exact fun _ hp => (mem_filter.mp hp).2
    · intro p _ q _ h
      exact Prod.ext (rotate_inj s.1 (congrArg Prod.fst h))
        (rotate_inj s.2 (congrArg Prod.snd h))
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum each).trans_eq (by simp [codes,mul_assoc])

theorem difference_bound (w : ℕ → ℤ) (A : Finset ℕ) (T : Set ℤ) (G : Finset ℤ)
    (c : ℤ → Bool) (hc : palette T G c) (hn : 0 ∉ G)
    (D : ℕ) (hd : smallFibers w A D) :
    (residual w A T).card ≤ 9 * ((reps w A 0).card + G.card * D)^2 * D := by
  apply (two_colour w A T G c hc D hd).trans
  have sub : edges w A (insert 0 G) ⊆ reps w A 0 ∪ edges w A G := by
    intro e he
    obtain ⟨inside,cond⟩ := mem_filter.mp he
    rcases mem_insert.mp cond with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨inside,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨inside,h⟩)
  have h : (edges w A (insert 0 G)).card ≤ (reps w A 0).card + G.card * D :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (count_edges w A G D hn hd) _))
  gcongr

end
end Exceptional
