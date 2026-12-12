import Mathlib

namespace TripleShiftBudget
open Finset Polynomial

private def moment (x : Fin 3 → ℝ) (k : ℕ) := ∑ i, (x i)^k

def value (x : Fin 3 → ℝ) (t : ℝ) := ∑ i, (t+x i)^3

private noncomputable def curve (x y : Fin 3 → ℝ) : Polynomial ℝ :=
  C (3*(moment x 1-moment y 1))*X^2+
  C (3*(moment x 2-moment y 2))*X+C (moment x 3-moment y 3)

private theorem eval_curve (x y : Fin 3 → ℝ) (t : ℝ) :
    (curve x y).eval t=value x t-value y t := by
  simp [curve,moment,value,Fin.sum_univ_three]
  ring

private theorem root_id (v : Fin 3 → ℝ) (t : ℝ) :
    6*(t-v 0)*(t-v 1)*(t-v 2) =
      6*t^3-6*t^2*moment v 1+3*t*((moment v 1)^2-moment v 2)-
      ((moment v 1)^3-3*moment v 1*moment v 2+2*moment v 3) := by
  simp only [moment,Fin.sum_univ_three,pow_one]
  ring

theorem at_most_two (x y : Fin 3 → ℝ) (dis : ∀ i j, x i ≠ y j) (R : Finset ℝ) :
    (R.filter (fun t => value x t = value y t)).card ≤ 2 := by
  classical
  have nz : curve x y ≠ 0 := by
    intro hz
    have e (t : ℝ) : 3*(moment x 1-moment y 1)*t^2+
        3*(moment x 2-moment y 2)*t+(moment x 3-moment y 3)=0 := by
      have h := congrArg (Polynomial.eval t) hz
      simpa [curve] using h
    have e₁ : moment x 1=moment y 1 := by linarith only [e 0,e 1,e (-1)]
    have e₂ : moment x 2=moment y 2 := by linarith only [e 1,e (-1)]
    have e₃ : moment x 3=moment y 3 := by linarith only [e 0]
    have h := root_id x (x 0)
    rw [e₁,e₂,e₃,← root_id y (x 0)] at h
    have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (6:ℝ)≠0)
      (sub_ne_zero.mpr (dis 0 0))) (sub_ne_zero.mpr (dis 0 1))) (sub_ne_zero.mpr (dis 0 2))
    exact hn (by simpa using h.symm)
  have deg : (curve x y).natDegree ≤ 2 := by unfold curve; compute_degree
  apply (card_le_card (t := (curve x y).roots.toFinset) ?_).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans deg))
  intro t ht
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots nz).mpr
  rw [IsRoot,eval_curve,(mem_filter.mp ht).2,sub_self]

abbrev Row (A : Finset ℝ) := Fin 3 → ↥A
def coords {A : Finset ℝ} (x : Row A) : Fin 3 → ℝ := fun i => x i

noncomputable def collisions (A : Finset ℝ) (t : ℝ) := by
  classical
  exact (univ : Finset (Row A × Row A)).filter (fun z =>
    (∀ i j, coords z.1 i ≠ coords z.2 j) ∧ value (coords z.1) t = value (coords z.2) t)

theorem count_shifts {ι : Type*} (U : Finset ι) (R : Finset ℝ) (rel : ι → ℝ → Prop)
    [∀ z, DecidablePred (rel z)] [∀ t, DecidablePred (fun z => rel z t)]
    (per : ∀ z ∈ U, (R.filter (rel z)).card ≤ 2) :
    (∑ t ∈ R, (U.filter (fun z => rel z t)).card) ≤ 2*U.card := by
  calc
    _ = ∑ t ∈ R, ∑ z ∈ U, (if rel z t then (1:ℕ) else 0) := by simp
    _ = ∑ z ∈ U, ∑ t ∈ R, (if rel z t then (1:ℕ) else 0) := sum_comm
    _ = ∑ z ∈ U, (R.filter (rel z)).card := by simp
    _ ≤ ∑ _z ∈ U, 2 := sum_le_sum per
    _ = _ := by simp [Nat.mul_comm]

theorem cubic_total (A R : Finset ℝ) :
    (∑ t ∈ R, (collisions A t).card) ≤ 2*A.card^6 := by
  classical
  let U := (univ : Finset (Row A × Row A))
  let rel (z : Row A × Row A) (t : ℝ) :=
    (∀ i j, coords z.1 i ≠ coords z.2 j) ∧ value (coords z.1) t = value (coords z.2) t
  have per (z : Row A × Row A) : (R.filter (rel z)).card ≤ 2 := by
    by_cases sep : ∀ i j, coords z.1 i ≠ coords z.2 j
    · simpa [rel,sep] using at_most_two (coords z.1) (coords z.2) sep R
    · simp [rel,sep]
  apply (count_shifts U R rel (fun z _ => per z)).trans
  exact le_of_eq (by simp [U,Row,Fintype.card_pi]; ring)

theorem sharp_example (t : ℝ) :
    value ![8,27,41] t-value ![0,31,39] t=6*(3*t-1)*(t-1) := by
  simp [value,Fin.sum_univ_three]
  ring

end TripleShiftBudget

namespace PowerShiftRigidity
open Finset Polynomial Set
noncomputable section

private def op (k : ℕ) (c : ℝ) (p : Polynomial ℝ) :=
  (X+C c)*p.derivative - C (k:ℝ)*p

private theorem rolle_op (k : ℕ) (c : ℝ) (p : Polynomial ℝ) (a b : ℝ)
    (ha : 0 < a) (hc : 0 ≤ c) (hab : a < b) (pa : p.eval a=0) (pb : p.eval b=0) :
    ∃ z ∈ Ioo a b, (op (k+1) c p).eval z=0 := by
  let f (z : ℝ) := p.eval z/(z+c)^(k+1)
  have smooth (z : ℝ) (h : 0 < z+c) : HasDerivAt f
      ((p.derivative.eval z*(z+c)^(k+1)-p.eval z*((k+1:ℕ)*(z+c)^k)) /
      ((z+c)^(k+1))^2) z := by
    have d : HasDerivAt (fun w : ℝ => (w+c)^(k+1)) ((k+1:ℕ)*(z+c)^k) z := by
      simpa using (((hasDerivAt_id z).add_const c).fun_pow (k+1))
    simpa [f] using (p.hasDerivAt z).fun_div d (pow_ne_zero _ h.ne')
  have cont : ContinuousOn f (Icc a b) := fun z hz =>
    (smooth z (by linarith [hz.1])).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_zero hab cont
    (by simp [f,pa,pb]) (fun z hz => smooth z (by linarith [hz.1]))
  have hzc : 0 < z+c := by linarith [hz.1]
  have num := (div_eq_zero_iff.mp he).resolve_right (by positivity)
  refine ⟨z,hz,?_⟩
  simp only [op,eval_sub,eval_mul,eval_add,eval_X,eval_C]
  apply mul_left_cancel₀ (pow_ne_zero k hzc.ne')
  rw [pow_succ (z+c) k] at num
  linear_combination num

private def second {R : Type*} [CommRing R] (n : ℕ) (c e z t : R) : R :=
  (n+3)*(n+2)*(z+e)*(z+c)*(z+t)^(n+1) -
  (n+3)*(n+1)*(2*z+e+c)*(z+t)^(n+2) +
  (n+1)*(n+2)*(z+t)^(n+3)

private theorem on_atom (n : ℕ) (c e t : ℝ) :
    op (n+1) e (op (n+2) c ((X+C t)^(n+3))) =
      second n (C c) (C e) X (C t) := by
  simp [op,second,derivative_pow,C_ofNat]
  ring

private theorem slope (n : ℕ) (c e z t : ℝ) :
    ((second n (C c) (C e) (C z) X : Polynomial ℝ).derivative.eval t) =
    (n+3)*(n+2)*(n+1)*(z+t)^n*(c-t)*(e-t) := by
  simp [second,derivative_pow]
  ring

private def defect (n : ℕ) (x y : Fin 3 → ℝ) : Polynomial ℝ :=
  (∑ i, (X+C (x i))^(n+3))-(∑ i,(X+C (y i))^(n+3))

private theorem linear_sub (m : ℕ) (c : ℝ) (p q : Polynomial ℝ) :
    op m c (p-q)=op m c p-op m c q := by simp [op]; ring
private theorem linear_add (m : ℕ) (c : ℝ) (p q : Polynomial ℝ) :
    op m c (p+q)=op m c p+op m c q := by simp [op]; ring

private theorem at_second (n : ℕ) (c e z : ℝ) (x y : Fin 3 → ℝ) :
    (op (n+1) e (op (n+2) c (defect n x y))).eval z =
    (∑ i, second n c e z (x i))-(∑ i, second n c e z (y i)) := by
  simp only [defect,Fin.sum_univ_three,linear_sub,linear_add,on_atom,eval_sub,eval_add]
  simp [second]

private def aligned (c e x y : ℝ) : Prop :=
    (y < x ∧ (x ≤ c ∨ e ≤ y)) ∨ (x < y ∧ c ≤ x ∧ y ≤ e)

private theorem rise (n : ℕ) (c e z x y : ℝ) (hce : c ≤ e)
    (hz : 0 < z) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : aligned c e x y) :
    second n c e z y < second n c e z x := by
  let p : Polynomial ℝ := second n (C c) (C e) (C z) X
  have ev (t : ℝ) : p.eval t = second n c e z t := by simp [p,second]
  rw [← ev,← ev]
  rcases h with ⟨hl,region⟩ | ⟨hl,hc,he⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc y x) p.continuousOn _ (left_mem_Icc.mpr hl.le)
      (right_mem_Icc.mpr hl.le) hl
    intro t ht
    rw [interior_Icc] at ht
    rw [(p.hasDerivAt t).deriv, slope]
    have hzt : 0 < z+t := by linarith [ht.1]
    have same : 0 < (c-t)*(e-t) := by
      rcases region with h|h
      · exact mul_pos (by linarith [ht.2]) (by linarith [ht.2])
      · exact mul_pos_of_neg_of_neg (by linarith [ht.1]) (by linarith [ht.1])
    rw [mul_assoc _ (c-t) (e-t)]
    positivity
  · apply strictAntiOn_of_deriv_neg (convex_Icc x y) p.continuousOn _ (left_mem_Icc.mpr hl.le)
      (right_mem_Icc.mpr hl.le) hl
    intro t ht
    rw [interior_Icc] at ht
    rw [(p.hasDerivAt t).deriv,slope]
    have hzt : 0 < z+t := by linarith [ht.1]
    have same : (c-t)*(e-t)<0 := mul_neg_of_neg_of_pos (by linarith [ht.1]) (by linarith [ht.2])
    rw [mul_assoc _ (c-t) (e-t)]
    exact mul_neg_of_pos_of_neg (by positivity) same

private theorem choose_cuts (x y : Fin 3 → ℝ) (hx : Monotone x) (hy : Monotone y)
    (nonneg : 0 ≤ x 0) (first : y 0 < x 0) (dis : ∀ i j, x i ≠ y j) :
    ∃ c e, 0 ≤ c ∧ c ≤ e ∧ ∀ i, aligned c e (x i) (y i) := by
  have x01 := hx (show (0:Fin 3) ≤ 1 by decide)
  have x12 := hx (show (1:Fin 3) ≤ 2 by decide)
  have y01 := hy (show (0:Fin 3) ≤ 1 by decide)
  have y12 := hy (show (1:Fin 3) ≤ 2 by decide)
  by_cases h₁ : y 1 < x 1 <;> by_cases h₂ : y 2 < x 2
  · refine ⟨x 2,x 2,by linarith,le_rfl,?_⟩
    intro i
    fin_cases i <;> dsimp [aligned] <;> grind
  · refine ⟨x 1,y 2,by linarith,by grind,?_⟩
    intro i
    fin_cases i <;> dsimp [aligned] <;> grind
  · refine ⟨x 0,y 1,nonneg,by grind,?_⟩
    intro i
    fin_cases i <;> dsimp [aligned] <;> grind
  · refine ⟨x 0,y 2,nonneg,by grind,?_⟩
    intro i
    fin_cases i <;> dsimp [aligned] <;> grind

private theorem no_three_sorted (n : ℕ) (x y : Fin 3 → ℝ) (hx : Monotone x) (hy : Monotone y)
    (nonx : ∀ i, 0 ≤ x i) (nony : ∀ i, 0 ≤ y i) (first : y 0 < x 0)
    (dis : ∀ i j, x i ≠ y j) (r s t : ℝ) (hr : 0 < r) (hrs : r<s) (hst : s<t)
    (er : (defect n x y).eval r=0) (es : (defect n x y).eval s=0) :
    (defect n x y).eval t ≠ 0 := by
  intro et
  obtain ⟨c,e,hc,hce,hfit⟩ := choose_cuts x y hx hy (nonx 0) first dis
  obtain ⟨u,hu,eu⟩ := rolle_op (n+1) c _ r s hr hc hrs er es
  obtain ⟨v,hv,ev⟩ := rolle_op (n+1) c _ s t (hr.trans hrs) hc hst es et
  obtain ⟨z,hz,ez⟩ := rolle_op n e _ u v (hr.trans hu.1) (hc.trans hce)
    (hu.2.trans hv.1) eu ev
  rw [at_second,sub_eq_zero] at ez
  have high := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 3))) univ_nonempty
    (fun i _ => rise n c e z (x i) (y i) hce ((hr.trans hu.1).trans hz.1) (nonx i) (nony i) (hfit i))
  exact (ne_of_lt high) ez.symm

def shiftedSum (d : ℕ) (x : Fin 3 → ℝ) (z : ℝ) := ∑ i, (z+x i)^d

theorem no_three (d : ℕ) (hd : 3 ≤ d) (x y : Fin 3 → ℝ)
    (nonx : ∀ i, 0 ≤ x i) (nony : ∀ i, 0 ≤ y i) (dis : ∀ i j, x i ≠ y j)
    (r s t : ℝ) (hr : 0 < r) (hrs : r<s) (hst : s<t)
    (er : shiftedSum d x r = shiftedSum d y r) (es : shiftedSum d x s = shiftedSum d y s) :
    shiftedSum d x t ≠ shiftedSum d y t := by
  intro et
  let a := x ∘ Tuple.sort x
  let b := y ∘ Tuple.sort y
  have data (z : ℝ) (eq : shiftedSum d x z = shiftedSum d y z) :
      (defect (d-3) a b).eval z=0 := by
    simp only [defect,eval_sub,sub_eq_zero,eval_finsetSum,eval_pow,eval_add,eval_X,eval_C,
      Nat.sub_add_cancel hd]
    exact (Equiv.sum_comp (Tuple.sort x) (fun i => (z+x i)^d)).trans
      (eq.trans (Equiv.sum_comp (Tuple.sort y) (fun i => (z+y i)^d)).symm)
  have sep : ∀ i j, a i ≠ b j := fun i j => dis _ _
  by_cases f : b 0 < a 0
  · exact no_three_sorted (d-3) a b (Tuple.monotone_sort x) (Tuple.monotone_sort y)
      (fun i => nonx _) (fun i => nony _) f sep r s t hr hrs hst (data r er) (data s es) (data t et)
  · have swap (z : ℝ) (h : (defect (d-3) a b).eval z=0) : (defect (d-3) b a).eval z=0 := by
      simp only [defect,eval_sub,sub_eq_zero] at h ⊢
      exact h.symm
    exact no_three_sorted (d-3) b a (Tuple.monotone_sort y) (Tuple.monotone_sort x)
      (fun i => nony _) (fun i => nonx _) (lt_of_le_of_ne (le_of_not_gt f) (sep 0 0))
      (fun i j => (sep j i).symm) r s t hr hrs hst (swap _ (data r er))
      (swap _ (data s es)) (swap _ (data t et))

theorem at_most_two (d : ℕ) (hd : 3 ≤ d) (x y : Fin 3 → ℝ)
    (nonx : ∀ i, 0 ≤ x i) (nony : ∀ i, 0 ≤ y i) (dis : ∀ i j, x i ≠ y j)
    (R : Finset ℝ) (positive : ∀ t ∈ R, 0 < t) :
    (R.filter (fun t => shiftedSum d x t = shiftedSum d y t)).card ≤ 2 := by
  classical
  by_contra! big
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp big
  have impossible {p q s : ℝ}
      (hp : p ∈ R.filter (fun t => shiftedSum d x t = shiftedSum d y t))
      (hq : q ∈ R.filter (fun t => shiftedSum d x t = shiftedSum d y t))
      (hs : s ∈ R.filter (fun t => shiftedSum d x t = shiftedSum d y t))
      (pq : p < q) (qs : q < s) : False :=
    no_three d hd x y nonx nony dis p q s (positive p (mem_filter.mp hp).1) pq qs
      (mem_filter.mp hp).2 (mem_filter.mp hq).2 (mem_filter.mp hs).2
  rcases lt_or_gt_of_ne ab with h₁|h₁ <;> rcases lt_or_gt_of_ne ac with h₂|h₂ <;>
    rcases lt_or_gt_of_ne bc with h₃|h₃ <;>
    first | exact impossible ha hb hc h₁ h₃ | exact impossible hb ha hc h₁ h₂
          | exact impossible ha hc hb h₂ h₃ | exact impossible hc ha hb h₂ h₁
          | exact impossible hb hc ha h₃ h₂ | exact impossible hc hb ha h₃ h₁

open TripleShiftBudget (Row coords count_shifts)

def collisions (d : ℕ) (A : Finset ℝ) (t : ℝ) := by
  classical
  exact (univ : Finset (Row A × Row A)).filter fun z =>
    (∀ i j, coords z.1 i ≠ coords z.2 j) ∧ shiftedSum d (coords z.1) t = shiftedSum d (coords z.2) t

theorem total (d : ℕ) (hd : 3 ≤ d) (A R : Finset ℝ) (ha : ∀ a ∈ A, 0 ≤ a)
    (hr : ∀ r ∈ R, 0 < r) :
    (∑ r ∈ R, (collisions d A r).card) ≤ 2*A.card^6 := by
  classical
  let U := (univ : Finset (Row A × Row A))
  let rel (z : Row A × Row A) (r : ℝ) :=
    (∀ i j, coords z.1 i ≠ coords z.2 j) ∧ shiftedSum d (coords z.1) r = shiftedSum d (coords z.2) r
  have nonneg (x : Row A) (i : Fin 3) : 0 ≤ coords x i := ha _ (x i).property
  have per (z : Row A × Row A) (_ : z ∈ U) : (R.filter (rel z)).card ≤ 2 := by
    by_cases sep : ∀ i j, coords z.1 i ≠ coords z.2 j
    · simpa [rel,sep] using at_most_two d hd _ _ (nonneg z.1) (nonneg z.2) sep R hr
    · simp [rel,sep]
  apply (count_shifts U R rel per).trans
  exact le_of_eq (by simp [U,Row,Fintype.card_pi]; ring)

end
end PowerShiftRigidity
