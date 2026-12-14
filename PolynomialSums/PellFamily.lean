import PolynomialSums.Defect

/-! A Pell family attaining a positive square-root correction. -/
namespace SharpCubic

/-- The equation comes from (850s+359)^2 - 17(10p+5)^2 = 6056. -/
def PellPair (s p : ℤ) : Prop := 0 ≤ s ∧ 0 ≤ p ∧ p*(p+1) = 425*s^2+359*s+72

theorem pell_next {s p : ℤ} (w : PellPair s p) :
    ∃ u v, s < u ∧ PellPair u v := by
  obtain ⟨a,c,e⟩ := w
  refine ⟨41270070401*s+2001892464*p+18431481848,
    850804297200*s+41270070401*p+379974732488,by omega,by omega,by omega,?_⟩
  linear_combination e

theorem pell_unbounded (n : ℕ) : ∃ s p : ℤ, (n : ℤ) ≤ s ∧ PellPair s p := by
  induction n with
  | zero => exact ⟨0,8,by norm_num,by decide,by decide,by norm_num⟩
  | succ n ih =>
    obtain ⟨s,p,lo,w⟩ := ih
    obtain ⟨u,v,lt,j⟩ := pell_next w
    exact ⟨u,v,by omega,j⟩

def pellWidth (s : ℤ) := 3000*s^2+2580*s+547

def pellStart (s : ℤ) :=
  1000000*s^4+1720000*s^3+1103100*s^2+312612*s+33032

theorem pell_excess (s : ℤ) :
    18*pellStart s-2*(pellWidth s)^2+7*pellWidth s = 36*s-13 := by
  unfold pellStart pellWidth
  ring

theorem pell_collision {s p : ℤ} (w : PellPair s p) : Unequal (pellStart s) (pellWidth s) := by
  obtain ⟨hs,hp,eq⟩ := w
  have lo : 15*s+7 ≤ p := by
    by_contra! h
    have m := mul_le_mul h.le (show p+1 ≤ 15*s+8 by omega) (by omega) (by omega)
    linarith only [m,eq,hs,sq_nonneg s]
  have hi : p ≤ 21*s+9 := by
    by_contra! h
    have m := mul_le_mul h.le (show 21*s+10 ≤ p+1 by omega) (by omega) hp
    linarith only [m,eq,hs,sq_nonneg s]
  let a := 1000*s^2+855*s+182
  let t := 1000*s^2+870*s+189
  let H := pellWidth s
  have sq := sq_nonneg s
  have ca : 1 < a-p := by unfold a; omega
  have ct : a-p < t := by unfold a t; omega
  have cu : t < a+1+p := by unfold a t; omega
  have ch : a+1+p < H := by unfold a H pellWidth; omega
  change Unequal (pellStart s) H
  refine ⟨![a-p,t,a+1+p],![0,1,H],?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  · intro i; fin_cases i <;> simp <;> omega
  · intro i j e; fin_cases i <;> fin_cases j <;> simp at e ⊢ <;> omega
  · intro i j e; fin_cases i <;> fin_cases j <;> simp at e ⊢ <;> omega
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
  · simp [Fin.sum_univ_three]
    have id : (pellStart s+(a-p))^3+(pellStart s+t)^3+(pellStart s+(a+1+p))^3 =
        (pellStart s+a)^3+(pellStart s+t)^3+(pellStart s+(a+1))^3 +
        3*(2*(pellStart s+a)+1)*(425*s^2+359*s+72) := by
      linear_combination 3*(2*(pellStart s+a)+1)*eq
    rw [id]
    unfold a t H pellWidth pellStart
    ring
  · simp [Fin.sum_univ_three,a,t,H,pellWidth]
    ring

/-- For arbitrarily large widths the error above the quadratic and linear terms
is positive and at least sqrt(H/3), with all six entries distinct. -/
theorem square_root_lower (N : ℤ) :
    ∃ H b : ℤ, N ≤ H ∧ 256 ≤ H ∧ 0 < b ∧ Unequal b H ∧
      0 < 18*b-2*H^2+7*H ∧ H ≤ 3*(18*b-2*H^2+7*H)^2 := by
  obtain ⟨s,p,h,w⟩ := pell_unbounded (N.toNat+10)
  have large : 10 ≤ s := by omega
  have sq := sq_nonneg s
  have pos : 0 < s := by omega
  refine ⟨pellWidth s,pellStart s,?_,?_,?_,pell_collision w,?_,?_⟩
  · unfold pellWidth; omega
  · unfold pellWidth; omega
  · unfold pellStart; positivity
  · rw [pell_excess]; omega
  · rw [pell_excess]
    unfold pellWidth
    linarith only [large,mul_le_mul_of_nonneg_right large pos.le]

end SharpCubic
