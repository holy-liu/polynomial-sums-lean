import Mathlib

namespace PolynomialTripleRigidity
open Finset Polynomial

private def liftSeq (r : ℤ) (s : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => r * liftSeq r s n + s n

private theorem lift_nonneg {r : ℤ} (hr : 0 ≤ r) {s : ℕ → ℤ} (hs : ∀ k, 0 ≤ s k) :
    ∀ k, 0 ≤ liftSeq r s k
  | 0 => le_rfl
  | k+1 => add_nonneg (mul_nonneg hr (lift_nonneg hr hs k)) (hs k)

private theorem lift_growth {a r : ℤ} (hr : 0 ≤ r) {s : ℕ → ℤ}
    (h₀ : 0 ≤ s 0) (hs : ∀ k, a*s k ≤ s (k+1)) :
    ∀ k, a*liftSeq r s k ≤ liftSeq r s (k+1) := by
  intro k
  induction k with
  | zero => simpa [liftSeq] using h₀
  | succ k ih =>
    have h := add_le_add (mul_le_mul_of_nonneg_left ih hr) (hs k)
    calc
      _ = r*(a*liftSeq r s k)+a*s k := by simp only [liftSeq]; ring
      _ ≤ _ := h

private def B (a b : ℤ) := liftSeq b (a^·)
private def Cc (a b c : ℤ) := liftSeq c (B a b)
private def D (a b c t : ℤ) := liftSeq t (Cc a b c)
private def R (a b c t : ℤ) (m : ℕ) :=
  a^m+(t-a)*B a b m+(t-a)*(t-b)*Cc a b c m
private def G (a b c t : ℤ) := (t-a)*(t-b)*(t-c)

private theorem newton (a b c t : ℤ) (m : ℕ) :
    t^m = R a b c t m + G a b c t * D a b c t m := by
  induction m with
  | zero => simp [R,B,Cc,D,liftSeq]
  | succ m ih =>
    simp only [R,G] at ih ⊢
    simp only [B,Cc,D,liftSeq,pow_succ]
    unfold B Cc D at ih
    dsimp [B,Cc] at ih
    linear_combination t*ih

private theorem kernel_pos (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hl : 0 < P.leadingCoeff) (a b c t : ℤ)
    (ha : (∑ k ∈ range P.natDegree, |P.coeff k|) < a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 < ∑ k ∈ range (P.natDegree+1), P.coeff k * D a b c t k := by
  let d := P.natDegree
  let L := ∑ k ∈ range d, |P.coeff k|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha' : 1 ≤ a := by change L < a at ha; omega
  have b0 := lift_nonneg hb (fun k => pow_nonneg (show 0 ≤ a by omega) k)
  have c0 := lift_nonneg hc b0
  have g0 := lift_nonneg ht c0
  have bg := lift_growth (a := a) hb (s := (a^·)) (by simp)
    (fun k => by simp [pow_succ, mul_comm])
  have cg := lift_growth hc (b0 0) bg
  have gg : ∀ k, a * D a b c t k ≤ D a b c t (k+1) := lift_growth ht (c0 0) cg
  have nn (k : ℕ) : 0 ≤ D a b c t k := g0 k
  have mon : Monotone (D a b c t) := monotone_nat_of_le_succ (fun k =>
    (by nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) (nn k)] :
      D a b c t k ≤ a*D a b c t k).trans (gg k))
  have one : D a b c t 3 = 1 := by simp [D,Cc,B,liftSeq]
  have pos : 0 < D a b c t d := by
    have hh := mon (show 3 ≤ d from hd)
    rw [one] at hh
    omega
  let v := D a b c t (d-1)
  have prev : a*v ≤ D a b c t d := by
    have hh := gg (d-1)
    rwa [Nat.sub_add_cancel (show 1 ≤ d by dsimp [d]; omega)] at hh
  have low : -(L*v) ≤ ∑ k ∈ range d, P.coeff k * D a b c t k := by
    dsimp only [L]
    rw [Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have t₁ := mul_le_mul_of_nonneg_left (mon (show k ≤ d-1 by omega)) (abs_nonneg (P.coeff k))
    have t₂ := mul_le_mul_of_nonneg_right (neg_abs_le (P.coeff k)) (nn k)
    dsimp [v]
    linarith
  have ht₁ : D a b c t d ≤ P.coeff d*D a b c t d := by
    change 0 < P.coeff d at hl
    nlinarith [mul_nonneg (show 0 ≤ P.coeff d-1 by omega) (nn d)]
  change 0 < (∑ k ∈ range (d+1), _)
  rw [sum_range_succ]
  change L < a at ha
  by_cases hv : v=0
  · rw [hv,mul_zero,neg_zero] at low
    linarith
  · have hp : 0 < v := lt_of_le_of_ne (nn _) (Ne.symm hv)
    have hh := mul_lt_mul_of_pos_right ha hp
    linarith

def lin (x : Fin 3 → ℤ) := x 0+x 1+x 2
def quad (x : Fin 3 → ℤ) := x 0^2+x 1^2+x 2^2

private theorem defect_identity (P : Polynomial ℤ) (x y : Fin 3 → ℤ)
    (h₁ : lin x = lin y) (h₂ : quad x = quad y) :
    (∑ i, P.eval (y i)) - (∑ i, P.eval (x i)) =
      G (x 0) (x 1) (x 2) (y 0) *
      ∑ i, ∑ k ∈ range (P.natDegree+1), P.coeff k * D (x 0) (x 1) (x 2) (y i) k := by
  let a := x 0
  let b := x 1
  let c := x 2
  let K := y 0*y 1*y 2-a*b*c
  have pairEq : a*b+a*c+b*c=y 0*y 1+y 0*y 2+y 1*y 2 := by
    dsimp only [a,b,c]
    dsimp [lin] at h₁
    dsimp [quad] at h₂
    have hsq := congrArg (fun z : ℤ => z^2) h₁
    nlinarith only [hsq,h₂]
  have fixed (i : Fin 3) : G a b c (y i) = K := by
    dsimp [G,K]
    change a+b+c = y 0+y 1+y 2 at h₁
    fin_cases i <;> dsimp <;>
      first | linear_combination -(y 0)^2*h₁+y 0*pairEq
            | linear_combination -(y 1)^2*h₁+y 1*pairEq
            | linear_combination -(y 2)^2*h₁+y 2*pairEq
  have rx (i : Fin 3) : G a b c (x i)=0 := by
    fin_cases i <;> simp [G,a,b,c]
  have remEq (k : ℕ) :
      (∑ i, R a b c (x i) k) = ∑ i, R a b c (y i) k := by
    simp only [R,Fin.sum_univ_three]
    dsimp [lin] at h₁
    dsimp [quad] at h₂
    linear_combination (B a b k-(a+b)*Cc a b c k)*h₁+Cc a b c k*h₂
  have dif (k : ℕ) :
      (∑ i, (y i)^k) - (∑ i, (x i)^k) = K * ∑ i, D a b c (y i) k := by
    conv_lhs =>
      congr
      · arg 2; ext i; rw [newton a b c, fixed i]
      · arg 2; ext i; rw [newton a b c, rx i, zero_mul, add_zero]
    rw [sum_add_distrib,← mul_sum, remEq]; ring
  have expandP (v : Fin 3 → ℤ) :
      (∑ i, P.eval (v i)) =
      ∑ k ∈ range (P.natDegree+1), P.coeff k * ∑ i, (v i)^k := by
    simp_rw [eval_eq_sum_range, mul_sum]
    exact sum_comm
  have combined : (∑ i, P.eval (y i))-(∑ i, P.eval (x i)) =
      K * ∑ i, ∑ k ∈ range (P.natDegree+1), P.coeff k * D a b c (y i) k := by
    rw [expandP,expandP,← sum_sub_distrib, sum_comm (s := univ), mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← mul_sub, dif, ← mul_sum]
    ring
  rw [← fixed 0] at combined
  exact combined

theorem product_dvd_defect (P : Polynomial ℤ) (x y : Fin 3 → ℤ)
    (h₁ : lin x = lin y) (h₂ : quad x = quad y) :
    (y 0-x 0)*(y 0-x 1)*(y 0-x 2) ∣ (∑ i, P.eval (y i))-(∑ i, P.eval (x i)) :=
  ⟨_,defect_identity P x y h₁ h₂⟩

/-- The input rows may contain repetitions. -/
theorem no_collision (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (hl : 0 < P.leadingCoeff) (x y : Fin 3 → ℤ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (large : (∑ k ∈ range P.natDegree, |P.coeff k|) < x 0)
    (dis : ∀ i j, x i ≠ y j)
    (h₁ : lin x = lin y) (h₂ : quad x = quad y) :
    (∑ i, P.eval (x i)) ≠ ∑ i, P.eval (y i) := by
  have combined := defect_identity P x y h₁ h₂
  have nz : G (x 0) (x 1) (x 2) (y 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm (dis 0 0)))
      (sub_ne_zero.mpr (Ne.symm (dis 1 0)))) (sub_ne_zero.mpr (Ne.symm (dis 2 0)))
  have pos : 0 < ∑ i, ∑ k ∈ range (P.natDegree+1), P.coeff k * D (x 0) (x 1) (x 2) (y i) k :=
    sum_pos (fun i _ => kernel_pos P hd hl _ _ _ _ large (hx 1) (hx 2) (hy i)) univ_nonempty
  intro e
  rw [e,sub_self] at combined
  exact mul_ne_zero nz (ne_of_gt pos) combined.symm

/-- A uniform bound on the coordinates of every disjoint collision on the
common linear and quadratic moment slice, independent of the support. -/
theorem finite_box (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (x y : Fin 3 → ℤ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (dis : ∀ i j, x i ≠ y j) (h₁ : lin x = lin y) (h₂ : quad x = quad y)
    (eqv : (∑ i, P.eval (x i)) = ∑ i, P.eval (y i)) :
    ∀ i, x i ≤ ∑ k ∈ range P.natDegree, |P.coeff k| ∧
         y i ≤ ∑ k ∈ range P.natDegree, |P.coeff k| := by
  have side (Q : Polynomial ℤ) (dh : 3 ≤ Q.natDegree) (pos : 0 < Q.leadingCoeff)
      (v w : Fin 3 → ℤ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
      (sep : ∀ i j, v i ≠ w j) (el : lin v=lin w) (es : quad v=quad w)
      (eqQ : (∑ i, Q.eval (v i)) = ∑ i, Q.eval (w i)) (j : Fin 3) :
      v j ≤ ∑ k ∈ range Q.natDegree, |Q.coeff k| := by
    by_contra! hj
    let e := Equiv.swap (0 : Fin 3) j
    have rep (f : ℤ → ℤ) : (∑ i, f (v (e i))) = ∑ i, f (v i) :=
      Equiv.sum_comp e (fun i => f (v i))
    have vl : lin (v ∘ e)=lin v := by simpa [lin,Fin.sum_univ_three] using rep id
    have vs : quad (v ∘ e)=quad v := by simpa [quad,Fin.sum_univ_three] using rep (·^2)
    apply no_collision Q dh pos (v ∘ e) w (fun i => hv _) hw
      (by simpa [e] using hj) (fun i k => sep _ k) (vl.trans el) (vs.trans es)
    exact (rep Q.eval).trans eqQ
  have both (Q : Polynomial ℤ) (dh : 3 ≤ Q.natDegree) (pos : 0 < Q.leadingCoeff)
      (eqQ : (∑ i, Q.eval (x i)) = ∑ i, Q.eval (y i)) (i : Fin 3) :=
    And.intro (side Q dh pos x y hx hy dis h₁ h₂ eqQ i)
      (side Q dh pos y x hy hx (fun j k => Ne.symm (dis k j)) h₁.symm h₂.symm eqQ.symm i)
  intro i
  by_cases hp : 0 < P.leadingCoeff
  · exact both P hd hp eqv i
  · have hn : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
      intro h
      simp [h] at hd)
    simpa using both (-P) (by simpa using hd) (by rw [leadingCoeff_neg]; omega)
      (by simpa using congrArg Neg.neg eqv) i

end PolynomialTripleRigidity

namespace CubicProgressionHeight

def moment (x : Fin 3 → ℤ) (i : ℕ) : ℤ := ∑ j, (x j)^i

private theorem root_identity (z : ℤ) (x : Fin 3 → ℤ) :
    6*(z-x 0)*(z-x 1)*(z-x 2) =
    6*z^3-6*moment x 1*z^2+3*((moment x 1)^2-moment x 2)*z-
    ((moment x 1)^3-3*moment x 1*moment x 2+2*moment x 3) := by
  simp only [moment, Fin.sum_univ_three, pow_one]
  ring

private theorem common_of_equal (x y : Fin 3 → ℤ)
    (h₁ : moment x 1 = moment y 1) (h₂ : moment x 2 = moment y 2)
    (h₃ : moment x 3 = moment y 3) : ∃ i, x 0 = y i := by
  have h := root_identity (x 0) x
  rw [h₁,h₂,h₃, ← root_identity (x 0) y] at h
  simp only [sub_self,mul_zero,zero_mul,eq_comm (a := (0:ℤ)),mul_eq_zero,
    OfNat.ofNat_ne_zero,false_or,sub_eq_zero] at h
  rcases h with (a|a)|a
  · exact ⟨0,a⟩
  · exact ⟨1,a⟩
  · exact ⟨2,a⟩

theorem bounded_diff (x y : Fin 3 → ℤ) (H : ℤ) (i : ℕ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ H) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ H) :
    |moment x i - moment y i| ≤ 3*H^i := by
  have aux (v : Fin 3 → ℤ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ H) :
      0 ≤ moment v i ∧ moment v i ≤ 3*H^i := by
    constructor
    · exact Finset.sum_nonneg fun j _ => pow_nonneg (hv j).1 _
    · calc
        moment v i ≤ ∑ _j : Fin 3, H^i :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hv j).1 (hv j).2 _
        _ = _ := by simp
  have a := aux x hx
  have b := aux y hy
  rw [abs_le]
  omega

private theorem le_abs_of_dvd {a t : ℤ} (h : a ∣ t) (ht : t ≠ 0) :
    a ≤ |t| := by
  exact Int.le_of_dvd (abs_pos.mpr ht) (by simpa using h : a ∣ |t|)

private theorem expand (x : Fin 3 → ℤ) (b q : ℤ) :
    (∑ j, (b+q*x j)^3) =
      3*b^3+3*b^2*q*moment x 1+3*b*q^2*moment x 2+q^3*moment x 3 := by
  simp only [moment,Fin.sum_univ_three,pow_one]
  ring

/-- The coordinates are offsets in a primitive affine progression. -/
theorem height_box (b q H : ℤ) (hb : 0 < b) (hq : 0 < q) (hH : 1 ≤ H)
    (cop : IsCoprime b q) (x y : Fin 3 → ℤ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ H) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ H)
    (dis : ∀ i j, x i ≠ y j)
    (eqv : (∑ j, (b+q*x j)^3) = ∑ j, (b+q*y j)^3) :
    b ≤ 3*H^3 ∧ q ≤ 9*H^2 := by
  let u := moment x 1 - moment y 1
  let v := moment x 2 - moment y 2
  let w := moment x 3 - moment y 3
  rw [expand,expand] at eqv
  have e : 3*b^2*u+3*b*q*v+q^2*w=0 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    dsimp [u,v,w]
    linear_combination eqv
  have nontriv : ¬ (u=0 ∧ v=0 ∧ w=0) := by
    rintro ⟨hu,hv,hw⟩
    obtain ⟨i,hi⟩ := common_of_equal x y (sub_eq_zero.mp hu)
      (sub_eq_zero.mp hv) (sub_eq_zero.mp hw)
    exact dis 0 i hi
  have U := bounded_diff x y H 1 hx hy
  have V := bounded_diff x y H 2 hx hy
  have W := bounded_diff x y H 3 hx hy
  change |u| ≤ 3*H^1 at U
  change |v| ≤ 3*H^2 at V
  change |w| ≤ 3*H^3 at W
  simp only [pow_one] at U
  constructor
  · by_cases hw : w = 0
    · have t : 3*b*u+3*q*v=0 := by
        apply mul_left_cancel₀ (ne_of_gt hb)
        linear_combination e-q^2*hw
      have hv : v ≠ 0 := by
        intro hv
        have hu : (3*b)*u=0 := by linear_combination t-3*q*hv
        exact nontriv ⟨(mul_eq_zero.mp hu).resolve_left (by positivity),hv,hw⟩
      have dvd : b ∣ v := cop.dvd_of_dvd_mul_right ⟨-u, by nlinarith only [t]⟩
      have hh := (le_abs_of_dvd dvd hv).trans V
      nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg H)]
    · have dvd : b ∣ w := (cop.pow_right (n := 2)).dvd_of_dvd_mul_left
          ⟨-(3*b*u+3*q*v), by linear_combination e⟩
      exact (le_abs_of_dvd dvd hw).trans W
  · by_cases hu : u=0
    · have t : 3*b*v+q*w=0 := by
        apply mul_left_cancel₀ (ne_of_gt hq)
        linear_combination e-3*b^2*hu
      have hv : v ≠ 0 := by
        intro hv
        have hw : q*w=0 := by linear_combination t-3*b*hv
        exact nontriv ⟨hu,hv,(mul_eq_zero.mp hw).resolve_left (ne_of_gt hq)⟩
      have dvd : q ∣ 3*v := cop.symm.dvd_of_dvd_mul_right ⟨-w, by linear_combination t⟩
      have hh := le_abs_of_dvd dvd (mul_ne_zero (by decide) hv)
      rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at hh
      linarith
    · have dvd : q ∣ 3*u := (cop.pow_left (m := 2)).symm.dvd_of_dvd_mul_right
          ⟨-(3*b*v+q*w), by linear_combination e⟩
      have hh := le_abs_of_dvd dvd (mul_ne_zero (by decide) hu)
      rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ H by omega)]

def base (n : ℤ) := 10*n^3+2*n
def step (n : ℤ) := n^2-1
def leftRow (n : ℤ) : Fin 3 → ℤ := ![0,5*n,7*n]
def rightRow (n : ℤ) : Fin 3 → ℤ := ![2*n-1,2*n+1,8*n]

theorem sharp_family (k : ℤ) (hk : 1 ≤ k) :
    let n := 12*k
    IsCoprime (base n) (step n) ∧
    (∀ i j, leftRow n i ≠ rightRow n j) ∧
    (∑ j, (base n+step n*leftRow n j)^3) =
      ∑ j, (base n+step n*rightRow n j)^3 := by
  dsimp only
  refine ⟨⟨k,-(10*(12*k)*k+1),?_⟩,?_,?_⟩
  · unfold base step
    ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [leftRow,rightRow] <;> omega
  · simp [Fin.sum_univ_three,leftRow,rightRow,base,step]
    ring

/-- The numerator exponent is sharp even for consecutive integer inputs
in a translated interval (unit step). -/
theorem interval_family (k : ℤ) (hk : 2 ≤ k) :
    let n := 3*k
    let b := 18*k^3-11*k
    let x : Fin 3 → ℤ := ![0,3*n-2,3*n+2]
    let y : Fin 3 → ℤ := ![n-1,n+1,4*n]
    (∀ i j, x i ≠ y j) ∧
      (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3 := by
  dsimp only
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · simp [Fin.sum_univ_three]
    ring

end CubicProgressionHeight

namespace QuarticShortInterval
open CubicProgressionHeight Finset Polynomial

private theorem newton4 (x : Fin 3 → ℤ) :
    6*moment x 4 = 8*moment x 1*moment x 3+3*(moment x 2)^2-
      6*(moment x 1)^2*moment x 2+(moment x 1)^4 := by
  simp only [moment,Fin.sum_univ_three,pow_one]
  ring

private theorem variance (x : Fin 3 → ℤ) : 0 ≤ 3*moment x 2-(moment x 1)^2 := by
  simp only [moment,Fin.sum_univ_three,pow_one]
  linarith only [sq_nonneg (x 0-x 1), sq_nonneg (x 0-x 2), sq_nonneg (x 1-x 2)]

private theorem expand (b : ℤ) (x : Fin 3 → ℤ) :
    (∑ i, (b+x i)^4) = 3*b^4+4*b^3*moment x 1+6*b^2*moment x 2+
      4*b*moment x 3+moment x 4 := by
  simp only [moment,Fin.sum_univ_three,pow_one]
  ring

set_option maxHeartbeats 700000 in
theorem height_cases (b H : ℤ) (hH : 1 ≤ H) (hb : H ≤ b)
    (x y : Fin 3 → ℤ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ H)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ H) (dis : ∀ i j, x i ≠ y j)
    (e : (∑ i, (b+x i)^4) = ∑ i, (b+y i)^4) :
    (moment x 1 ≠ moment y 1 ∧ 4*b ≤ 33*H^2) ∨
    (moment x 1 = moment y 1 ∧ b^2 ≤ 15*H^5) := by
  have bp : 0 < b := by omega
  have Hp : 0 < H := by omega
  let u (j : ℕ) := moment x j-moment y j
  have hu (j : ℕ) : |u j| ≤ 3*H^j := bounded_diff x y H j hx hy
  have h₃ : H^3 ≤ b*H^2 := by linarith only [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg H)]
  have h₄ : H^4 ≤ b*H^3 := by linarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ H^3 by positivity)]
  have id : 4*b^3*u 1+6*b^2*u 2+4*b*u 3+u 4=0 := by
    rw [expand,expand] at e
    dsimp [u]; linear_combination e
  by_cases h : moment x 1=moment y 1
  · right
    refine ⟨h,?_⟩
    let s := moment x 1
    let S := 3*b+s
    let F := 3*(moment x 2+moment y 2)-2*s^2
    have s₀ : 0 ≤ s := sum_nonneg (fun i _ => pow_nonneg (hx i).1 _)
    have S₀ : 0 < S := by dsimp [S]; omega
    have uz : u 1=0 := sub_eq_zero.mpr h
    rw [uz,mul_zero,zero_add] at id
    have n₁ := newton4 x
    have n₂ := newton4 y
    rw [← h] at n₂
    have eq' : S*(4*(3*b-s)*u 2+8*u 3)+F*u 2=0 := by
      dsimp [S,F,s,u] at id ⊢
      linear_combination 6*id+n₂-n₁
    have v₁ := variance x
    have v₂ := variance y
    rw [← h] at v₂
    have un : u 2 ≠ 0 := by
      intro z
      have qq : moment x 2=moment y 2 := sub_eq_zero.mp z
      let X' := fun i : Fin 3 => b+x i
      let Y' := fun i : Fin 3 => b+y i
      have all := PolynomialTripleRigidity.finite_box (X^4 : Polynomial ℤ) (by simp)
        X' Y' (fun i => add_nonneg (by omega) (hx i).1) (fun i => add_nonneg (by omega) (hy i).1)
        (fun i j eq => dis i j (add_left_cancel eq))
        (by simp only [moment,Fin.sum_univ_three,pow_one] at h
            dsimp [PolynomialTripleRigidity.lin,X',Y']; linear_combination h)
        (by simp only [moment,Fin.sum_univ_three,pow_one] at h qq
            dsimp [PolynomialTripleRigidity.quad,X',Y']; linear_combination 2*b*h+qq)
        (by simpa [X',Y'] using e) 0
      have ub : b+x 0 ≤ 0 := by simpa [X',sum_range_succ,coeff_X_pow] using all.1
      have := (hx 0).1
      omega
    have F₀ : 0 < F := by
      dsimp [F,s]
      change moment x 2-moment y 2 ≠ 0 at un
      omega
    have peak (v : Fin 3 → ℤ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ H) : moment v 2 ≤ 3*H^2 := by
      have hc := bounded_diff v (fun _ => 0) H 2 hv (fun _ => ⟨le_rfl,by omega⟩)
      simpa [moment,Fin.sum_univ_three,abs_of_nonneg (show 0 ≤ v 0^2+v 1^2+v 2^2 by positivity)] using hc
    have Fu : F ≤ 18*H^2 := by dsimp [F]; linarith only [peak x hx,peak y hy,sq_nonneg s]
    have dvd : S ∣ F*u 2 := ⟨-(4*(3*b-s)*u 2+8*u 3),by linear_combination eq'⟩
    have Ss := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (ne_of_gt F₀) un))
      ((dvd_abs S (F*u 2)).mpr dvd)
    rw [abs_mul,abs_of_pos F₀] at Ss
    have fb : 3*b ≤ 18*H^2*|u 2| :=
      (show 3*b ≤ S by dsimp [S]; omega).trans (Ss.trans (mul_le_mul_of_nonneg_right Fu (abs_nonneg _)))
    have tr := abs_add_le (4*b*u 3) (u 4)
    rw [show 4*b*u 3+u 4=-(6*b^2*u 2) by linarith only [id],abs_neg,
        abs_mul (6*b^2) (u 2),abs_mul (4*b) (u 3),
        abs_of_nonneg (show 0 ≤ 6*b^2 by positivity),abs_of_nonneg (show 0 ≤ 4*b by positivity)] at tr
    have hstar : 2*b * |u 2| ≤ 5*H^3 := by
      apply le_of_mul_le_mul_right (a := b) _ (by omega)
      linarith only [tr,mul_le_mul_of_nonneg_left (hu 3) (show 0 ≤ 4*b by positivity),hu 4,h₄]
    linarith only [mul_le_mul_of_nonneg_right fb (show 0 ≤ b by omega),
      mul_le_mul_of_nonneg_left hstar (sq_nonneg H)]
  · left
    refine ⟨h,?_⟩
    have nz : 1 ≤ |u 1| := by have hp := abs_pos.mpr (sub_ne_zero.mpr h); change 0 < |u 1| at hp; omega
    have tr : |6*b^2*u 2+4*b*u 3+u 4| ≤ |6*b^2*u 2| + |4*b*u 3| + |u 4| := by
      linarith only [abs_add_le (6*b^2*u 2+4*b*u 3) (u 4),
        abs_add_le (6*b^2*u 2) (4*b*u 3)]
    rw [show 6*b^2*u 2+4*b*u 3+u 4=-(4*b^3*u 1) by linarith only [id],abs_neg] at tr
    simp only [abs_mul,abs_of_nonneg (show 0 ≤ b by omega), abs_pow,
      abs_of_nonneg (by decide : (0:ℤ)≤4),abs_of_nonneg (by decide : (0:ℤ)≤6)] at tr
    have w := mul_le_mul_of_nonneg_left nz (show 0 ≤ 4*b^3 by positivity)
    have u₂ := mul_le_mul_of_nonneg_left (hu 2) (show 0 ≤ 6*b^2 by positivity)
    have u₃ := mul_le_mul_of_nonneg_left (hu 3) (show 0 ≤ 4*b by positivity)
    have hb₃ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ b by omega)
    apply le_of_mul_le_mul_right (a := b^2) _ (by positivity)
    linarith only [tr,w,u₂,u₃,hu 4,h₄,hb₃]

end QuarticShortInterval

namespace PolynomialProgressionHeight
open Polynomial Finset CubicProgressionHeight

private abbrev Index := Σ _ : ℕ, ℕ
private def terms (d : ℕ) : Finset Index := (range (d+1)).sigma (fun k => range (k+1))
private def weight (P : Polynomial ℤ) (s : Index) : ℤ := P.coeff s.1 * s.1.choose s.2
def mass (P : Polynomial ℤ) : ℤ := ∑ s ∈ terms P.natDegree, |weight P s|
private def scale (b q : ℤ) (s : Index) := b^(s.1-s.2)*q^s.2
private def diff (x y : Fin 3 → ℤ) (j : ℕ) := moment x j - moment y j

private theorem expand (P : Polynomial ℤ) (b q : ℤ) (x : Fin 3 → ℤ) :
    (∑ i, P.eval (b+q*x i)) =
      ∑ s ∈ terms P.natDegree, weight P s * scale b q s * moment x s.2 := by
  have e (t : ℤ) : P.eval (b+q*t) =
      ∑ s ∈ terms P.natDegree, weight P s * scale b q s * t^s.2 := by
    rw [eval_eq_sum_range,add_comm b, terms,sum_sigma]
    apply sum_congr rfl
    intro k hk
    rw [add_pow, mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [weight,scale,mul_pow]
    ring
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  exact (mul_sum ..).symm

private theorem small_term {b Z : ℤ} {j k m d : ℕ}
    (hb : 1 ≤ b) (hZ : 1 ≤ Z) (hZb : Z ≤ b)
    (hj : m ≤ j) (hjk : j ≤ k) (hk : k ≤ d) (ne : k ≠ d ∨ j ≠ m) :
    b^(k-j)*Z^j ≤ b^(d-m-1)*Z^(m+1) := by
  by_cases h : j=m
  · subst j
    exact mul_le_mul (pow_le_pow_right₀ hb (by omega)) (pow_le_pow_right₀ hZ (by omega))
      (by positivity) (by positivity)
  · obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ j by omega)
    have zle := pow_le_pow_left₀ (show 0 ≤ Z by omega) hZb l
    calc
      _ = b^(k-j)*Z^l*Z^(m+1) := by rw [hl, pow_add]; ring
      _ ≤ b^(k-j)*b^l*Z^(m+1) := by gcongr
      _ ≤ _ := by
        rw [← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by omega)) (by positivity)

private theorem gap (P : Polynomial ℤ) (b q H : ℤ) (m : ℕ) (hm : m < P.natDegree)
    (hb : 1 ≤ b) (hq : 1 ≤ q) (hH : 1 ≤ H) (width : q*H ≤ b)
    (x y : Fin 3 → ℤ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ H) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ H)
    (zero : ∀ j < m, diff x y j=0) (nonzero : diff x y m ≠ 0)
    (eqv : (∑ i, P.eval (b+q*x i)) = ∑ i, P.eval (b+q*y i)) :
    b ≤ 3*mass P*q*H^(m+1) := by
  let d := P.natDegree
  let s₀ : Index := ⟨d,m⟩
  let S := terms d
  let E (s : Index) := weight P s * scale b q s * diff x y s.2
  have mem : s₀ ∈ S := by
    apply mem_sigma.mpr
    exact ⟨mem_range.mpr (Nat.lt_succ_self _), mem_range.mpr (by dsimp [s₀,d]; omega)⟩
  have total : ∑ s ∈ S, E s = 0 := by
    rw [expand,expand] at eqv
    simp only [E,diff,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr eqv
  have er := sum_erase_add (s := S) E mem
  rw [total] at er
  have nz : weight P s₀ * diff x y m ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) nonzero
    · change P.leadingCoeff ≠ 0
      exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hm)
    · exact_mod_cast (Nat.choose_pos hm.le).ne'
  let U := 3*b^(d-m-1)*(q*H)^(m+1)
  have U₀ : 0 ≤ U := by dsimp [U]; positivity
  have tail (s : Index) (hs : s ∈ S.erase s₀) : |E s| ≤ |weight P s| * U := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hs
    obtain ⟨hk,hj⟩ := mem_sigma.mp hmem
    have jk : s.2 ≤ s.1 := by simpa only [mem_range,Nat.lt_succ_iff] using hj
    have kd : s.1 ≤ d := by simpa only [mem_range,Nat.lt_succ_iff] using hk
    by_cases low : s.2 < m
    · simp only [E,zero _ low,mul_zero,abs_zero]
      positivity
    · have distinct : s.1 ≠ d ∨ s.2 ≠ m := by
        by_contra! eq
        apply hne
        rcases s with ⟨k,j⟩
        obtain ⟨rfl,rfl⟩ := eq
        rfl
      have smaller := small_term hb (show 1 ≤ q*H by nlinarith [mul_nonneg (show 0≤q-1 by omega) (show 0≤H-1 by omega)])
        width (Nat.le_of_not_gt low) jk kd distinct
      have size := bounded_diff x y H s.2 hx hy
      change |diff x y s.2| ≤ 3*H^s.2 at size
      rw [show E s = weight P s*(scale b q s * diff x y s.2) by dsimp [E]; ring,
          abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ scale b q s by dsimp [scale]; positivity)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ scale b q s*(3*H^s.2) :=
          mul_le_mul_of_nonneg_left size (by dsimp [scale]; positivity)
        _ = 3*(b^(s.1-s.2)*(q*H)^s.2) := by simp only [scale,mul_pow]; ring
        _ ≤ U := by dsimp [U]; linarith only [smaller]
  have topsize : b^(d-m)*q^m ≤ |E s₀| := by
    have h := (abs_pos.mpr nz)
    have h' : (1:ℤ) ≤ |weight P s₀ * diff x y m| := by omega
    have ee : E s₀ = (weight P s₀*diff x y m)*(b^(d-m)*q^m) := by
      dsimp [E,scale,s₀]; ring
    rw [ee,abs_mul,abs_of_nonneg (show 0 ≤ b^(d-m)*q^m by positivity)]
    exact le_mul_of_one_le_left (by positivity) h'
  have bound : |E s₀| ≤ mass P*U := by
    rw [show E s₀ = -(∑ s ∈ S.erase s₀,E s) by omega, abs_neg]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum tail).trans
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ U₀
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => abs_nonneg _
  have combine := topsize.trans bound
  let Z := b^(d-m-1)*q^m
  have Zpos : 0 < Z := by dsimp [Z]; positivity
  apply le_of_mul_le_mul_right (a := Z) _ Zpos
  have de : d-m=(d-m-1)+1 := by dsimp [d]; omega
  calc
    _ = b^(d-m)*q^m := by rw [de,pow_succ]; dsimp [Z]; ring
    _ ≤ _ := combine
    _ = _ := by dsimp [Z,U]; rw [mul_pow,pow_succ q]; ring

/-- A coefficient-dependent constant, uniform in both the progression and
its support. -/
def cutoff (P : Polynomial ℤ) : ℤ :=
  1 + (∑ k ∈ range P.natDegree, |P.coeff k|) + 3*mass P

theorem far_progression (P : Polynomial ℤ) (hd : 3 ≤ P.natDegree)
    (b q H : ℤ) (hq : 1 ≤ q) (hH : 1 ≤ H) (far : cutoff P*q*H^3 < b)
    (x y : Fin 3 → ℤ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ H) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ H)
    (dis : ∀ i j, x i ≠ y j) :
    (∑ i, P.eval (b+q*x i)) ≠ ∑ i, P.eval (b+q*y i) := by
  intro eqv
  let L := ∑ k ∈ range P.natDegree, |P.coeff k|
  have L₀ : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  have M₀ : 0 ≤ mass P := sum_nonneg fun _ _ => abs_nonneg _
  have K : 1 ≤ cutoff P := by change 1 ≤ 1+L+3*mass P; omega
  have H₃ : 1 ≤ H^3 := one_le_pow₀ hH
  have width : q*H ≤ cutoff P*q*H^3 := by
    exact mul_le_mul (le_mul_of_one_le_left (by omega) K)
      (by simpa using pow_le_pow_right₀ hH (show 1 ≤ 3 by decide)) (by omega) (by positivity)
  have hb : 1 ≤ b := by
    have h := mul_le_mul hq hH (by decide : (0:ℤ)≤1) (show 0≤q by omega)
    nlinarith only [h,width,far]
  have hzero : diff x y 0=0 := by simp [diff,moment]
  have z (m : ℕ) (hm : m ≤ 2) (base : ∀ j < m, diff x y j=0) : diff x y m=0 := by
    by_contra! hn
    have h := gap P b q H m (by omega) hb hq hH (width.trans far.le) x y hx hy base hn eqv
    have c : 3*mass P ≤ cutoff P := by change 3*mass P ≤ 1+L+3*mass P; omega
    have hi : 3*mass P*q*H^(m+1) ≤ cutoff P*q*H^3 :=
      mul_le_mul (by gcongr) (pow_le_pow_right₀ hH (by omega)) (by positivity) (by positivity)
    omega
  have e₁ := z 1 (by decide) (fun j hj => by interval_cases j; exact hzero)
  have e₂ := z 2 (by decide) (fun j hj => by interval_cases j <;> assumption)
  simp only [diff,moment,Fin.sum_univ_three,pow_one] at e₁ e₂
  let X' (i : Fin 3) := b+q*x i
  let Y' (i : Fin 3) := b+q*y i
  have all := PolynomialTripleRigidity.finite_box P hd X' Y'
    (fun i => add_nonneg (by omega) (mul_nonneg (by omega) (hx i).1))
    (fun i => add_nonneg (by omega) (mul_nonneg (by omega) (hy i).1))
    (fun i j eq => dis i j (mul_left_cancel₀ (show q ≠ 0 by omega) (add_left_cancel eq)))
    (by dsimp [PolynomialTripleRigidity.lin,X',Y']; linear_combination q*e₁)
    (by dsimp [PolynomialTripleRigidity.quad,X',Y']; linear_combination 2*b*q*e₁+q^2*e₂) eqv 0
  have lb : L ≤ cutoff P*q*H^3 :=
    (by change L ≤ 1+L+3*mass P; omega : L ≤ cutoff P).trans
      ((le_mul_of_one_le_right (by omega) hq).trans (le_mul_of_one_le_right (by positivity) H₃))
  have ub : b+q*x 0 ≤ L := all.1
  linarith [mul_nonneg (show 0 ≤ q by omega) (hx 0).1]

end PolynomialProgressionHeight
