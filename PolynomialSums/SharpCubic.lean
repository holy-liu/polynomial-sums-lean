import PolynomialSums.Intervals

/-! Exact largest left endpoint for intervals of width 4m.
The two triples have disjoint supports. Entries within a triple may repeat. -/
namespace SharpCubic
open CubicProgressionHeight Finset

def Fits (H : ℤ) (x : Fin 3 → ℤ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ H

def Hit (b H : ℤ) : Prop :=
  ∃ x y : Fin 3 → ℤ, Fits H x ∧ Fits H y ∧ (∀ i j, x i ≠ y j) ∧
    (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3

private def cost (m z : ℤ) := z*(z-3*m)^2
private def bill (m : ℤ) (x : Fin 3 → ℤ) := ∑ i, cost m (x i)

/- Only three possible costs are below 6m-2. This property survives addition. -/
private def band (m q : ℤ) : Prop :=
  q = 0 ∨ q = 3*m-1 ∨ q = 3*m+1 ∨ 6*m-2 ≤ q

private theorem band_add (m u v : ℤ) (hm : 6 ≤ m) (hu : band m u) (hv : band m v) :
    band m (u+v) := by
  unfold band at *
  omega

private theorem cost_band (m z : ℤ) (hm : 6 ≤ m) (hz : 0 ≤ z) : band m (cost m z) := by
  unfold band cost
  by_cases h : z = 0
  · left; simp [h]
  by_cases mid : z = 3*m
  · left; simp [mid]
  by_cases lo : z = 3*m-1
  · right; left; rw [lo]; ring
  by_cases hi : z = 3*m+1
  · right; right; left; rw [hi]; ring
  right; right; right
  by_cases small : z ≤ 2*m
  · have sq : m^2 ≤ (z-3*m)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ 2*m-z by omega) (show 0 ≤ 4*m-z by omega)]
    have a := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) (sq_nonneg (z-3*m))
    nlinarith only [sq,a,hm]
  · have sq : 4 ≤ (z-3*m)^2 := by
      rcases le_or_gt z (3*m) with e|e
      · nlinarith only [show z-3*m ≤ -2 by omega, sq_nonneg (z-3*m+2)]
      · nlinarith only [show 2 ≤ z-3*m by omega, sq_nonneg (z-3*m-2)]
    nlinarith only [mul_le_mul_of_nonneg_left sq hz,small,hm]

private theorem bill_band (m : ℤ) (hm : 6 ≤ m) (x : Fin 3 → ℤ) (hx : Fits (4*m) x) :
    band m (bill m x) := by
  have h (i) := cost_band m (x i) hm (hx i).1
  simpa only [bill,Fin.sum_univ_three,add_assoc] using
    band_add m _ _ hm (h 0) (band_add m _ _ hm (h 1) (h 2))

private theorem bill_nonneg (m : ℤ) (x : Fin 3 → ℤ) (hx : Fits (4*m) x) :
    0 ≤ bill m x :=
  sum_nonneg fun i _ => mul_nonneg (hx i).1 (sq_nonneg _)

private theorem zero_dvd (m : ℤ) (x : Fin 3 → ℤ) (hx : Fits (4*m) x)
    (hz : bill m x = 0) : ∀ i, m ∣ x i := by
  intro i
  have z : cost m (x i) = 0 := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hx j).1 (sq_nonneg (x j-3*m)))).mp hz i (mem_univ _)
  simp only [cost,mul_eq_zero,sq_eq_zero_iff,sub_eq_zero] at z
  rcases z with h|h
  · rw [h]; exact dvd_zero _
  · rw [h]; exact dvd_mul_left _ _

private theorem parity (x : Fin 3 → ℤ) : 2 ∣ moment x 2 - moment x 1 := by
  unfold moment
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [pow_one]
  rcases Int.even_or_odd (x i) with ⟨a,ha⟩|⟨a,ha⟩
  · exact ⟨2*a^2-a,by rw [ha]; ring⟩
  · exact ⟨2*a^2+a,by rw [ha]; ring⟩

private theorem first_equal (b H : ℤ) (hH : 1 ≤ H) (hb : 4*H^2 < b)
    (x y : Fin 3 → ℤ) (hx : Fits H x) (hy : Fits H y)
    (e : 3*b^2*(moment x 1-moment y 1) + 3*b*(moment x 2-moment y 2) +
      (moment x 3-moment y 3) = 0) : moment x 1 = moment y 1 := by
  by_contra ne
  have pos : 0 < b := by nlinarith [sq_nonneg H]
  have large : H ≤ b := by nlinarith
  have hu : 1 ≤ |moment x 1-moment y 1| := by
    have h := abs_pos.mpr (sub_ne_zero.mpr ne)
    omega
  have l := mul_le_mul_of_nonneg_left hu (show 0 ≤ 3*b^2 by positivity)
  have r := mul_le_mul_of_nonneg_left (bounded_diff x y H 2 hx hy)
    (show 0 ≤ 3*b by positivity)
  have eq : 3*b^2*(moment x 1-moment y 1) =
      -(3*b*(moment x 2-moment y 2) + (moment x 3-moment y 3)) := by linarith only [e]
  have same : 3*b^2*|moment x 1-moment y 1| =
      |3*b*(moment x 2-moment y 2) + (moment x 3-moment y 3)| := by
    calc
      _ = |3*b^2*(moment x 1-moment y 1)| := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*b^2)]
      _ = _ := by rw [eq,abs_neg]
  have tri := abs_add_le (3*b*(moment x 2-moment y 2)) (moment x 3-moment y 3)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*b)] at tri
  linarith only [l,r,tri,same,bounded_diff x y H 3 hx hy,
    mul_le_mul_of_nonneg_right large (sq_nonneg H),mul_lt_mul_of_pos_left hb pos]

private theorem forbid (b m : ℤ) (hm : 33 ≤ m) (hb : 2*m^3-3*m < b)
    (x y : Fin 3 → ℤ) (hx : Fits (4*m) x) (hy : Fits (4*m) y)
    (linear : moment x 1 = moment y 1) (pos : moment y 2 < moment x 2)
    (e : 3*b*(moment x 2-moment y 2) + (moment x 3-moment y 3) = 0) : False := by
  let z := fun i => 4*m - y i
  have hz : Fits (4*m) z := by
    intro i
    have h := hy i
    dsimp [z]
    omega
  have id : bill m x + bill m z =
      12*m^3 - (3*b+6*m)*(moment x 2 - moment y 2) := by
    simp only [bill,cost,z,moment,Fin.sum_univ_three,pow_one] at linear e ⊢
    linear_combination e + 9*m^2*linear
  have dx := bill_nonneg m x hx
  have dz := bill_nonneg m z hz
  have parityV : 2 ∣ moment x 2 - moment y 2 := by
    have h := dvd_sub (parity x) (parity y)
    rwa [linear,sub_sub_sub_cancel_right] at h
  have exactV : moment x 2 - moment y 2 = 2 := by
    by_contra ne
    have v : 3 ≤ moment x 2 - moment y 2 := by omega
    have mag : 33*m ≤ m^3 := by
      nlinarith only [mul_nonneg (show 0 ≤ m^2-33 by nlinarith) (show 0 ≤ m by omega)]
    have a := mul_le_mul_of_nonneg_left v (show 0 ≤ 3*b+6*m by omega)
    linarith only [a,mag,hb,id,dx,dz,hm]
  rw [exactV] at id
  have rangeQ := band_add m _ _ (by omega)
    (bill_band m (by omega) x hx) (bill_band m (by omega) z hz)
  unfold band at rangeQ
  have zero : bill m x + bill m z = 0 := by omega
  have mx := zero_dvd m x hx (by omega)
  have mz := zero_dvd m z hz (by omega)
  have my (i) : m ∣ y i := by
    have h := dvd_sub (dvd_mul_left m 4) (mz i)
    simpa [z] using h
  have dv : m ∣ moment x 2 - moment y 2 :=
    dvd_sub (dvd_sum fun i _ => dvd_pow (mx i) (by decide : 2 ≠ 0))
      (dvd_sum fun i _ => dvd_pow (my i) (by decide : 2 ≠ 0))
  rw [exactV] at dv
  have := Int.le_of_dvd (by decide : (0:ℤ) < 2) dv
  omega

theorem upper (m b : ℤ) (hm : 33 ≤ m) (hit : Hit b (4*m)) : b ≤ 2*m^3-3*m := by
  by_contra! hb
  obtain ⟨x,y,hx,hy,dis,e⟩ := hit
  have big : 4*(4*m)^2 < b := by
    have pos : 0 < m := by omega
    have h := mul_nonneg (show 0 ≤ m-33 by omega) (sq_nonneg m)
    nlinarith [mul_le_mul_of_nonneg_right hm pos.le]
  have eqn : 3*b^2*(moment x 1-moment y 1) + 3*b*(moment x 2-moment y 2) +
      (moment x 3-moment y 3) = 0 := by
    simp only [moment,Fin.sum_univ_three,pow_one] at e ⊢
    linear_combination e
  have linear := first_equal b (4*m) (by omega) big x y hx hy eqn
  rw [linear,sub_self,mul_zero,zero_add] at eqn
  rcases lt_trichotomy (moment x 2) (moment y 2) with h|h|h
  · exact forbid b m hm hb y x hy hx linear.symm h (by linear_combination -eqn)
  · rw [h,sub_self,mul_zero,zero_add] at eqn
    obtain ⟨i,hi⟩ := common_of_equal x y linear h (sub_eq_zero.mp eqn)
    exact dis 0 i hi
  · exact forbid b m hm hb x y hx hy linear h eqn

theorem attain (m : ℤ) (hm : 2 ≤ m) : Hit (2*m^3-3*m) (4*m) := by
  refine ⟨![0,3*m-1,3*m+1],![m,m,4*m],?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  · intro i; fin_cases i <;> simp <;> omega
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
  · simp [Fin.sum_univ_three]; ring

theorem largest_start (m : ℤ) (hm : 33 ≤ m) :
    IsGreatest {b : ℤ | Hit b (4*m)} (2*m^3-3*m) :=
  ⟨attain m (by omega),fun b hit => upper m b hm hit⟩

/-- A second construction with six distinct entries and the same leading constant. -/
theorem six_distinct (r : ℤ) (hr : 2 ≤ r) :
    let m := r^2
    let b := 2*m^3 - 4*m^2 - m - 1
    let x : Fin 3 → ℤ := ![0,3*m,3*m+2]
    let y : Fin 3 → ℤ := ![(r-1)^2,(r+1)^2,4*m]
    Fits (4*m) x ∧ Fits (4*m) y ∧ Function.Injective x ∧ Function.Injective y ∧
      (∀ i j, x i ≠ y j) ∧ (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3 := by
  dsimp only
  have a : 0 < (r-1)^2 := by nlinarith
  have b : (r-1)^2 < (r+1)^2 := by nlinarith
  have c : (r+1)^2 < 3*r^2 := by nlinarith
  have d : 3*r^2+2 < 4*r^2 := by nlinarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  · intro i; fin_cases i <;> simp <;> omega
  · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
  · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
  · simp [Fin.sum_univ_three]; ring

end SharpCubic
