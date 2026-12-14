import PolynomialSums.Defect
import PolynomialSums.Span

/-! Stability for two triples with equal cubic sums but different ordinary sums. -/
namespace SharpCubic
open Finset

/-- Sum of the three squared differences within a triple. -/
def spread (x : Fin 3 → ℤ) : ℤ :=
  (x 0-x 1)^2+(x 1-x 2)^2+(x 2-x 0)^2

def edgeDist (H t : ℤ) : ℤ := min t (H-t)

def slack (b H : ℤ) : ℤ := 2*H^2-18*b-36

theorem spread_nonneg (x : Fin 3 → ℤ) : 0 ≤ spread x := by
  unfold spread
  positivity

private theorem interior_cost {H t : ℤ} (ht : 0 ≤ t ∧ t ≤ H) :
    H * edgeDist H t ≤ 2*t*(H-t) := by
  unfold edgeDist
  rcases le_total t (H-t) with l|l
  · rw [min_eq_left l]
    linarith only [mul_nonneg ht.1 (sub_nonneg.mpr l)]
  · rw [min_eq_right l]
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr l)]

private theorem spread_cap {H : ℤ} (hp : 0 < H) (y : Fin 3 → ℤ) (hy : Fits H y) :
    spread y + H*(∑ i, edgeDist H (y i)) ≤ 2*H^2 := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have prod := mul_nonneg (mul_nonneg h0.1 h1.1) h2.1
  have comp := mul_nonneg (mul_nonneg (sub_nonneg.mpr h0.2)
    (sub_nonneg.mpr h1.2)) (sub_nonneg.mpr h2.2)
  have v : spread y + 2*y 0*(H-y 0)+2*y 1*(H-y 1)+2*y 2*(H-y 2) ≤ 2*H^2 := by
    apply le_of_mul_le_mul_left _ hp
    unfold spread
    linarith only [prod,comp]
  rw [Fin.sum_univ_three]
  linarith only [v,interior_cost h0,interior_cost h1,interior_cost h2]

/-- This estimate also applies to other positive defects with 2*b*D ≥ H². -/
theorem spread_defect {b H D : ℤ} (hb : 0 < b) (hp : 0 < H) (wide : H^2 ≤ 2*b*D)
    (x y : Fin 3 → ℤ) (hx : Fits H x) (hy : Fits H y)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3)
    (d : (∑ i, x i) - (∑ i, y i) = D) :
    spread x + H*(∑ i, edgeDist H (y i)) + 3*b*D + D^2 ≤ 2*H^2 := by
  have cx : 0 ≤ ∑ i, (x i)^3 := sum_nonneg fun i _ => pow_nonneg (hx i).1 _
  have cy : (∑ i, (y i)^3) ≤ 2*b*D*(∑ i, y i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hz := hy i
    have h := (pow_le_pow_left₀ hz.1 hz.2 2).trans wide
    simpa only [pow_succ (y i) 2] using mul_le_mul_of_nonneg_right h hz.1
  have id : b*(spread x - spread y + 3*b*D + D^2) =
      (∑ i, (y i)^3) - 2*b*D*(∑ i, y i) - ∑ i, (x i)^3 := by
    rw [← d]
    simp only [spread,Fin.sum_univ_three] at e ⊢
    linear_combination e
  have main : spread x - spread y + 3*b*D + D^2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hb
    linarith only [id,cx,cy]
  linarith only [main,spread_cap hp y hy]

theorem stability {b H : ℤ} (hb : 0 < b) (hp : 0 < H) (band : H^2 ≤ 12*b)
    (x y : Fin 3 → ℤ) (hx : Fits H x) (hy : Fits H y)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3)
    (lt : (∑ i, y i) < ∑ i, x i) :
    (∑ i, x i) - (∑ i, y i) = 6 ∧
    spread x + H*(∑ i, edgeDist H (y i)) ≤ slack b H := by
  let D := (∑ i, x i) - ∑ i, y i
  have dv : 6 ∣ D := defect_dvd x y e
  have dp : 0 < D := sub_pos.mpr lt
  have six : D = 6 := by
    have bd := defect_bound hb.le x y hx hy e rfl dp
    by_contra hn
    have hd : 12 ≤ D := by omega
    linarith only [bd,band,hb,mul_le_mul_of_nonneg_right hd hb.le,
      mul_pos dp hp,sq_nonneg D]
  have w := spread_defect hb hp (by linarith only [band] : H^2 ≤ 2*b*6)
    x y hx hy e six
  exact ⟨six,by unfold slack; linarith only [w]⟩

private theorem extreme_gap {x y : Fin 3 → ℤ} {E : ℤ}
    (sx : spread x ≤ E) (sy : spread y ≤ E)
    (same : (∑ i, x i) = ∑ i, y i) : 9*(y 2-x 0)^2 ≤ 8*E := by
  simp only [Fin.sum_univ_three] at same
  let u := x 1+x 2-2*x 0
  let v := 2*y 2-y 0-y 1
  have a : u^2 ≤ 2*E := by
    unfold u
    unfold spread at sx
    linarith only [sx,sq_nonneg (x 1-x 2)]
  have c : v^2 ≤ 2*E := by
    unfold v
    unfold spread at sy
    linarith only [sy,sq_nonneg (y 0-y 1)]
  have eq : 3*(y 2-x 0) = u+v := by unfold u v; omega
  rw [show 9*(y 2-x 0)^2 = (3*(y 2-x 0))^2 by ring,eq]
  linarith only [a,c,sq_nonneg (u-v)]

private theorem min_le {b H E : ℤ} (hb : 0 < b) (small : E^3 < 1458*b^2)
    (x y : Fin 3 → ℤ) (hx : Fits H x) (_hy : Fits H y)
    (mx : Monotone x) (my : Monotone y) (sx : spread x ≤ E) (sy : spread y ≤ E)
    (same : (∑ i, x i) = ∑ i, y i)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3) : y 0 ≤ x 0 := by
  by_contra! lo
  obtain ⟨J,w⟩ := ordered_of_sum b H hb x y hx same mx my lo e
  have jp : 1 ≤ J := w.jpos
  have a := mul_le_mul_of_nonneg_left jp (show 0 ≤ 32*(b+x 0) by
    have := (hx 0).1
    positivity)
  have low : 32*b ≤ (y 2-x 0)^3 := by linarith only [a,w.height,(hx 0).1]
  have l := pow_le_pow_left₀ (by positivity : 0 ≤ 32*b) low 2
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 9*(y 2-x 0)^2)
    (extreme_gap sx sy same) 3
  linarith only [l,h,small]

/-- At fixed ordinary sum and cubic sum, a small spread forces uniqueness after sorting. -/
theorem sorted_unique {b H E : ℤ} (hb : 0 < b) (small : E^3 < 1458*b^2)
    (x y : Fin 3 → ℤ) (hx : Fits H x) (hy : Fits H y)
    (mx : Monotone x) (my : Monotone y) (sx : spread x ≤ E) (sy : spread y ≤ E)
    (same : (∑ i, x i) = ∑ i, y i)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3) : x = y := by
  have h0 := le_antisymm (min_le hb small y x hy hx my mx sy sx same.symm e.symm)
    (min_le hb small x y hx hy mx my sx sy same e)
  simp only [Fin.sum_univ_three] at same e
  rw [h0] at e same
  have h2 : y 2 = x 1+x 2-y 1 := by omega
  rw [h2] at e
  have prod : (3*(2*b+x 1+x 2))*((x 1-y 1)*(x 2-y 1)) = 0 := by
    linear_combination -e
  have pos : 0 < 3*(2*b+x 1+x 2) := by
    have := (hx 1).1
    have := (hx 2).1
    omega
  have a := mx (show (1 : Fin 3) ≤ 2 by decide)
  have c := my (show (1 : Fin 3) ≤ 2 by decide)
  have z := mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left pos.ne')
  funext i
  fin_cases i <;> simp <;> omega

end SharpCubic
