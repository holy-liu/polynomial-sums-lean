import PolynomialSums.SharpCubic

/-! Endpoint coordinates for equal sums of three cubes. -/
namespace SharpCubic
open CubicProgressionHeight Finset

/-- Offsets after putting the least entry on the left and sorting both triples. -/
structure Pattern (B h p q r t J : ℤ) : Prop where
  rpos : 0 < r
  rt : r ≤ t
  tp : t < p
  pq : p ≤ q
  qh : q < h
  sum : p+q = r+t+h
  squares : p^2+q^2-(r^2+t^2+h^2) = 2*J
  jpos : 0 < J
  cubes : B^3+(B+p)^3+(B+q)^3 = (B+r)^3+(B+t)^3+(B+h)^3

variable {B h p q r t J : ℤ}

theorem Pattern.hit (w : Pattern B h p q r t J) {H : ℤ} (hh : h ≤ H) : Hit B H := by
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := w
  refine ⟨![0,p,q],![r,t,h],?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  · intro i; fin_cases i <;> simp <;> omega
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
  · simpa [Fin.sum_univ_three] using he

/-- Factorization at any entry on the left. No order assumption is needed. -/
theorem anchor (b a p q r t c J : ℤ) (hs : a+p+q = r+t+c)
    (hv : a^2+p^2+q^2-(r^2+t^2+c^2) = 2*J)
    (he : (b+a)^3+(b+p)^3+(b+q)^3 = (b+r)^3+(b+t)^3+(b+c)^3) :
    (r-a)*(t-a)*(c-a) = (2*b+p+q)*J := by
  have eq : q = r+t+c-a-p := by omega
  rw [eq] at hv he ⊢
  have id : 6*((r-a)*(t-a)*(c-a)) = 6*((2*b+p+(r+t+c-a-p))*J) := by
    linear_combination -2*he + 3*(2*b+p+(r+t+c-a-p))*hv
  omega

theorem ordered_of_sum (b H : ℤ) (pos : 0 < b)
    (x y : Fin 3 → ℤ) (hx : Fits H x) (same : (∑ i, x i) = ∑ i, y i)
    (mx : Monotone x) (my : Monotone y) (lo : x 0 < y 0)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3) :
    ∃ J, Pattern (b+x 0) (y 2-x 0) (x 1-x 0) (x 2-x 0) (y 0-x 0) (y 1-x 0) J := by
  have hs : moment x 1 = moment y 1 := by simpa [moment] using same
  have dv := dvd_sub (parity x) (parity y)
  rw [hs, sub_sub_sub_cancel_right] at dv
  obtain ⟨J,hv⟩ := dv
  simp only [moment,Fin.sum_univ_three,pow_one] at hs hv e
  have a := (hx 0).1
  have c := mx (show (0 : Fin 3) ≤ 1 by decide)
  have d := mx (show (1 : Fin 3) ≤ 2 by decide)
  have f := my (show (0 : Fin 3) ≤ 1 by decide)
  have g := my (show (1 : Fin 3) ≤ 2 by decide)
  have jp : 0 < J := by
    have prod := anchor b (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) J hs hv e
    have hp : 0 < (y 0-x 0)*(y 1-x 0)*(y 2-x 0) :=
      mul_pos (mul_pos (by omega) (by omega)) (by omega)
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*b+x 1+x 2 by omega) hn
    omega
  have hi : x 2 < y 2 := by
    have prod := anchor b (x 2) (x 0) (x 1) (y 0) (y 1) (y 2) J
      (by omega) (by linarith only [hv]) (by linarith only [e])
    by_contra! hn
    have hp := mul_pos (show 0 < 2*b+x 0+x 1 by omega) jp
    have hn' : (y 0-x 2)*(y 1-x 2)*(y 2-x 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
        (by omega) (by omega)) (by omega)
    omega
  refine ⟨J, by omega, by omega, by omega, by omega, by omega, by omega, ?_, jp, ?_⟩
  · linear_combination hv - 2*x 0*hs
  · linear_combination e

theorem ordered (b H : ℤ) (hH : 1 ≤ H) (hb : 4*H^2 < b)
    (x y : Fin 3 → ℤ) (hx : Fits H x) (hy : Fits H y)
    (mx : Monotone x) (my : Monotone y) (lo : x 0 < y 0)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3) :
    ∃ J, Pattern (b+x 0) (y 2-x 0) (x 1-x 0) (x 2-x 0) (y 0-x 0) (y 1-x 0) J := by
  have eqn : 3*b^2*(moment x 1-moment y 1) + 3*b*(moment x 2-moment y 2) +
      (moment x 3-moment y 3) = 0 := by
    simp only [moment,Fin.sum_univ_three,pow_one] at e ⊢
    linear_combination e
  have hs := first_equal b H hH hb x y hx hy eqn
  exact ordered_of_sum b H (by nlinarith [sq_nonneg H]) x y hx
    (by simpa [moment] using hs) mx my lo e

/-- Every collision in a sufficiently far interval has endpoint coordinates. -/
theorem normalize (b H : ℤ) (hH : 1 ≤ H) (hb : 4*H^2 < b) (hit : Hit b H) :
    ∃ B h p q r t J, b ≤ B ∧ h ≤ H ∧ Pattern B h p q r t J := by
  obtain ⟨x,y,hx,hy,dis,e⟩ := hit
  let a := x ∘ Tuple.sort x
  let c := y ∘ Tuple.sort y
  have ha : Fits H a := fun i => hx _
  have hc : Fits H c := fun i => hy _
  have eqn : (∑ i, (b+a i)^3) = ∑ i, (b+c i)^3 :=
    (Equiv.sum_comp (Tuple.sort x) (fun i => (b+x i)^3)).trans
      (e.trans (Equiv.sum_comp (Tuple.sort y) (fun i => (b+y i)^3)).symm)
  have ne : a 0 ≠ c 0 := dis _ _
  rcases lt_or_gt_of_ne ne with hlt|hlt
  · obtain ⟨J,w⟩ := ordered b H hH hb a c ha hc (Tuple.monotone_sort x)
      (Tuple.monotone_sort y) hlt eqn
    have := (ha 0).1
    have := (hc 2).2
    exact ⟨_,_,_,_,_,_,J,by omega,by omega,w⟩
  · obtain ⟨J,w⟩ := ordered b H hH hb c a hc ha (Tuple.monotone_sort y)
      (Tuple.monotone_sort x) hlt eqn.symm
    have := (hc 0).1
    have := (ha 2).2
    exact ⟨_,_,_,_,_,_,J,by omega,by omega,w⟩

theorem Pattern.product (w : Pattern B h p q r t J) :
    (2*B+h+(r+t))*J = h*r*t := by
  have e := anchor B 0 p q r t h J (by simpa using w.sum)
    (by simpa using w.squares) (by simpa using w.cubes)
  linear_combination -e - J*w.sum

theorem Pattern.gaps (w : Pattern B h p q r t J) :
    (t-r)^2-(q-p)^2 = h*(2*(r+t)-h)-4*J := by
  have eq : q = r+t+h-p := by have := w.sum; omega
  have hv := w.squares
  rw [eq] at hv ⊢
  linear_combination -2*hv

/-- Exact loss from the leading cubic term in terms of two internal gaps. -/
theorem Pattern.balance (w : Pattern B h p q r t J) (k : ℤ) (hk : k = 2*(r+t)-h) :
    32*B*J = h^3+h*k^2-2*h*((q-p)^2+(t-r)^2)-(16*h+8*k)*J := by
  subst k
  linear_combination 16*w.product - 2*h*w.gaps

theorem Pattern.range (w : Pattern B h p q r t J) : 0 < r+t ∧ r+t < h := by
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := w
  omega

theorem Pattern.loss (w : Pattern B h p q r t J) (k : ℤ) (hk : k = 2*(r+t)-h) :
    32*B*J ≤ h^3-h*(2*h-|k|)*|k| := by
  obtain ⟨a,c⟩ := w.range
  have pos : 0 < h := by omega
  have e := w.balance k hk
  have g := w.gaps
  rw [← hk] at g
  rcases le_total 0 k with l|l
  · rw [abs_of_nonneg l]
    have d : h^3-h*(2*h-k)*k - 32*B*J = 4*h*(q-p)^2+8*(h+k)*J := by
      linear_combination -e + 2*h*g
    have := w.jpos
    exact sub_nonneg.mp (d.symm ▸ (by positivity : 0 ≤ 4*h*(q-p)^2+8*(h+k)*J))
  · rw [abs_of_nonpos l]
    have d : h^3-h*(2*h- -k)* -k - 32*B*J = 4*h*(t-r)^2+8*(3*h+k)*J := by
      linear_combination -e - 2*h*g
    have := w.jpos
    have cpos : 0 < 3*h+k := by omega
    exact sub_nonneg.mp (d.symm ▸ (by positivity : 0 ≤ 4*h*(t-r)^2+8*(3*h+k)*J))

theorem Pattern.height (w : Pattern B h p q r t J) : 32*B*J ≤ h^3 := by
  obtain ⟨a,c⟩ := w.range
  have hk : |2*(r+t)-h| < h := abs_lt.mpr ⟨by omega, by omega⟩
  have pos : 0 < h := by omega
  exact (w.loss _ rfl).trans (sub_le_self _ (mul_nonneg
    (mul_nonneg pos.le (by omega)) (abs_nonneg _)))

end SharpCubic
