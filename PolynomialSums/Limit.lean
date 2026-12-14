import PolynomialSums.SecondOrder

/-! A uniform upper bound and a polynomial family within seven units of it
in the variable Z = 18*b - 2*H^2 + 7*H. -/
namespace SharpCubic
open Finset

private def third (x : Fin 3 → ℤ) : ℤ :=
  (2*x 0-x 1-x 2)*(2*x 1-x 0-x 2)*(2*x 2-x 0-x 1)

private theorem disc (x : Fin 3 → ℤ) : 2*(third x)^2 ≤ (spread x)^3 := by
  have e : (spread x)^3 - 2*(third x)^2 =
      54*((x 0-x 1)*(x 1-x 2)*(x 2-x 0))^2 := by
    unfold spread third
    ring
  rw [← sub_nonneg,e]
  positivity

private theorem exact_q {V W H b q : ℤ} (big : 256 ≤ H)
    (near : slack b H ≤ 7*H) (vn : 0 ≤ V) (vr : V ≤ 7*H) (dis : 2*W^2 ≤ V^3)
    (dq : q = V+6*H+7-slack b H)
    (eq : q*(18*b+8*H+3) = (2*H-39)*V+68*H-539-2*W) : q = 1 := by
  have hp : 0 < H := by omega
  have sq : 256*H ≤ H^2 := by linarith only [mul_le_mul_of_nonneg_right big hp.le]
  have bp : 0 < b := by unfold slack at near; linarith only [near,sq,big]
  have cap : (2*W)^2 ≤ (H*V)^2 := by
    have a := mul_le_mul_of_nonneg_right (show 2*V ≤ H^2 by omega) (sq_nonneg V)
    linarith only [a,dis]
  have lo : -(H*V) ≤ 2*W ∧ 2*W ≤ H*V := by
    have bound := (sq_le_sq.mp cap)
    rw [abs_of_nonneg (mul_nonneg hp.le vn)] at bound
    exact abs_le.mp bound
  have aux := mul_nonneg (show 0 ≤ H-39 by omega) vn
  have pos : 0 < q := by
    by_contra! hn
    have h := mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ 18*b+8*H+3 by omega)
    linarith only [h,eq,aux,lo.2,big]
  by_contra hn
  have h := mul_le_mul_of_nonneg_right (show 2 ≤ q by omega)
    (show 0 ≤ 18*b+5*H+42 by omega)
  have m := mul_le_mul_of_nonneg_right (show V ≤ H-7+q by omega)
    (show 0 ≤ 3*H-39 by omega)
  unfold slack at near
  linarith only [eq,lo.1,h,m,big,sq,near]

private theorem final_step {V W H k : ℤ} (big : 256 ≤ H) (nonneg : 0 ≤ k)
    (vn : 0 ≤ V) (dis : 2*W^2 ≤ V^3)
    (v : V = H-6-k) (w : W = (8-k)*H+19*k-136) :
    k-10 < 0 ∨ 2*(k-10)^2 < H := by
  have hp : 0 < H := by omega
  have top := dis.trans (pow_le_pow_left₀ vn (show V ≤ H by omega) 3)
  have sq : 256*H ≤ H^2 := by linarith only [mul_le_mul_of_nonneg_right big hp.le]
  have low : -(H^2) ≤ 20*W := by
    by_contra! bad
    have d := pow_le_pow_left₀ (sq_nonneg H) (show H^2 ≤ -(20*W) by omega) 2
    have m := mul_le_mul_of_nonneg_right sq (sq_nonneg H)
    linarith only [top,d,m,show 0 < H^3 by positivity]
  have bound : 10*k ≤ H := by
    by_contra! bad
    have h := mul_le_mul_of_nonneg_right bad.le (show 0 ≤ H-19 by omega)
    linarith only [w,h,low,big,sq]
  rcases lt_or_ge (k-10) 0 with neg|pos
  · exact Or.inl neg
  right
  have lt : (k-10)*H < -W := by linarith only [w,bound,big]
  have d := pow_lt_pow_left₀ lt (mul_nonneg pos hp.le) (by decide : 2 ≠ 0)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg H)
  linarith only [top,d]

theorem optimal_upper_sorted {b H : ℤ} (hb : 0 < b) (big : 256 ≤ H)
    (x y : Fin 3 → ℤ) (hx : Fits H x) (hy : Fits H y)
    (ord : y 0 < y 1 ∧ y 1 < y 2)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3)
    (lt : (∑ i, y i) < ∑ i, x i) :
    18*b-2*H^2+7*H+26 < 0 ∨ 2*(18*b-2*H^2+7*H+26)^2 < H := by
  by_cases near : slack b H ≤ 7*H
  · obtain ⟨a,c,f⟩ := forced_triple hb big near x y hx hy ord e lt
    have band : H^2 ≤ 12*b := by
      unfold slack at near
      linarith only [near,big,mul_le_mul_of_nonneg_right big (show 0 ≤ H by omega)]
    obtain ⟨d,bd⟩ := stability hb (by omega) band x y hx hy e lt
    have nn : 0 ≤ ∑ i, edgeDist H (y i) :=
      sum_nonneg fun i _ => le_min (hy i).1 (sub_nonneg.mpr (hy i).2)
    have vr : spread x ≤ 7*H := by
      linarith only [bd,near,mul_nonneg (show 0 ≤ H by omega) nn]
    have h : x 2 = H+7-x 0-x 1 := by simp only [Fin.sum_univ_three,a,c,f] at d; omega
    let q := spread x+6*H+7-slack b H
    have eq : q*(18*b+8*H+3) = (2*H-39)*spread x+68*H-539-2*third x := by
      simp only [q,third,spread,slack,Fin.sum_univ_three,a,c,f,h] at e ⊢
      linear_combination 18*e
    have j := exact_q big near (spread_nonneg x) vr (disc x) rfl eq
    let k := 18*b-2*H^2+7*H+36
    have nk : 0 ≤ k := by unfold k; unfold slack at near; omega
    have ve : spread x = H-6-k := by unfold q slack at j; unfold k; omega
    rw [show q = 1 from j,ve] at eq
    have we : third x = (8-k)*H+19*k-136 := by
      unfold k at eq ⊢
      linarith only [eq]
    have result := final_step big nk (spread_nonneg x) (disc x) ve we
    rw [show k-10 = 18*b-2*H^2+7*H+26 by unfold k; omega] at result
    exact result
  · left; unfold slack at near; omega

theorem optimal_upper {b H : ℤ} (hb : 0 < b) (big : 256 ≤ H) (hit : Unequal b H) :
    18*b-2*H^2+7*H+26 < 0 ∨ 2*(18*b-2*H^2+7*H+26)^2 < H := by
  obtain ⟨x,y,hx,hy,_,inj,_,e,d⟩ := hit
  let z := y ∘ Tuple.sort y
  have mi : Monotone z := Tuple.monotone_sort _
  have zi : Function.Injective z := inj.comp (Tuple.sort y).injective
  have inc : StrictMono z := mi.strictMono_of_injective zi
  have eq : (∑ i, (b+x i)^3) = ∑ i, (b+z i)^3 :=
    e.trans (Equiv.sum_comp (Tuple.sort y) (fun i => (b+y i)^3)).symm
  have sy : (∑ i, z i) = ∑ i, y i := Equiv.sum_comp (Tuple.sort y) y
  exact optimal_upper_sorted hb big x z hx (fun i => hy _)
    ⟨inc (by decide),inc (by decide)⟩ eq (by omega)

def limitWidth (n : ℤ) :=
  4572288*n^4+2612736*n^3+546750*n^2+49572*n+1660

def limitStart (n : ℤ) :=
  2322868617216*n^8+2654706991104*n^7+1314020703744*n^6+367815748608*n^5+
    63681850404*n^4+6985791216*n^3+474520035*n^2+18267306*n+305532

def leftOne (n : ℤ) :=
  1524096*n^4+870912*n^3+181242*n^2+16236*n+537

def leftTwo (n : ℤ) :=
  1524096*n^4+870912*n^3+182754*n^2+16647*n+562

def leftThree (n : ℤ) :=
  1524096*n^4+870912*n^3+182754*n^2+16689*n+568

theorem limit_excess (n : ℤ) :
    18*limitStart n-2*(limitWidth n)^2+7*limitWidth n = 1512*n^2+432*n-4 := by
  unfold limitStart limitWidth
  ring

private theorem cancel_cubes (b a c d H : ℤ)
    (h : 3*b^2*(a+c+d-1-H)+3*b*(a^2+c^2+d^2-1-H^2)+(a^3+c^3+d^3-1-H^3) = 0) :
    (b+a)^3+(b+c)^3+(b+d)^3 = b^3+(b+1)^3+(b+H)^3 := by
  linear_combination h

theorem limit_family (n : ℤ) (hn : 0 ≤ n) : Unequal (limitStart n) (limitWidth n) := by
  let a := leftOne n
  let c := leftTwo n
  let d := leftThree n
  let H := limitWidth n
  have lo : 1 < a := by
    unfold a leftOne
    linarith only [hn,sq_nonneg n,show 0 ≤ n^3 by positivity,show 0 ≤ n^4 by positivity]
  have ac : a < c := by
    unfold a c leftOne leftTwo
    linarith only [hn,sq_nonneg n]
  have cd : c < d := by
    unfold c d leftTwo leftThree
    linarith only [hn]
  have dh : d < H := by
    unfold d H leftThree limitWidth
    linarith only [hn,sq_nonneg n,show 0 ≤ n^3 by positivity,show 0 ≤ n^4 by positivity]
  change Unequal (limitStart n) H
  refine ⟨![a,c,d],![0,1,H],?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  · intro i; fin_cases i <;> simp <;> omega
  · intro i j e; fin_cases i <;> fin_cases j <;> simp at e ⊢ <;> omega
  · intro i j e; fin_cases i <;> fin_cases j <;> simp at e ⊢ <;> omega
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
  · simp [Fin.sum_univ_three]
    apply cancel_cubes
    unfold a c d H leftOne leftTwo leftThree limitStart limitWidth
    ring
  · simp [Fin.sum_univ_three]
    unfold a c d H leftOne leftTwo leftThree limitWidth
    ring

/-- For arbitrarily large H, Z exceeds sqrt(H/2)-33. -/
theorem optimal_lower (N : ℤ) :
    ∃ H b : ℤ, N ≤ H ∧ 256 ≤ H ∧ 0 < b ∧ Unequal b H ∧
      0 < 18*b-2*H^2+7*H+33 ∧ H < 2*(18*b-2*H^2+7*H+33)^2 := by
  let n := max N 0
  have hn : 0 ≤ n := le_max_right _ _
  have large : N ≤ n := le_max_left _ _
  have hl : n+256 ≤ limitWidth n := by
    unfold limitWidth
    linarith only [hn,sq_nonneg n,show 0 ≤ n^3 by positivity,show 0 ≤ n^4 by positivity]
  refine ⟨limitWidth n,limitStart n,by omega,by omega,?_,limit_family n hn,?_,?_⟩
  · unfold limitStart; positivity
  · rw [limit_excess]
    linarith only [hn,sq_nonneg n]
  · rw [limit_excess]
    unfold limitWidth
    linarith only [hn,sq_nonneg n]

end SharpCubic
