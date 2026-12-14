import PolynomialSums.Stability

/-! The linear correction to the quadratic boundary for distinct entries. -/
namespace SharpCubic
open Finset

private def mass (x : Fin 3 → ℤ) := ∑ i, x i
private def cub (x : Fin 3 → ℤ) := ∑ i, (x i)^3

private theorem cub_lower (x : Fin 3 → ℤ) {H : ℤ} (hx : Fits H x) :
    (mass x)^3 ≤ 9*cub x := by
  have h (i j k : Fin 3) : 0 ≤ (x i-x j)^2*(4*(x i+x j)+x k) :=
    mul_nonneg (sq_nonneg _) (add_nonneg
      (mul_nonneg (by decide) (add_nonneg (hx i).1 (hx j).1)) (hx k).1)
  simp only [mass,cub,Fin.sum_univ_three]
  linarith only [h 0 1 2,h 1 2 0,h 2 0 1]

private theorem cub_upper (y : Fin 3 → ℤ) {H : ℤ} (hy : Fits H y) :
    cub y ≤ H^2*mass y := by
  unfold cub mass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hy i).1 (hy i).2 2) (hy i).1

private theorem defect_six_id {b : ℤ} {x y : Fin 3 → ℤ}
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3) (d : mass x - mass y = 6) :
    cub y - cub x = b*(spread x - spread y + 18*b + 12*mass y + 36) := by
  have h : x 2 = y 0+y 1+y 2+6-x 0-x 1 := by
    simp only [mass,Fin.sum_univ_three] at d
    omega
  simp only [cub,mass,spread,Fin.sum_univ_three,h] at e ⊢
  linear_combination -e

/-- Among the highly unbalanced triples only (0,1,H) can approach the upper boundary. -/
theorem forced_triple {b H : ℤ} (hb : 0 < b) (big : 256 ≤ H)
    (near : slack b H ≤ 7*H)
    (x y : Fin 3 → ℤ) (hx : Fits H x) (hy : Fits H y)
    (ord : y 0 < y 1 ∧ y 1 < y 2)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3)
    (lt : (∑ i, y i) < ∑ i, x i) :
    y 0 = 0 ∧ y 1 = 1 ∧ y 2 = H := by
  have hp : 0 < H := by omega
  have sq : 256*H ≤ H^2 := by linarith only [mul_le_mul_of_nonneg_right big hp.le]
  have near' : 2*H^2-18*b-36 ≤ 7*H := near
  have band : H^2 ≤ 12*b := by linarith only [near',sq,big]
  have close : 4*H^2 ≤ 37*b := by linarith only [near',sq,big]
  have d : mass x - mass y = 6 := (stability hb hp band x y hx hy e lt).1
  have eq := defect_six_id e d
  have sy : 0 ≤ mass y := sum_nonneg fun i _ => (hy i).1
  have sy3 := cub_upper y hy
  have sx3 : 0 ≤ cub x := sum_nonneg fun i _ => pow_nonneg (hx i).1 _
  have vx := spread_nonneg x
  have left : 18*b+36 ≤ spread y := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [eq,sx3,sy3,mul_le_mul_of_nonneg_right band sy,mul_nonneg hb.le vx]
  obtain ⟨a,c⟩ := ord
  have y0 := hy 0
  have y1 := hy 1
  have y2 := hy 2
  have span : spread y ≤ 2*(y 2-y 0)^2 := by
    unfold spread
    linarith only [mul_nonneg (sub_nonneg.mpr a.le) (sub_nonneg.mpr c.le)]
  have cap : spread y ≤ 2*H^2 :=
    span.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by omega) (by omega) 2) (by decide))
  have low : H-4 ≤ y 2-y 0 := by
    by_contra! f
    have v := pow_le_pow_left₀ (show 0 ≤ y 2-y 0 by omega) (show y 2-y 0 ≤ H-4 by omega) 2
    linarith only [left,near',span,v,big]
  have floorY : H-4 ≤ mass y := by simp only [mass,Fin.sum_univ_three]; omega
  have floorX : H ≤ mass x := by omega
  have floorCube : b*H ≤ cub x := by
    have h := pow_le_pow_left₀ hp.le floorX 3
    have p := mul_le_mul_of_nonneg_right (show 9*b ≤ H^2 by linarith only [cap,left]) hp.le
    linarith only [cub_lower x hx,h,p]
  have key : 4*(2*H^2-spread y)+11*mass y ≤ 24*H := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [eq,mul_nonneg hb.le vx,mul_le_mul_of_nonneg_right near' hb.le,
      floorCube,sy3,mul_le_mul_of_nonneg_right close sy]
  have full : y 2-y 0 = H := by
    by_contra hn
    have v := pow_le_pow_left₀ (show 0 ≤ y 2-y 0 by omega) (show y 2-y 0 ≤ H-1 by omega) 2
    linarith only [v,span,floorY,key,big]
  have h0 : y 0 = 0 := by omega
  have h2 : y 2 = H := by omega
  refine ⟨h0,?_,h2⟩
  by_contra hn
  simp only [mass,Fin.sum_univ_three,spread,h0,h2] at key
  by_cases hi : y 1 = H-1
  · rw [hi] at key
    linarith only [big,key]
  · have v := mul_nonneg (show 0 ≤ y 1-2 by omega) (show 0 ≤ H-2-y 1 by omega)
    linarith only [v,key,big,y1.1]

private def skew (x : Fin 3 → ℤ) :=
  (3*x 0-mass x)*(3*x 1-mass x)*(3*x 2-mass x)

private theorem skew_bound (x : Fin 3 → ℤ) :
    ∃ R : ℤ, 0 ≤ R ∧ R^2 ≤ 2*spread x ∧
      -(2*spread x*R) ≤ skew x ∧ skew x ≤ 2*spread x*R := by
  let u := 3*x 0-mass x
  let v := 3*x 1-mass x
  let w := 3*x 2-mass x
  let R := |w|
  have a : u^2 ≤ 2*spread x := by
    simp only [u,mass,Fin.sum_univ_three,spread]
    linarith only [sq_nonneg (x 1-x 2)]
  have c : v^2 ≤ 2*spread x := by
    simp only [v,mass,Fin.sum_univ_three,spread]
    linarith only [sq_nonneg (x 0-x 2)]
  have f : R^2 ≤ 2*spread x := by
    simp only [R,sq_abs,w,mass,Fin.sum_univ_three,spread]
    linarith only [sq_nonneg (x 0-x 1)]
  have p : |u*v| ≤ 2*spread x := by
    rw [abs_le]
    constructor
    · linarith only [a,c,sq_nonneg (u+v)]
    · linarith only [a,c,sq_nonneg (u-v)]
  have k : |u*v*w| ≤ 2*spread x*R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right p (abs_nonneg _)
  exact ⟨R,abs_nonneg _,f,abs_le.mp k⟩

/-- The integer q enforces the next order of the endpoint loss. -/
private theorem discrete_loss {b H V W R q : ℤ} (big : 256 ≤ H) (near : slack b H ≤ 7*H)
    (vn : 0 ≤ V) (vr : V ≤ 7*H) (rn : 0 ≤ R) (rs : R^2 ≤ 2*V)
    (wl : -(2*V*R) ≤ W) (wh : W ≤ 2*V*R)
    (defq : q = V+6*H+7-slack b H)
    (eq : q*(18*b+8*H+3) = (2*H-39)*V+68*H-539-2*W) :
    7*H-2*R-10 < slack b H := by
  have sq : 256*H ≤ H^2 := by linarith only [mul_le_mul_of_nonneg_right big (by omega : 0 ≤ H)]
  have limit : 4*R ≤ H := by
    by_contra! high
    have v := pow_le_pow_left₀ (show 0 ≤ H by omega) high.le 2
    linarith only [v,rs,vr,sq,big]
  have bp : 0 < b := by unfold slack at near; linarith only [near,sq,big]
  have pos : 0 < q := by
    by_contra! hn
    have a := mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ 18*b+8*H+3 by omega)
    have c := mul_nonneg (show 0 ≤ 2*H-39-4*R by omega) vn
    linarith only [a,c,wh,eq,big]
  have a := mul_le_mul_of_nonneg_right (show 1 ≤ q by omega)
    (show 0 ≤ 18*b+6*H+42-4*R by omega)
  have c := congrArg (fun z : ℤ => z*(2*H-39+4*R)) defq
  by_contra! hn
  have d := mul_le_mul_of_nonneg_right hn (show 0 ≤ 2*H-38+4*R by omega)
  change q*(2*H-39+4*R) = (V+6*H+7-slack b H)*(2*H-39+4*R) at c
  unfold slack at c d
  linarith only [eq,a,wl,c,d,big,limit,sq_nonneg R]

private theorem skew_identity {b H : ℤ} (x y : Fin 3 → ℤ)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3)
    (d : mass x - mass y = 6) (f : y 0 = 0 ∧ y 1 = 1 ∧ y 2 = H) :
    (spread x+6*H+7-slack b H)*(18*b+8*H+3) =
      (2*H-39)*spread x+68*H-539-2*skew x := by
  obtain ⟨a,c,g⟩ := f
  have h : x 2 = H+7-x 0-x 1 := by
    simp only [mass,Fin.sum_univ_three,a,c,g] at d
    omega
  simp only [skew,spread,mass,slack,Fin.sum_univ_three,a,c,g,h] at e ⊢
  linear_combination 18*e

/-- An integer formulation of 18b < 2H² - 7H - 26 + sqrt(56H).
Only the triple with smaller ordinary sum needs to have distinct entries. -/
theorem second_order_sorted {b H : ℤ} (hb : 0 < b) (big : 256 ≤ H)
    (x y : Fin 3 → ℤ) (hx : Fits H x) (hy : Fits H y)
    (ord : y 0 < y 1 ∧ y 1 < y 2)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3)
    (lt : (∑ i, y i) < ∑ i, x i) :
    18*b-2*H^2+7*H+26 < 0 ∨ (18*b-2*H^2+7*H+26)^2 < 56*H := by
  by_cases near : slack b H ≤ 7*H
  · have f := forced_triple hb big near x y hx hy ord e lt
    have band : H^2 ≤ 12*b := by
      unfold slack at near
      linarith only [near,big,mul_le_mul_of_nonneg_right big (show 0 ≤ H by omega)]
    obtain ⟨d,bd⟩ := stability hb (by omega) band x y hx hy e lt
    have nn : 0 ≤ ∑ i, edgeDist H (y i) :=
      sum_nonneg fun i _ => le_min (hy i).1 (sub_nonneg.mpr (hy i).2)
    have vr : spread x ≤ 7*H := by
      linarith only [bd,near,mul_nonneg (show 0 ≤ H by omega) nn]
    obtain ⟨R,rn,rs,wl,wh⟩ := skew_bound x
    have m := discrete_loss big near (spread_nonneg x) vr rn rs wl wh rfl
      (skew_identity x y e d f)
    unfold slack at m
    rcases lt_or_ge (18*b-2*H^2+7*H+26) 0 with neg|pos
    · exact Or.inl neg
    · right
      have p := pow_le_pow_left₀ pos (show 18*b-2*H^2+7*H+26 ≤ 2*R-1 by omega) 2
      have rp : 1 ≤ R := by omega
      linarith only [p,rs,vr,rp]
  · left; unfold slack at near; omega

theorem second_order {b H : ℤ} (hb : 0 < b) (big : 256 ≤ H) (hit : Unequal b H) :
    18*b-2*H^2+7*H+26 < 0 ∨ (18*b-2*H^2+7*H+26)^2 < 56*H := by
  obtain ⟨x,y,hx,hy,_,inj,_,e,d⟩ := hit
  let z := y ∘ Tuple.sort y
  have mi : Monotone z := Tuple.monotone_sort _
  have zi : Function.Injective z := inj.comp (Tuple.sort y).injective
  have inc : StrictMono z := mi.strictMono_of_injective zi
  have eq : (∑ i, (b+x i)^3) = ∑ i, (b+z i)^3 :=
    e.trans (Equiv.sum_comp (Tuple.sort y) (fun i => (b+y i)^3)).symm
  have sy : (∑ i, z i) = ∑ i, y i := Equiv.sum_comp (Tuple.sort y) y
  exact second_order_sorted hb big x z hx (fun i => hy _)
    ⟨inc (by decide),inc (by decide)⟩ eq (by omega)

/-- For fixed b and H at the upper edge, the ordered-by-size completion is unique. -/
theorem last_unique {b H : ℤ} (hb : 0 < b) (big : 256 ≤ H)
    (near : slack b H ≤ 7*H)
    (x y u v : Fin 3 → ℤ) (hx : Fits H x) (hy : Fits H y) (hu : Fits H u) (hv : Fits H v)
    (mx : Monotone x) (mu : Monotone u)
    (oy : y 0 < y 1 ∧ y 1 < y 2) (ov : v 0 < v 1 ∧ v 1 < v 2)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3)
    (f : (∑ i, (b+u i)^3) = ∑ i, (b+v i)^3)
    (lt : (∑ i, y i) < ∑ i, x i) (gt : (∑ i, v i) < ∑ i, u i) :
    x = u ∧ y = v := by
  have hp : 0 < H := by omega
  have same : y = v := by
    obtain ⟨a,c,d⟩ := forced_triple hb big near x y hx hy oy e lt
    obtain ⟨g,h,j⟩ := forced_triple hb big near u v hu hv ov f gt
    funext i
    fin_cases i <;> simp [a,c,d,g,h,j]
  subst v
  have hh : 256*H ≤ H^2 := by linarith only [mul_le_mul_of_nonneg_right big hp.le]
  have band : H^2 ≤ 12*b := by unfold slack at near; linarith only [near,hh,big]
  have small : (slack b H)^3 < 1458*b^2 := by
    by_cases nn : 0 ≤ slack b H
    · have p := pow_le_pow_left₀ nn near 3
      have q := pow_le_pow_left₀ (sq_nonneg H) band 2
      have r := mul_le_mul_of_nonneg_right hh (sq_nonneg H)
      linarith only [p,q,r,show 0 < H^3 by positivity]
    · have z : (slack b H)^3 ≤ 0 := by
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by omega)
      exact lt_of_le_of_lt z (by positivity)
  obtain ⟨d,a⟩ := stability hb hp band x y hx hy e lt
  obtain ⟨d',c⟩ := stability hb hp band u y hu hv f gt
  have n : 0 ≤ H*(∑ i, edgeDist H (y i)) :=
    mul_nonneg hp.le (sum_nonneg fun i _ => le_min (hy i).1 (sub_nonneg.mpr (hy i).2))
  exact ⟨sorted_unique hb small x u hx hu mx mu (by omega) (by omega)
    (by omega) (e.trans f.symm),rfl⟩

end SharpCubic
