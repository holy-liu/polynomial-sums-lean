import PolynomialSums.SharpCubic

/-! Quantitative control of the ordinary sum difference in a cubic collision. -/
namespace SharpCubic
open Finset

private def score (b D x y z : ℤ) : ℤ :=
  9*((b+x)^3+(b+y)^3+(b+z)^3)-(3*b+x+y+z+D)^3

private theorem convex_three (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x+y+z)^3 ≤ 9*(x^3+y^3+z^3) := by
  have id : 9*(x^3+y^3+z^3)-(x+y+z)^3 =
      (x-y)^2*(4*(x+y)+z)+(y-z)^2*(4*(y+z)+x)+(z-x)^2*(4*(z+x)+y) := by ring
  rw [← sub_nonneg,id]
  positivity

/-- Keeping the other two coordinates fixed, one endpoint scores at least as high. -/
private theorem move_one {b H D x y z : ℤ} (hb : 0 ≤ b) (hd : 0 ≤ D)
    (hx : 0 ≤ x ∧ x ≤ H) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∃ a, (a = 0 ∨ a = H) ∧ score b D x y z ≤ score b D a y z := by
  obtain ⟨x0,xh⟩ := hx
  rcases le_total (2*x) (y+z+D) with hl|hr
  · refine ⟨0,Or.inl rfl,?_⟩
    let w := y+z+D-2*x
    have hw : 0 ≤ w := by unfold w; omega
    have e : score b D 0 y z - score b D x y z =
        x*(18*b*x+18*b*w+10*x^2+15*x*w+3*w^2) := by
      unfold score w
      ring
    rw [← sub_nonneg,e]
    positivity
  · refine ⟨H,Or.inr rfl,?_⟩
    let L := 3*b+x+y+z+D
    let a := 3*(b+x)
    have hl : 0 ≤ L := by unfold L; omega
    have ha : L ≤ a := by unfold L a; omega
    have h1 : 0 ≤ a-L := by omega
    have h2 : 0 ≤ a+L := by omega
    have h3 : 0 ≤ 3*a-L := by omega
    have h4 : 0 ≤ H-x := by omega
    have e : score b D H y z - score b D x y z =
        (H-x)*(3*(a-L)*(a+L)+3*(H-x)*(3*a-L)+8*(H-x)^2) := by
      unfold score L a
      ring
    rw [← sub_nonneg,e]
    positivity

private theorem corner {b H D x y z : ℤ} (hb : 0 ≤ b) (hd : 0 ≤ D)
    (hx : 0 ≤ x ∧ x ≤ H) (hy : 0 ≤ y ∧ y ≤ H) (hz : 0 ≤ z ∧ z ≤ H)
    (pos : 0 ≤ score b D x y z) :
    ∃ a c f, (a = 0 ∨ a = H) ∧ (c = 0 ∨ c = H) ∧ (f = 0 ∨ f = H) ∧
      0 ≤ score b D a c f := by
  obtain ⟨a,ha,h1⟩ := move_one hb hd hx hy.1 hz.1
  have a0 : 0 ≤ a := by omega
  obtain ⟨c,hc,h2⟩ := move_one hb hd hy a0 hz.1
  have c0 : 0 ≤ c := by omega
  obtain ⟨f,hf,h3⟩ := move_one hb hd hz a0 c0
  refine ⟨a,c,f,ha,hc,hf,?_⟩
  unfold score at *
  linarith only [pos,h1,h2,h3]

private theorem corner_limit {b H D a c f : ℤ} (hb : 0 ≤ b) (hh : 0 ≤ H) (hd : 0 < D)
    (ha : a = 0 ∨ a = H) (hc : c = 0 ∨ c = H) (hf : f = 0 ∨ f = H)
    (pos : 0 ≤ score b D a c f) : 9*D*b+2*D*H+3*D^2 < 6*H^2 := by
  by_contra! hn
  let Q := 9*D*b+2*D*H+3*D^2-6*H^2
  have hq : 0 ≤ Q := by unfold Q; omega
  have one : score b D H 0 0 < 0 := by
    have id : -(12*score b D H 0 0) =
        (36*b+16*H)*Q + D*((2*H-3*D)^2+3*D^2) := by unfold score Q; ring
    have h : 0 < (36*b+16*H)*Q + D*((2*H-3*D)^2+3*D^2) := by positivity
    omega
  have two : score b D H H 0 < 0 := by
    have id : -(12*score b D H H 0) =
        (36*b+40*H)*Q + D*((8*H-3*D)^2+3*D^2)+120*H^3 := by unfold score Q; ring
    have h : 0 < (36*b+40*H)*Q + D*((8*H-3*D)^2+3*D^2)+120*H^3 := by positivity
    omega
  have diag (u : ℤ) (hu : 0 ≤ u) : score b D u u u < 0 := by
    have h : 0 < D*(27*(b+u)^2+9*(b+u)*D+D^2) := by positivity
    unfold score
    linarith only [h]
  have zero := diag 0 le_rfl
  have three := diag H hh
  unfold score at pos one two zero three
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hf with rfl|rfl <;>
    linarith only [pos,one,two,zero,three]

/-- A positive ordinary sum difference D forces a strict quadratic restriction. -/
theorem defect_bound {b H D : ℤ} (hb : 0 ≤ b) (x y : Fin 3 → ℤ)
    (hx : Fits H x) (hy : Fits H y)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3)
    (d : (∑ i, x i) - (∑ i, y i) = D) (hd : 0 < D) :
    9*D*b+2*D*H+3*D^2 < 6*H^2 := by
  have cv := convex_three (b+x 0) (b+x 1) (b+x 2)
    (add_nonneg hb (hx 0).1) (add_nonneg hb (hx 1).1) (add_nonneg hb (hx 2).1)
  simp only [Fin.sum_univ_three] at e d
  have pos : 0 ≤ score b D (y 0) (y 1) (y 2) := by
    unfold score
    rw [← e,show 3*b+y 0+y 1+y 2+D = b+x 0+(b+x 1)+(b+x 2) by omega]
    exact sub_nonneg.mpr cv
  obtain ⟨a,c,f,ha,hc,hf,v⟩ := corner hb hd.le (hy 0) (hy 1) (hy 2) pos
  exact corner_limit hb ((hy 0).1.trans (hy 0).2) hd ha hc hf v

private theorem six (a : ℤ) : 6 ∣ a^3-a := by
  have r : a%6 = 0 ∨ a%6 = 1 ∨ a%6 = 2 ∨ a%6 = 3 ∨ a%6 = 4 ∨ a%6 = 5 := by omega
  rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,pow_succ,sq,Int.mul_emod (a*a) a 6,
    Int.mul_emod a a 6]
  rcases r with h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem defect_dvd {b : ℤ} (x y : Fin 3 → ℤ)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3) :
    6 ∣ (∑ i, x i) - (∑ i, y i) := by
  have h (z : Fin 3 → ℤ) : 6 ∣ (∑ i, (b+z i)^3) - ∑ i, (b+z i) := by
    rw [← sum_sub_distrib]
    exact dvd_sum fun i _ => six _
  have a := dvd_sub (h y) (h x)
  rw [e,sub_sub_sub_cancel_left] at a
  simpa only [sum_add_distrib,add_sub_add_left_eq_sub] using a

theorem sum_rigid {b H : ℤ} (hb : 0 ≤ b) (width : H^2 ≤ 9*b+2*H+18)
    (x y : Fin 3 → ℤ) (hx : Fits H x) (hy : Fits H y)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3) : (∑ i, x i) = ∑ i, y i := by
  have no (u v : Fin 3 → ℤ) (hu : Fits H u) (hv : Fits H v)
      (w : (∑ i, (b+u i)^3) = ∑ i, (b+v i)^3) : (∑ i, u i) ≤ ∑ i, v i := by
    by_contra! h
    let D := (∑ i, u i) - ∑ i, v i
    have hD : 0 < D := sub_pos.mpr h
    have dv : 6 ∣ D := defect_dvd u v w
    have lo : 6 ≤ D := Int.le_of_dvd hD dv
    have bd := defect_bound hb u v hu hv w rfl hD
    have hh := (hu 0).1.trans (hu 0).2
    linarith only [bd,width,mul_le_mul_of_nonneg_right lo hb,
      mul_le_mul_of_nonneg_right lo hh,pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 6) lo 2]
  exact le_antisymm (no x y hx hy e) (no y x hy hx e.symm)

/-- A collision of ordinary sum difference six using six distinct integers. -/
def Unequal (b H : ℤ) : Prop :=
  ∃ x y : Fin 3 → ℤ, Fits H x ∧ Fits H y ∧ Function.Injective x ∧ Function.Injective y ∧
    (∀ i j, x i ≠ y j) ∧ (∑ i, (b+x i)^3) = (∑ i, (b+y i)^3) ∧
    (∑ i, x i) - (∑ i, y i) = 6

theorem quadratic_family (n : ℤ) (hn : 2 ≤ n) :
    let b := 4*n^4+15*n^2+12
    let H := 6*n^2+13
    Unequal b H ∧ 2*H^2-18*b = 7*H+31 := by
  dsimp only
  refine ⟨?_,by ring⟩
  have h : n ≤ n^2 := by nlinarith
  refine ⟨![2*n^2+6,2*n^2+7-n,2*n^2+7+n],![0,1,6*n^2+13],?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  · intro i; fin_cases i <;> simp <;> omega
  · intro i j e; fin_cases i <;> fin_cases j <;> simp at e ⊢ <;> omega
  · intro i j e; fin_cases i <;> fin_cases j <;> simp at e ⊢ <;> omega
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
  · simp [Fin.sum_univ_three]; ring
  · simp [Fin.sum_univ_three]; ring

/-- No rational coefficient below 1/9 suffices, even above an arbitrary width. -/
theorem quadratic_sharp (c d N : ℤ) (hd : 0 < d) (hc : 9*c < d) :
    ∃ H b : ℤ, N ≤ H ∧ 0 < b ∧ c*H^2 < d*b ∧ Unequal b H := by
  let n := max N (4*d)
  let H := 6*n^2+13
  let b := 4*n^4+15*n^2+12
  have hn : 2 ≤ n := by unfold n; omega
  have nd : 4*d ≤ n := le_max_right _ _
  have nN : N ≤ n := le_max_left _ _
  have h : n ≤ n^2 := by nlinarith
  have large : 20*d ≤ H := by unfold H; omega
  have hh : N ≤ H := by unfold H; omega
  have pos : 0 < H := by omega
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨w,e⟩ := quadratic_family n hn
  change 2*H^2-18*b = 7*H+31 at e
  refine ⟨H,b,hh,bp,?_,w⟩
  have a := mul_le_mul_of_nonneg_right (show 9*c+1 ≤ d by omega) (sq_nonneg H)
  have f := mul_le_mul_of_nonneg_right large pos.le
  have g := mul_le_mul_of_nonneg_right (show 2 ≤ H by omega) hd.le
  linarith only [a,f,g,congrArg (fun u : ℤ => d*u) e,hd]

end SharpCubic
