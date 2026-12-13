import PolynomialSums.Span

/-! A bound for collisions using two prescribed endpoints. -/
namespace SharpCubic
open Finset

variable {B h J p q r t p' q' r' t' : ℤ}

private theorem pair_unique (a b c d : ℤ) (ab : a ≤ b) (cd : c ≤ d)
    (hs : a+b = c+d) (hp : a*b = c*d) : a = c ∧ b = d := by
  have eq : (a-c)*(a-d) = 0 := by linear_combination a*hs - hp
  rcases mul_eq_zero.mp eq with e|e <;> omega

/-- Fixing the span, the start, J, and the inner sum leaves no choice. -/
theorem Pattern.unique (w : Pattern B h p q r t J) (v : Pattern B h p' q' r' t' J)
    (same : r+t = r'+t') : p = p' ∧ q = q' ∧ r = r' ∧ t = t' := by
  obtain ⟨a,c⟩ := w.range
  have hp : h ≠ 0 := by omega
  have prod : r*t = r'*t' := by
    apply mul_left_cancel₀ hp
    rw [← mul_assoc,← mul_assoc,← w.product,← v.product,same]
  obtain ⟨er,et⟩ := pair_unique _ _ _ _ w.rt v.rt same prod
  subst r'
  subst t'
  have sum : p+q = p'+q' := w.sum.trans v.sum.symm
  have mul : p*q = p'*q' := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination (p+q+p'+q')*sum - w.squares + v.squares
  obtain ⟨ep,eq⟩ := pair_unique _ _ _ _ w.pq v.pq sum mul
  exact ⟨ep,eq,rfl,rfl⟩

/-- The five entries are J,p,q,r,t in that order. -/
abbrev Row := ℤ × ℤ × ℤ × ℤ × ℤ

def Valid (B h : ℤ) (x : Row) : Prop :=
  Pattern B h x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 x.1

private def code (B h J : ℤ) (x : Row) : ℤ :=
  (2*B+h+(x.2.2.2.1+x.2.2.2.2))*Int.gcdA h J +
    (x.2.2.2.1*x.2.2.2.2)*Int.gcdB h J

private theorem scale (w : Pattern B h p q r t J) :
    h * code B h J (J,p,q,r,t) = (2*B+h+(r+t))*(Int.gcd h J : ℤ) := by
  simp only [code, Int.gcd_eq_gcd_ab]
  linear_combination -Int.gcdB h J * w.product

private theorem window {s g y x : ℤ} (hpos : 0 < h) (gpos : 0 < g)
    (a : 0 < s) (c : s < h) (e : h*y = x+s*g) :
    y ∈ Ioc (x/h) (x/h+g) := by
  have m := Int.emod_add_mul_ediv x h
  have n := Int.emod_nonneg x hpos.ne'
  have u := Int.emod_lt_of_pos x hpos
  rw [mem_Ioc]
  constructor
  · apply lt_of_mul_lt_mul_left _ hpos.le
    linarith only [m,n,e,mul_pos a gpos]
  · by_contra! big
    have b := mul_le_mul_of_nonneg_left (show x/h+g+1 ≤ y by omega) hpos.le
    linarith only [b,m,u,e,mul_lt_mul_of_pos_right c gpos]

/-- A single square defect admits at most gcd(h,J) ordered-by-size patterns. -/
theorem fixed_defect (S : Finset Row) (hpos : 0 < h)
    (ok : ∀ x ∈ S, Valid B h x ∧ x.1 = J) : S.card ≤ Int.gcd h J := by
  let g : ℤ := Int.gcd h J
  have gp : 0 < g := by unfold g; positivity
  let x := (2*B+h)*g
  have count : (Ioc (x/h) (x/h+g)).card = Int.gcd h J := by
    rw [Int.card_Ioc,add_sub_cancel_left]
    exact Int.toNat_natCast _
  rw [← count]
  apply card_le_card_of_injOn (code B h J)
  · rintro ⟨j,p,q,r,t⟩ hx
    obtain ⟨w,eq⟩ := ok _ hx
    change j = J at eq
    subst j
    change Pattern B h p q r t J at w
    obtain ⟨a,c⟩ := w.range
    apply window hpos gp a c
    rw [scale w]
    unfold x g
    ring
  · rintro ⟨j,p,q,r,t⟩ hx ⟨j',p',q',r',t'⟩ hy he
    obtain ⟨w,eq⟩ := ok _ hx
    obtain ⟨v,eq'⟩ := ok _ hy
    change j = J at eq
    change j' = J at eq'
    subst j
    subst j'
    change Pattern B h p q r t J at w
    change Pattern B h p' q' r' t' J at v
    have s := congrArg (fun i : ℤ => h*i) he
    change h * code B h J (J,p,q,r,t) = h * code B h J (J,p',q',r',t') at s
    rw [scale w,scale v] at s
    have eqs := mul_right_cancel₀ gp.ne' s
    obtain ⟨e1,e2,e3,e4⟩ := w.unique v (by omega)
    simp only [e1,e2,e3,e4]

/-- Count every possible positive defect using the height inequality. -/
theorem endpoint_bound (S : Finset Row) (bpos : 0 < B) (hpos : 0 < h)
    (ok : ∀ x ∈ S, Valid B h x) :
    S.card ≤ ∑ j ∈ Icc (1 : ℤ) (h^3/(32*B)), Int.gcd h j := by
  have mem : ∀ x ∈ S, x.1 ∈ Icc (1 : ℤ) (h^3/(32*B)) := by
    intro x hx
    have w := ok x hx
    unfold Valid at w
    rw [mem_Icc]
    refine ⟨by have := w.jpos; omega,?_⟩
    apply (Int.le_ediv_iff_mul_le (by positivity : 0 < 32*B)).mpr
    rw [mul_comm]
    exact w.height
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Icc (1 : ℤ) (h^3/(32*B))) mem]
  apply sum_le_sum
  intro j _
  apply fixed_defect (B := B) _ hpos
  intro x hx
  obtain ⟨hx,e⟩ := mem_filter.mp hx
  exact ⟨ok x hx,e⟩

end SharpCubic
