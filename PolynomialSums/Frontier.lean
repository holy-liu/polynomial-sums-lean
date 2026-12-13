import PolynomialSums.Span

/-! A divisor criterion for the largest starting point, for all widths at least 136. -/
namespace SharpCubic

def Slots (m h k : ℤ) : Prop :=
  (h = 4*m+1 ∧ (k = -1 ∨ k = 1)) ∨
  (h = 4*m+2 ∧ (k = -2 ∨ k = 0 ∨ k = 2)) ∨
  (h = 4*m+3 ∧ (k = -3 ∨ k = -1 ∨ k = 1 ∨ k = 3))

private theorem far (m H : ℤ) (hm : 34 ≤ m) (hL : 4*m ≤ H) (hU : H ≤ 4*m+3) :
    4*H^2 < 2*m^3-3*m := by
  have e := mul_nonneg (show 0 ≤ m-34 by omega) (sq_nonneg m)
  have f := mul_le_mul_of_nonneg_right hm (show 0 ≤ m by omega)
  have g := mul_nonneg (show 0 ≤ 4*m+3-H by omega) (show 0 ≤ 4*m+3+H by omega)
  linarith only [e,f,g,hm]

private theorem cutoff (m B h k : ℤ) (hm : 34 ≤ m)
    (hL : 4*m < h) (hU : h ≤ 4*m+3) (big : 2*m^3-3*m < B)
    (par : ∃ s, k = 2*s-h) (hk : |k| < h)
    (loss : 32*B ≤ h^3-h*(2*h-|k|)*|k|) : Slots m h k := by
  have aux (a : ℤ) (ha : a ≤ |k|) : 32*B ≤ h^3-h*(2*h-a)*a := by
    have hpos : 0 < h := by omega
    have v := mul_nonneg hpos.le (mul_nonneg (show 0 ≤ |k|-a by omega)
      (show 0 ≤ 2*h-|k|-a by omega))
    linarith only [loss,v]
  have sq := mul_le_mul_of_nonneg_right hm (show 0 ≤ m by omega)
  obtain ⟨s,hs⟩ := par
  unfold Slots
  rcases (show h = 4*m+1 ∨ h = 4*m+2 ∨ h = 4*m+3 by omega) with e|e|e
  · have l : |k| < 3 := by
      by_contra! t
      have c := aux 3 t
      rw [e] at c
      linarith only [big,c,sq,hm]
    rw [abs_lt] at l
    omega
  · have l : |k| < 4 := by
      by_contra! t
      have c := aux 4 t
      rw [e] at c
      linarith only [big,c,sq,hm]
    rw [abs_lt] at l
    omega
  · have l : |k| < 5 := by
      by_contra! t
      have c := aux 5 t
      rw [e] at c
      linarith only [big,c,sq,hm]
    rw [abs_lt] at l
    omega

theorem Pattern.narrow {B h p q r t J m : ℤ} (w : Pattern B h p q r t J)
    (hm : 34 ≤ m) (hU : h ≤ 4*m+3) (big : 2*m^3-3*m < B) :
    J = 1 ∧ Slots m h (2*(r+t)-h) := by
  have hL : 4*m < h := by
    by_contra! hh
    exact big.not_ge (upper m B (by omega) (w.hit hh))
  have pos : 0 < B := by linarith only [far m h hm hL.le hU,big,sq_nonneg h]
  have j : J = 1 := by
    have jp := w.jpos
    by_contra ne
    have a := mul_le_mul_of_nonneg_left (show 2 ≤ J by omega)
      (show 0 ≤ 32*B by positivity)
    have e := mul_nonneg (show 0 ≤ m-34 by omega) (sq_nonneg m)
    have f := mul_le_mul_of_nonneg_right hm (show 0 ≤ m by omega)
    have hpos : 0 < h := by omega
    have mpos : 0 < m := by omega
    have g := mul_nonneg (show 0 ≤ 4*m+3-h by omega)
      (show 0 ≤ (4*m+3)^2+(4*m+3)*h+h^2 by positivity)
    linarith only [big,a,e,f,g,w.height,hm]
  refine ⟨j,cutoff m B h _ hm hL hU big ⟨_,rfl⟩ ?_ ?_⟩
  · obtain ⟨a,c⟩ := w.range
    exact abs_lt.mpr ⟨by omega, by omega⟩
  · simpa only [j,mul_one] using w.loss _ rfl

/- The only even span in the list has even r+t by the product equation. -/
private theorem nonzero_slot {B h p q r t m : ℤ} (w : Pattern B h p q r t 1)
    (slots : Slots m h (2*(r+t)-h)) : 2*(r+t)-h ≠ 0 := by
  intro z
  unfold Slots at slots
  have e : h = 4*m+2 := by omega
  have a : h*r*t = 2*((2*m+1)*r*t) := by rw [e]; ring
  have c := w.product
  rw [mul_one,a] at c
  omega

/-- Integer reconstruction conditions. The input e is a positive divisor of |h*k-4|. -/
structure Test (B h k d e p q r t : ℤ) : Prop where
  ep : 0 < e
  factor : d*e = h*k-4
  sum : 2*(r+t) = h+k
  total : p+q = h+(r+t)
  minus : d = (t-r)-(q-p)
  plus : e = (t-r)+(q-p)
  product : 2*B+h+(r+t) = h*r*t
  order : 0 < r ∧ r ≤ t ∧ t < p ∧ p ≤ q ∧ q < h

theorem Test.pattern {B h k d e p q r t : ℤ} (w : Test B h k d e p q r t) :
    Pattern B h p q r t 1 := by
  obtain ⟨_,f,s,a,b,c,m,hr,hrt,htp,hpq,hqh⟩ := w
  have eq : q = r+t+h-p := by omega
  have hv : p^2+q^2-(r^2+t^2+h^2) = 2*1 := by
    rw [b,c,show k = 2*(r+t)-h by omega,eq] at f
    rw [eq]
    have aux : 2*(p^2+(r+t+h-p)^2-(r^2+t^2+h^2)) = 4 := by
      linear_combination -f
    omega
  refine ⟨hr,hrt,htp,hpq,hqh,by omega,hv,by decide,?_⟩
  rw [eq] at hv ⊢
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination 3*(2*B+h+(r+t))*hv + 6*m

theorem Test.unique {B B' h k d e p q r t p' q' r' t' : ℤ}
    (w : Test B h k d e p q r t) (w' : Test B' h k d e p' q' r' t') :
    B = B' ∧ p = p' ∧ q = q' ∧ r = r' ∧ t = t' := by
  obtain ⟨_,_,s,a,b,c,m,_⟩ := w
  obtain ⟨_,_,s',a',b',c',m',_⟩ := w'
  have er : r = r' := by omega
  have et : t = t' := by omega
  rw [er,et] at m
  omega

/-- The base case or a successful divisor test in one of eight nonzero slots. -/
def Candidate (m H B : ℤ) : Prop :=
  B = 2*m^3-3*m ∨
  (2*m^3-3*m < B ∧ ∃ h k d e p q r t, h ≤ H ∧ Slots m h k ∧ k ≠ 0 ∧
    Test B h k d e p q r t)

theorem Candidate.hit {m H B : ℤ} (hm : 34 ≤ m) (hL : 4*m ≤ H)
    (w : Candidate m H B) : Hit B H := by
  rcases w with eq|⟨_,h,k,d,e,p,q,r,t,hh,_,_,test⟩
  · subst B
    obtain ⟨x,y,hx,hy,sep,he⟩ := attain m (by omega)
    exact ⟨x,y,fun i => ⟨(hx i).1,(hx i).2.trans hL⟩,
      fun i => ⟨(hy i).1,(hy i).2.trans hL⟩,sep,he⟩
  · exact test.pattern.hit hh

theorem dominates {m H b : ℤ} (hm : 34 ≤ m) (hL : 4*m ≤ H) (hU : H ≤ 4*m+3)
    (w : Hit b H) : ∃ B, b ≤ B ∧ Candidate m H B := by
  by_cases le : b ≤ 2*m^3-3*m
  · exact ⟨_,le,Or.inl rfl⟩
  have big : 2*m^3-3*m < b := by omega
  obtain ⟨B,h,p,q,r,t,J,lo,hi,v⟩ := normalize b H (by omega)
    ((far m H hm hL hU).trans big) w
  obtain ⟨j,slots⟩ := v.narrow hm (hi.trans hU) (big.trans_le lo)
  subst J
  have nz := nonzero_slot v slots
  have gap := v.gaps
  have pos : 0 < (t-r)+(q-p) := by
    have rt := v.rt
    have pq := v.pq
    by_contra! hn
    rw [show t-r = 0 by omega,show q-p = 0 by omega] at gap
    have hl : 4*m < h := by unfold Slots at slots; omega
    have dv : h ∣ 4 := ⟨2*(r+t)-h,by linarith only [gap]⟩
    have := Int.le_of_dvd (show (0 : ℤ) < 4 by decide) dv
    omega
  refine ⟨B,lo,Or.inr ⟨big.trans_le lo,h,_,(t-r)-(q-p),(t-r)+(q-p),p,q,r,t,hi,
    slots,nz,pos,?_,by omega,?_,rfl,rfl,?_,v.rpos,v.rt,v.tp,v.pq,v.qh⟩⟩
  · linear_combination gap
  · exact v.sum.trans (add_comm _ _)
  · simpa only [mul_one] using v.product

/-- Equivalence of the two maximum problems, including attainment. -/
theorem largest_iff {m H B : ℤ} (hm : 34 ≤ m) (hL : 4*m ≤ H) (hU : H ≤ 4*m+3) :
    IsGreatest {b : ℤ | Hit b H} B ↔ IsGreatest {b : ℤ | Candidate m H b} B := by
  constructor
  · rintro ⟨v,top⟩
    obtain ⟨b,le,test⟩ := dominates hm hL hU v
    have eq := le_antisymm le (top (test.hit hm hL))
    exact ⟨eq.symm ▸ test,fun x hx => top (Candidate.hit hm hL hx)⟩
  · rintro ⟨v,top⟩
    refine ⟨Candidate.hit hm hL v,?_⟩
    intro x hx
    obtain ⟨b,le,test⟩ := dominates hm hL hU hx
    exact le.trans (top test)

end SharpCubic
