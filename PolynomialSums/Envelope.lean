import PolynomialSums.Frontier

/-! Sharp upper envelopes for the three nonzero residue classes of the width. -/
namespace SharpCubic

/-- Twice the upper envelope. At odd widths the envelope can be half-integral. -/
def cap (m H : ℤ) : ℤ :=
  if H = 4*m+1 then 4*m^3+m^2-2*m-1
  else if H = 4*m+2 then 4*m^3+2*m^2-2*m-2
  else 4*m^3+7*m^2+m-2

def Special (m H : ℤ) : Prop :=
  ∃ n : ℤ, 0 ≤ n ∧
    ((H = 4*m+1 ∧ m = n^2+n+1) ∨ (H = 4*m+2 ∧ m = 2*n^2) ∨
      (H = 4*m+3 ∧ m = n^2))

private theorem cap_increases {m h H : ℤ} (hm : 34 ≤ m)
    (lo : 4*m < h) (lt : h < H) (hi : H ≤ 4*m+3) : cap m h < cap m H := by
  have a : 1 < m^2 := by nlinarith
  unfold cap
  split_ifs <;> omega

private theorem base_below {m H : ℤ} (hm : 34 ≤ m) :
    2*(2*m^3-3*m) < cap m H := by
  unfold cap
  split_ifs <;> linarith only [hm,sq_nonneg m]

private theorem loss_id {B h k d e p q r t : ℤ} (w : Test B h k d e p q r t) :
    32*B = h*(h-k)^2-8*(h+k)-4*h*(q-p)^2 ∧
    32*B = h*(h+k)^2-8*(3*h+k)-4*h*(t-r)^2 := by
  have hk : k = 2*(r+t)-h := by have := w.sum; omega
  have bal := w.pattern.balance k hk
  have gap := w.pattern.gaps
  rw [← hk] at gap
  constructor
  · linear_combination bal - 2*h*gap
  · linear_combination bal + 2*h*gap

private theorem tight {B h k d e p q r t m : ℤ} (hm : 34 ≤ m)
    (w : Test B h k d e p q r t) (sl : Slots m h k) (nz : k ≠ 0) :
    2*B ≤ cap m h ∧ (2*B = cap m h → Special m h) := by
  have pos : 0 < h := by unfold Slots at sl; omega
  obtain ⟨f,g⟩ := loss_id w
  have u := mul_nonneg pos.le (sq_nonneg (q-p))
  have v := mul_nonneg pos.le (sq_nonneg (t-r))
  have gap := w.pattern.gaps
  rw [show 2*(r+t)-h = k by have := w.sum; omega] at gap
  have sum := w.sum
  have total := w.total
  obtain ⟨_,rt,_,pq,_⟩ := w.order
  have sq := mul_le_mul_of_nonneg_right hm (show 0 ≤ m by omega)
  rcases sl with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · subst h
    rw [cap,ite_eq_left rfl]
    rcases b with rfl|rfl
    · have lt : 2*B < 4*m^3+m^2-2*m-1 := by linarith only [g,v,hm]
      exact ⟨lt.le,fun e => (lt.ne e).elim⟩
    · refine ⟨by linarith only [f,u],fun eq => ?_⟩
      have z : (q-p)^2 = 0 := by
        apply mul_left_cancel₀ pos.ne'
        linarith only [eq,f]
      have ev : t-r = 2*(m-r)+1 := by omega
      rw [ev,z] at gap
      exact ⟨m-r,by omega,Or.inl ⟨rfl,by linarith only [gap]⟩⟩
  · subst h
    rw [cap,ite_eq_right (by omega),ite_eq_left rfl]
    rcases b with rfl|rfl|rfl
    · have lt : 2*B < 4*m^3+2*m^2-2*m-2 := by linarith only [g,v,hm]
      exact ⟨lt.le,fun e => (lt.ne e).elim⟩
    · contradiction
    · refine ⟨by linarith only [f,u],fun eq => ?_⟩
      have z : (q-p)^2 = 0 := by
        apply mul_left_cancel₀ pos.ne'
        linarith only [eq,f]
      have ev : t-r = 2*(m+1-r) := by omega
      rw [ev,z] at gap
      have eo : (m+1-r)^2 = 2*m := by linarith only [gap]
      obtain ⟨n,en⟩ : ∃ n : ℤ, m+1-r = 2*n := by
        rcases Int.even_or_odd (m+1-r) with ⟨n,en⟩|⟨n,en⟩
        · exact ⟨n,by omega⟩
        · rw [en] at eo
          have bad : 2*(m-2*n^2-2*n) = 1 := by linarith only [eo]
          omega
      rw [en] at eo
      exact ⟨n,by omega,Or.inr (Or.inl ⟨rfl,by linarith only [eo]⟩)⟩
  · subst h
    rw [cap,ite_eq_right (by omega),ite_eq_right (by omega)]
    suffices aux : 2*B < 4*m^3+7*m^2+m-2 ∨
        (2*B = 4*m^3+7*m^2+m-2 ∧ Special m (4*m+3)) by
      rcases aux with l|⟨eq,s⟩
      · exact ⟨l.le,fun e => (l.ne e).elim⟩
      · exact ⟨eq.le,fun _ => s⟩
    rcases b with rfl|rfl|rfl|rfl
    · left; linarith only [g,v,hm,sq]
    · left; linarith only [g,v,hm]
    · have up : 1 ≤ q-p := by omega
      have us : 1 ≤ (q-p)^2 := by nlinarith only [up]
      have good := mul_le_mul_of_nonneg_left us pos.le
      rcases lt_or_eq_of_le (show 2*B ≤ 4*m^3+7*m^2+m-2 by linarith only [f,good]) with l|eq
      · exact Or.inl l
      have z : (q-p)^2 = 1 := by
        apply mul_left_cancel₀ pos.ne'
        linarith only [eq,f]
      have ev : t-r = 2*(m+1-r) := by omega
      rw [ev,z] at gap
      exact Or.inr ⟨eq,m+1-r,by omega,Or.inr (Or.inr ⟨rfl,by linarith only [gap]⟩)⟩
    · left; linarith only [f,u,hm,sq]

theorem envelope {m H b : ℤ} (hm : 34 ≤ m) (lo : 4*m < H) (hi : H ≤ 4*m+3)
    (w : Hit b H) : 2*b ≤ cap m H ∧ (2*b = cap m H → Special m H) := by
  obtain ⟨B,lb,test⟩ := dominates hm lo.le hi w
  rcases test with base|⟨_,h,k,d,e,p,q,r,t,hh,sl,nz,v⟩
  · have := base_below (H := H) hm
    omega
  have bd := tight hm v sl nz
  rcases lt_or_eq_of_le hh with lt|eq
  · have a := cap_increases hm (show 4*m < h by unfold Slots at sl; omega) lt hi
    omega
  · subst h
    exact ⟨by omega,fun e => bd.2 (by omega)⟩

private theorem twice_tri (n : ℤ) : ∃ a : ℤ, 2*a = n^2+n := by
  rcases Int.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
  · exact ⟨2*k^2+k,by rw [h]; ring⟩
  · exact ⟨2*k^2+3*k+1,by rw [h]; ring⟩

theorem special_hit {m H : ℤ} (hm : 34 ≤ m) (s : Special m H) :
    ∃ B, 2*B = cap m H ∧ Hit B H := by
  obtain ⟨n,hn,⟨rfl,em⟩|⟨rfl,em⟩|⟨rfl,em⟩⟩ := s
  · obtain ⟨a,ha⟩ := twice_tri n
    let B := 2*m^3-m+2*a^2+2*a
    have eq : 2*B = 4*m^3+m^2-2*m-1 := by
      unfold B
      rw [show m = 2*a+1 by omega]
      ring
    refine ⟨B,by simpa [cap] using eq,?_⟩
    suffices w : Test B (4*m+1) 1 (2*n+1) (2*n+1) (3*m+1) (3*m+1) (m-n) (m+n+1) from
      w.pattern.hit le_rfl
    refine ⟨by omega,by rw [em]; ring,by omega,by omega,by omega,by omega,?_,?_⟩
    · rw [eq,em]; ring
    · have := sq_nonneg n
      omega
  · let B := 2*m^3+m^2-m-1
    have eq : 2*B = 4*m^3+2*m^2-2*m-2 := by unfold B; ring
    have nn : 1 ≤ n := by
      by_contra! h
      rw [show n = 0 by omega] at em
      norm_num at em
      omega
    refine ⟨B,by simpa [cap,show 4*m+2 ≠ 4*m+1 by omega] using eq,?_⟩
    suffices w : Test B (4*m+2) 2 (4*n) (4*n) (3*m+2) (3*m+2) (m+1-2*n) (m+1+2*n) from
      w.pattern.hit le_rfl
    refine ⟨by omega,by rw [em]; ring,by omega,by omega,by omega,by omega,?_,?_⟩
    · rw [eq,em]; ring
    · have : n ≤ n^2 := by nlinarith
      omega
  · obtain ⟨a,ha⟩ := twice_tri m
    let B := 2*m^3+3*m^2+a-1
    have eq : 2*B = 4*m^3+7*m^2+m-2 := by unfold B; linarith only [ha]
    refine ⟨B,by simpa [cap,show 4*m+3 ≠ 4*m+1 by omega,
      show 4*m+3 ≠ 4*m+2 by omega] using eq,?_⟩
    suffices w : Test B (4*m+3) 1 (2*n-1) (2*n+1) (3*m+2) (3*m+3) (m+1-n) (m+1+n) from
      w.pattern.hit le_rfl
    refine ⟨by omega,by rw [em]; ring,by omega,by omega,by omega,by omega,?_,?_⟩
    · rw [eq,em]; ring
    · have : n ≤ n^2 := by nlinarith [sq_nonneg (n-1)]
      omega

/-- The exact conditions for attaining the envelope in each residue class. -/
theorem envelope_iff {m H : ℤ} (hm : 34 ≤ m) (lo : 4*m < H) (hi : H ≤ 4*m+3) :
    (∃ B, 2*B = cap m H ∧ IsGreatest {b : ℤ | Hit b H} B) ↔ Special m H := by
  constructor
  · rintro ⟨B,e,w⟩
    exact (envelope hm lo hi w.1).2 e
  · intro s
    obtain ⟨B,e,v⟩ := special_hit hm s
    refine ⟨B,e,v,?_⟩
    intro b hb
    have := (envelope hm lo hi hb).1
    omega

theorem frontier_exists {m H : ℤ} (hm : 34 ≤ m) (lo : 4*m < H) (hi : H ≤ 4*m+3) :
    ∃ B, IsGreatest {b : ℤ | Hit b H} B ∧ IsGreatest {b : ℤ | Candidate m H b} B := by
  have base : Candidate m H (2*m^3-3*m) := Or.inl rfl
  have bd : ∃ u, ∀ b, Hit b H → b ≤ u := by
    refine ⟨cap m H / 2,fun b hb => ?_⟩
    have := (envelope hm lo hi hb).1
    omega
  obtain ⟨B,v,top⟩ := Int.exists_greatest_of_bdd bd ⟨_,base.hit hm lo.le⟩
  have g : IsGreatest {b : ℤ | Hit b H} B := ⟨v,fun x hx => top x hx⟩
  exact ⟨B,g,(largest_iff hm lo.le hi).mp g⟩

end SharpCubic
