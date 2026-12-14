import PolynomialSums.Endpoints
import PolynomialSums.Defect

/-! An explicit count of ordered collisions for arbitrary subsets of far intervals. -/
namespace SharpCubic
open Finset
open scoped Classical
noncomputable section

abbrev Triple := Fin 3 → ℤ
abbrev Collision := Triple × Triple
private abbrev OrderKey := Bool × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)

private def reorder (i : OrderKey) (z : Collision) : Collision :=
  let u := (z.1 ∘ i.2.1, z.2 ∘ i.2.2)
  if i.1 then u.swap else u

private theorem reorder_injective (i : OrderKey) : Function.Injective (reorder i) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  have aux {a c : Triple} (p : Equiv.Perm (Fin 3)) (h : a ∘ p = c ∘ p) : a = c := by
    funext j
    obtain ⟨k,rfl⟩ := p.surjective j
    exact congrFun h k
  rcases i with ⟨s,p,q⟩
  cases s <;> simp [reorder] at e
  · exact Prod.ext (aux p e.1) (aux q e.2)
  · exact Prod.ext (aux p e.2) (aux q e.1)

private def restore (a c : ℤ) (x : Row) : Collision :=
  (![a, a+x.2.1, a+x.2.2.1], ![a+x.2.2.2.1, a+x.2.2.2.2, c])

private def encoded (b a c : ℤ) (z : Collision) : Prop :=
  0 ≤ a ∧ a < c ∧ ∃ w : Row, Valid (b+a) (c-a) w ∧ z = restore a c w

private theorem from_sorted {b H : ℤ} (hb : 0 < b)
    {x y : Triple} (hx : Fits H x) (hs : (∑ i, x i) = ∑ i, y i)
    (mx : Monotone x) (my : Monotone y) (lo : x 0 < y 0)
    (e : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3) :
    encoded b (x 0) (y 2) (x,y) := by
  obtain ⟨J,w⟩ := ordered_of_sum b H hb x y hx hs mx my lo e
  refine ⟨(hx 0).1,lo.trans_le (my (by decide)),
    (J,x 1-x 0,x 2-x 0,y 0-x 0,y 1-x 0),w,?_⟩
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [restore]

/-- A is a set of offsets. Repetition is permitted within each triple. -/
def Solution (b : ℤ) (A : Finset ℤ) (z : Collision) : Prop :=
  (∀ i, z.1 i ∈ A) ∧ (∀ i, z.2 i ∈ A) ∧ (∀ i j, z.1 i ≠ z.2 j) ∧
    (∑ i, (b+z.1 i)^3) = ∑ i, (b+z.2 i)^3

def Balanced (z : Collision) : Prop := (∑ i, z.1 i) = ∑ i, z.2 i

theorem Solution.balanced {b H : ℤ} {A : Finset ℤ} {z : Collision}
    (hz : Solution b A z) (hb : 0 ≤ b) (width : H^2 ≤ 9*b+2*H+18)
    (box : ∀ a ∈ A, 0 ≤ a ∧ a ≤ H) : Balanced z :=
  sum_rigid hb width _ _ (fun i => box _ (hz.1 i)) (fun i => box _ (hz.2.1 i)) hz.2.2.2

private theorem encode {b H : ℤ} {A : Finset ℤ}
    (hb : 0 < b) (box : ∀ a ∈ A, 0 ≤ a ∧ a ≤ H)
    (z : Collision) (hz : Solution b A z) (hs : Balanced z) :
    ∃ k ∈ (univ : Finset OrderKey) ×ˢ (A ×ˢ A), encoded b k.2.1 k.2.2 (reorder k.1 z) := by
  obtain ⟨hx,hy,dis,e⟩ := hz
  let p := Tuple.sort z.1
  let q := Tuple.sort z.2
  let x := z.1 ∘ p
  let y := z.2 ∘ q
  have fx : Fits H x := fun i => box _ (hx _)
  have fy : Fits H y := fun i => box _ (hy _)
  have same : (∑ i, x i) = ∑ i, y i :=
    (Equiv.sum_comp p z.1).trans ((show (∑ i, z.1 i) = ∑ i, z.2 i from hs).trans
      (Equiv.sum_comp q z.2).symm)
  have eqn : (∑ i, (b+x i)^3) = ∑ i, (b+y i)^3 :=
    (Equiv.sum_comp p (fun i => (b+z.1 i)^3)).trans
      (e.trans (Equiv.sum_comp q (fun i => (b+z.2 i)^3)).symm)
  have ne : x 0 ≠ y 0 := dis _ _
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨((false,p,q),x 0,y 2),mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨hx _,hy _⟩⟩,from_sorted hb fx same (Tuple.monotone_sort _) (Tuple.monotone_sort _) l eqn⟩
  · exact ⟨((true,p,q),y 0,x 2),mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨hy _,hx _⟩⟩,from_sorted hb fy same.symm (Tuple.monotone_sort _) (Tuple.monotone_sort _) l eqn.symm⟩

/-- Weight of one pair of endpoints. Only increasing pairs contribute. -/
def budget (b a c : ℤ) : ℕ :=
  if a < c then ∑ j ∈ Icc (1 : ℤ) ((c-a)^3/(32*(b+a))), Int.gcd (c-a) j else 0

private theorem count_key (S : Finset Collision) {b a c : ℤ} (pos : 0 < b) (i : OrderKey)
    (ok : ∀ z ∈ S, encoded b a c (reorder i z)) : S.card ≤ budget b a c := by
  rcases S.eq_empty_or_nonempty with he|⟨z,hz⟩
  · simp [he]
  have ha := (ok z hz).1
  have hc := (ok z hz).2.1
  have existsRow : ∀ x ∈ S, ∃ w : Row, Valid (b+a) (c-a) w ∧
      reorder i x = restore a c w := fun x hx => (ok x hx).2.2
  choose! f hf using existsRow
  have inj : Set.InjOn f S := by
    intro x hx y hy eq
    apply reorder_injective i
    rw [(hf x hx).2,(hf y hy).2,eq]
  rw [← card_image_of_injOn inj,budget,ite_eq_left hc]
  apply endpoint_bound _ (by omega) (by omega)
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  exact (hf x hx).1

/-- For any subset, count all ordered pairs with disjoint supports. -/
theorem balanced_bound {b H : ℤ} (pos : 0 < b)
    (A : Finset ℤ) (box : ∀ a ∈ A, 0 ≤ a ∧ a ≤ H)
    (S : Finset Collision) (ok : ∀ z ∈ S, Solution b A z) (hs : ∀ z ∈ S, Balanced z) :
    S.card ≤ 72 * ∑ a ∈ A, ∑ c ∈ A, budget b a c := by
  let keys := (univ : Finset OrderKey) ×ˢ (A ×ˢ A)
  let groupOf := fun k : OrderKey × ℤ × ℤ =>
    S.filter fun z => encoded b k.2.1 k.2.2 (reorder k.1 z)
  have cover : S ⊆ keys.biUnion groupOf := by
    intro z hz
    obtain ⟨k,hk,he⟩ := encode pos box z (ok z hz) (hs z hz)
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hz,he⟩⟩
  calc
    _ ≤ (keys.biUnion groupOf).card := card_le_card cover
    _ ≤ ∑ k ∈ keys, (groupOf k).card := card_biUnion_le
    _ ≤ ∑ k ∈ keys, budget b k.2.1 k.2.2 := by
      apply sum_le_sum
      intro k _
      exact count_key _ pos k.1 (fun z hz => (mem_filter.mp hz).2)
    _ = _ := by
      have n : Fintype.card OrderKey = 72 := by
        simp [OrderKey,Fintype.card_perm,Nat.factorial]
      simp only [keys,sum_product,sum_const,card_univ,n,smul_eq_mul]

theorem window_bound {b H : ℤ} (pos : 0 < b) (width : H^2 ≤ 9*b+2*H+18)
    (A : Finset ℤ) (box : ∀ a ∈ A, 0 ≤ a ∧ a ≤ H)
    (S : Finset Collision) (ok : ∀ z ∈ S, Solution b A z) :
    S.card ≤ 72 * ∑ a ∈ A, ∑ c ∈ A, budget b a c := by
  exact balanced_bound pos A box S ok (fun z hz => (ok z hz).balanced pos.le width box)

theorem local_bound {b H : ℤ} (hH : 1 ≤ H) (hb : 4*H^2 < b)
    (A : Finset ℤ) (box : ∀ a ∈ A, 0 ≤ a ∧ a ≤ H)
    (S : Finset Collision) (ok : ∀ z ∈ S, Solution b A z) :
    S.card ≤ 72 * ∑ a ∈ A, ∑ c ∈ A, budget b a c := by
  have pos : 0 < b := by nlinarith only [hb,sq_nonneg H]
  exact window_bound pos (by linarith only [hH,hb,pos] : H^2 ≤ 9*b+2*H+18) A box S ok

/-- At the critical scale only two products can occur at any given span. -/
theorem product_options {B h p q r t J b H : ℤ} (w : Pattern B h p q r t J)
    (lb : b ≤ B) (ub : B+h ≤ b+H) (crit : H^3 < 64*b) :
    J = 1 ∧ (r*t = 2*b/h+2 ∨ r*t = 2*b/h+3) := by
  obtain ⟨s0,s1⟩ := w.range
  have hp : 0 < h := by omega
  have hH : h ≤ H := by omega
  have cubes := pow_le_pow_left₀ hp.le hH 3
  have bp : 0 < B := by linarith only [cubes,lb,crit,show 0 < h^3 by positivity]
  have jp := w.jpos
  have j : J = 1 := by
    by_contra ne
    have a := mul_le_mul_of_nonneg_left (show 2 ≤ J by omega)
      (show 0 ≤ 32*B by positivity)
    linarith only [a,w.height,cubes,crit,lb]
  subst J
  have hh : 2*H < 3*h := by
    by_contra! bad
    have d := pow_le_pow_left₀ (by positivity : 0 ≤ 3*h) bad 3
    linarith only [d,crit,w.height,lb,bp]
  have e := w.product
  rw [mul_one,mul_assoc] at e
  have m := Int.emod_add_mul_ediv (2*b) h
  have n := Int.emod_nonneg (2*b) hp.ne'
  have u := Int.emod_lt_of_pos (2*b) hp
  have low : 2*b/h+1 < r*t := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [e,lb,m,n,s0]
  have high : r*t < 2*b/h+4 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [e,ub,s1,hh,m,u]
  exact ⟨rfl,by omega⟩

/-- All positive ordered factorizations of the two possible products. -/
def factorPairs (b h : ℤ) : Finset (ℕ × ℕ) :=
  (2*b/h+2).toNat.divisorsAntidiagonal ∪ (2*b/h+3).toNat.divisorsAntidiagonal

private abbrev ProductKey := OrderKey × (Σ _ : ℤ, ℕ × ℕ)

private def represents (b : ℤ) (k : ProductKey) (z : Collision) : Prop :=
  let h := k.2.1
  let r : ℤ := k.2.2.1
  let t : ℤ := k.2.2.2
  ∃ a p q, Pattern (b+a) h p q r t 1 ∧
    reorder k.1 z = restore a (a+h) (1,p,q,r,t)

private theorem represents_unique {b : ℤ} {k : ProductKey} {x y : Collision}
    (v : represents b k x) (w : represents b k y) : x = y := by
  obtain ⟨a,p,q,u,hx⟩ := v
  obtain ⟨a',p',q',u',hy⟩ := w
  have f := u.product
  have g := u'.product
  rw [mul_one] at f g
  have eq : a = a' := by omega
  subst a'
  obtain ⟨ep,eq,_,_⟩ := u.unique u' rfl
  apply reorder_injective k.1
  rw [hx,hy,ep,eq]

private theorem in_pairs {b h r t : ℤ} (rp : 0 < r) (rt : r ≤ t)
    (f : r*t = 2*b/h+2 ∨ r*t = 2*b/h+3) :
    (r.toNat,t.toNat) ∈ factorPairs b h := by
  have tp : 0 < t := by omega
  have m : r.toNat*t.toNat = (r*t).toNat := by
    rw [Int.toNat_mul rp.le tp.le]
  have pos : 0 < r*t := mul_pos rp tp
  rw [factorPairs,mem_union,Nat.mem_divisorsAntidiagonal,Nat.mem_divisorsAntidiagonal]
  dsimp only
  omega

/-- Count by span and factorization, without another factor for the minimum. -/
theorem critical_full {b H : ℤ} (hH : 1 ≤ H) (crit : H^3 < 64*b)
    (A : Finset ℤ) (box : ∀ a ∈ A, 0 ≤ a ∧ a ≤ H)
    (S : Finset Collision) (ok : ∀ z ∈ S, Solution b A z) :
    S.card ≤ 72 * ∑ h ∈ Icc (1 : ℤ) H, (factorPairs b h).card := by
  have hp : 0 < H := by omega
  have pos : 0 < b := by linarith only [crit,show 0 < H^3 by positivity]
  have width : H^2 ≤ 9*b+2*H+18 := by
    have a := mul_nonneg hp.le (sq_nonneg (3*H-11))
    linarith only [a,crit,hH,sq_nonneg H]
  let keys : Finset ProductKey :=
    (univ : Finset OrderKey) ×ˢ ((Icc (1 : ℤ) H).sigma (factorPairs b))
  have cover : ∀ z ∈ S, ∃ k ∈ keys, represents b k z := by
    intro z hz
    obtain ⟨⟨i,a,c⟩,hk,ha,lt,⟨J,p,q,r,t⟩,w,e⟩ :=
      encode pos box z (ok z hz) ((ok z hz).balanced pos.le width box)
    change Pattern (b+a) (c-a) p q r t J at w
    change a < c at lt
    change 0 ≤ a at ha
    have hc : c ≤ H := (box c (mem_product.mp (mem_product.mp hk).2).2).2
    obtain ⟨j,f⟩ := product_options w (by omega : b ≤ b+a) (by omega : b+a+(c-a) ≤ b+H) crit
    subst J
    refine ⟨(i,⟨c-a,r.toNat,t.toNat⟩),mem_product.mpr ⟨mem_univ _,
      mem_sigma.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,in_pairs w.rpos w.rt f⟩⟩,?_⟩
    · change 1 ≤ c-a
      omega
    · change c-a ≤ H
      omega
    · have rp := w.rpos
      have rt := w.rt
      simp only [represents,Int.toNat_of_nonneg rp.le,Int.toNat_of_nonneg
        (show 0 ≤ t by omega)]
      exact ⟨a,p,q,w,by simpa using e⟩
  choose! f hf hg using cover
  have le : S.card ≤ keys.card := by
    apply card_le_card_of_injOn f
    · exact fun z hz => hf z hz
    · intro x hx y hy eq
      exact represents_unique (hg x hx) (eq.symm ▸ hg y hy)
  have n : Fintype.card OrderKey = 72 := by
    simp [OrderKey,Fintype.card_perm,Nat.factorial]
  simpa only [keys,card_product,card_univ,n,card_sigma] using le

theorem critical_bound {b H : ℤ} (hH : 1 ≤ H) (_hb : 4*H^2 < b) (crit : H^3 < 64*b)
    (A : Finset ℤ) (box : ∀ a ∈ A, 0 ≤ a ∧ a ≤ H)
    (S : Finset Collision) (ok : ∀ z ∈ S, Solution b A z) :
    S.card ≤ 72 * ∑ h ∈ Icc (1 : ℤ) H, (factorPairs b h).card := by
  exact critical_full hH crit A box S ok

end
end SharpCubic
