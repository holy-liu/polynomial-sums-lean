import PolynomialSums.Stability
import PolynomialSums.LocalCount

/-! Counting collisions with different ordinary sums in a transition interval. -/
namespace SharpCubic
open Finset
open scoped Classical
noncomputable section

def edgeSet (A : Finset ℤ) (b H : ℤ) : Finset ℤ :=
  A.filter fun t => H*edgeDist H t ≤ slack b H

private def forward (z : Collision) : Prop := (∑ i, z.2 i) < ∑ i, z.1 i

private theorem sorted_spread (x : Triple) : spread (x ∘ Tuple.sort x) = spread x := by
  have id (v : Triple) : spread v = 3*(∑ i, (v i)^2) - (∑ i, v i)^2 := by
    simp only [spread,Fin.sum_univ_three]
    ring
  rw [id,id]
  have e1 : (∑ i, (x ∘ Tuple.sort x) i) = ∑ i, x i := Equiv.sum_comp (Tuple.sort x) x
  have e2 : (∑ i, ((x ∘ Tuple.sort x) i)^2) = ∑ i, (x i)^2 :=
    Equiv.sum_comp (Tuple.sort x) (fun i => (x i)^2)
  rw [e1,e2]

private theorem forward_bound {A : Finset ℤ} {b H : ℤ}
    (hb : 0 < b) (hp : 0 < H) (band : H^2 ≤ 12*b) (small : (slack b H)^3 < 1458*b^2)
    (box : ∀ a ∈ A, 0 ≤ a ∧ a ≤ H) (S : Finset Collision)
    (ok : ∀ z ∈ S, Solution b A z) (dir : ∀ z ∈ S, forward z) :
    S.card ≤ 6 * (edgeSet A b H).card^3 := by
  have fit (z) (hz : z ∈ S) : Fits H z.1 ∧ Fits H z.2 :=
    ⟨fun i => box _ ((ok z hz).1 i),fun i => box _ ((ok z hz).2.1 i)⟩
  have data (z) (hz : z ∈ S) :
      (∑ i, z.1 i) - (∑ i, z.2 i) = 6 ∧ spread z.1 ≤ slack b H ∧
        ∀ i, z.2 i ∈ edgeSet A b H := by
    obtain ⟨fx,fy⟩ := fit z hz
    obtain ⟨hd,c⟩ := stability hb hp band _ _ fx fy (ok z hz).2.2.2 (dir z hz)
    have nn (i) (_ : i ∈ (univ : Finset (Fin 3))) : 0 ≤ edgeDist H (z.2 i) :=
      le_min (fy i).1 (sub_nonneg.mpr (fy i).2)
    refine ⟨hd,?_,?_⟩
    · exact (le_add_of_nonneg_right (mul_nonneg hp.le (sum_nonneg nn))).trans c
    · intro i
      refine mem_filter.mpr ⟨(ok z hz).2.1 i,?_⟩
      exact (mul_le_mul_of_nonneg_left (single_le_sum nn (mem_univ i)) hp.le).trans
        ((le_add_of_nonneg_left (spread_nonneg z.1)).trans c)
  let keys := (univ : Finset (Equiv.Perm (Fin 3))) ×ˢ
    (Fintype.piFinset fun _ : Fin 3 => edgeSet A b H)
  let code (z : Collision) := (Tuple.sort z.1,z.2)
  have le : S.card ≤ keys.card := by
    apply card_le_card_of_injOn code
    · intro z hz
      exact mem_product.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr (data z hz).2.2⟩
    · intro z hz w hw eq
      have same := congrArg Prod.snd eq
      have ord := congrArg Prod.fst eq
      change z.2 = w.2 at same
      change Tuple.sort z.1 = Tuple.sort w.1 at ord
      have d := (data z hz).1
      rw [same] at d
      have s : (∑ i, z.1 i) = ∑ i, w.1 i := by have := (data w hw).1; omega
      have e := (ok z hz).2.2.2
      rw [same,← (ok w hw).2.2.2] at e
      have sameSorted : z.1 ∘ Tuple.sort z.1 = w.1 ∘ Tuple.sort w.1 := by
        apply sorted_unique hb small _ _ (fun i => (fit z hz).1 _) (fun i => (fit w hw).1 _)
          (Tuple.monotone_sort _) (Tuple.monotone_sort _)
        · exact (sorted_spread z.1).le.trans (data z hz).2.1
        · exact (sorted_spread w.1).le.trans (data w hw).2.1
        · exact (Equiv.sum_comp (Tuple.sort z.1) z.1).trans
            (s.trans (Equiv.sum_comp (Tuple.sort w.1) w.1).symm)
        · exact (Equiv.sum_comp (Tuple.sort z.1) (fun i => (b+z.1 i)^3)).trans
            (e.trans (Equiv.sum_comp (Tuple.sort w.1) (fun i => (b+w.1 i)^3)).symm)
      rw [ord] at sameSorted
      refine Prod.ext ?_ same
      funext i
      obtain ⟨j,rfl⟩ := (Tuple.sort w.1).surjective i
      exact congrFun sameSorted j
  simpa [keys,Fintype.card_perm,Nat.factorial,Fintype.card_piFinset] using le

/-- All unbalanced ordered collisions are controlled by the part of A at the two edges. -/
theorem unbalanced_bound {b H : ℤ} (hb : 0 < b) (hp : 0 < H)
    (band : H^2 ≤ 12*b) (small : (slack b H)^3 < 1458*b^2)
    (A : Finset ℤ) (box : ∀ a ∈ A, 0 ≤ a ∧ a ≤ H)
    (S : Finset Collision) (ok : ∀ z ∈ S, Solution b A z) (ne : ∀ z ∈ S, ¬ Balanced z) :
    S.card ≤ 12 * (edgeSet A b H).card^3 := by
  have h1 := forward_bound hb hp band small box (S.filter forward)
    (fun z hz => ok z (mem_filter.mp hz).1) (fun _ hz => (mem_filter.mp hz).2)
  let T := S.filter (fun z => ¬ forward z)
  have h2 : (T.image Prod.swap).card ≤ 6 * (edgeSet A b H).card^3 := by
    apply forward_bound hb hp band small box
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      obtain ⟨x,y,d,e⟩ := ok w (mem_filter.mp hw).1
      exact ⟨y,x,fun i j => (d j i).symm,e.symm⟩
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      obtain ⟨hw,n⟩ := mem_filter.mp hw
      exact lt_of_le_of_ne (le_of_not_gt n) (ne w hw)
  rw [card_image_of_injective _ Prod.swap_injective] at h2
  have eq : (S.filter forward).card + T.card = S.card :=
    card_filter_add_card_filter_not (s := S) (p := forward)
  omega

/-- The endpoint sum for the balanced part and one explicit boundary correction. -/
theorem transition_bound {b H : ℤ} (hb : 0 < b) (hp : 0 < H)
    (band : H^2 ≤ 12*b) (small : (slack b H)^3 < 1458*b^2)
    (A : Finset ℤ) (box : ∀ a ∈ A, 0 ≤ a ∧ a ≤ H)
    (S : Finset Collision) (ok : ∀ z ∈ S, Solution b A z) :
    S.card ≤ 72 * (∑ a ∈ A, ∑ c ∈ A, budget b a c) + 12 * (edgeSet A b H).card^3 := by
  rw [← card_filter_add_card_filter_not (s := S) (p := Balanced)]
  exact Nat.add_le_add
    (balanced_bound hb A box _ (fun z hz => ok z (mem_filter.mp hz).1)
      (fun _ hz => (mem_filter.mp hz).2))
    (unbalanced_bound hb hp band small A box _ (fun z hz => ok z (mem_filter.mp hz).1)
      (fun _ hz => (mem_filter.mp hz).2))

end
end SharpCubic
