import PolynomialSums

#print axioms PowerShiftRigidity.no_three
#print axioms PowerShiftRigidity.at_most_two
#print axioms PowerShiftRigidity.total
#print axioms TripleShiftBudget.sharp_example
#print axioms PolynomialTripleRigidity.finite_box
#print axioms CubicProgressionHeight.height_box
#print axioms CubicProgressionHeight.sharp_family
#print axioms CubicProgressionHeight.interval_family
#print axioms QuarticShortInterval.height_cases
#print axioms PolynomialProgressionHeight.far_progression
#print axioms MatchingReduction.hereditary_finite
#print axioms MatchingExtraction.extract
#print axioms Exceptional.marked_bound
#print axioms Exceptional.two_colour
#print axioms Exceptional.difference_bound
#print axioms Exceptional.common_bound
#print axioms Exceptional.outside_bound
#print axioms Exceptional.classify
#print axioms Exceptional.finite_bound
#print axioms SharpCubic.upper
#print axioms SharpCubic.attain
#print axioms SharpCubic.largest_start
#print axioms SharpCubic.six_distinct
#print axioms SharpCubic.normalize
#print axioms SharpCubic.Pattern.height
#print axioms SharpCubic.Pattern.narrow
#print axioms SharpCubic.Test.pattern
#print axioms SharpCubic.Test.unique
#print axioms SharpCubic.largest_iff
#print axioms SharpCubic.frontier_exists
#print axioms SharpCubic.envelope
#print axioms SharpCubic.envelope_iff
#print axioms SharpCubic.fixed_defect
#print axioms SharpCubic.endpoint_bound
#print axioms SharpCubic.local_bound
#print axioms SharpCubic.product_options
#print axioms SharpCubic.critical_bound
#print axioms SharpCubic.defect_bound
#print axioms SharpCubic.defect_dvd
#print axioms SharpCubic.sum_rigid
#print axioms SharpCubic.quadratic_family
#print axioms SharpCubic.quadratic_sharp
#print axioms SharpCubic.balanced_bound
#print axioms SharpCubic.window_bound
#print axioms SharpCubic.critical_full
#print axioms SharpCubic.spread_defect
#print axioms SharpCubic.stability
#print axioms SharpCubic.sorted_unique
#print axioms SharpCubic.unbalanced_bound
#print axioms SharpCubic.transition_bound
#print axioms SharpCubic.forced_triple
#print axioms SharpCubic.second_order_sorted
#print axioms SharpCubic.second_order
#print axioms SharpCubic.last_unique
#print axioms SharpCubic.pell_next
#print axioms SharpCubic.pell_collision
#print axioms SharpCubic.square_root_lower
#print axioms SharpCubic.optimal_upper_sorted
#print axioms SharpCubic.optimal_upper
#print axioms SharpCubic.limit_family
#print axioms SharpCubic.limit_excess
#print axioms SharpCubic.optimal_lower

example : SharpCubic.Unequal 305532 1660 := by
  have h := SharpCubic.limit_family 0 (by decide)
  norm_num [SharpCubic.limitWidth,SharpCubic.limitStart] at h
  exact h

example : SharpCubic.Unequal 10351 307 := by
  have h := (SharpCubic.quadratic_family 7 (by decide)).1
  norm_num at h
  exact h

example : IsGreatest {b : ℤ | SharpCubic.Hit b 147} 97865 := by
  have s : SharpCubic.Special 36 147 := ⟨6, by norm_num, Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨B,e,w⟩ := (SharpCubic.envelope_iff (m := 36) (H := 147)
    (by norm_num) (by norm_num) (by norm_num)).mpr s
  norm_num [SharpCubic.cap] at e
  exact (show B = 97865 by omega) ▸ w

example : (122 : ℤ)^3 + 138^3 + 142^3 = 127^3 + 129^3 + 146^3 := by norm_num

example (x y : Fin 3 → ℤ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 36000) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 36000)
    (hxy : ∀ i j, x i ≠ y j) :
    (∑ i, (10^12 + x i)^4) ≠ ∑ i, (10^12 + y i)^4 := by
  intro e
  rcases QuarticShortInterval.height_cases (10^12) 36000 (by norm_num)
    (by norm_num) x y hx hy hxy e with ⟨_,h⟩ | ⟨_,h⟩ <;> norm_num at h
