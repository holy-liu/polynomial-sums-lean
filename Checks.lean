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

example : (122 : ℤ)^3 + 138^3 + 142^3 = 127^3 + 129^3 + 146^3 := by norm_num

example (x y : Fin 3 → ℤ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 36000) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 36000)
    (hxy : ∀ i j, x i ≠ y j) :
    (∑ i, (10^12 + x i)^4) ≠ ∑ i, (10^12 + y i)^4 := by
  intro e
  rcases QuarticShortInterval.height_cases (10^12) 36000 (by norm_num)
    (by norm_num) x y hx hy hxy e with ⟨_,h⟩ | ⟨_,h⟩ <;> norm_num at h
