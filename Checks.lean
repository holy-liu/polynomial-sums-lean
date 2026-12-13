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
