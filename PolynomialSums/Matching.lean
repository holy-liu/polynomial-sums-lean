import Mathlib

namespace CollisionBlocks
open Finset
open scoped Classical
noncomputable section

def energy {α : Type*} (rows : Finset α) (weight : α → ℤ) :=
  ((rows ×ˢ rows).filter fun pair => weight pair.1 = weight pair.2).card

private theorem by_value {α : Type*} (rows : Finset α) (weight : α → ℤ) (values : Finset ℤ)
    (contains : ∀ row ∈ rows, weight row ∈ values) :
    energy rows weight = ∑ value ∈ values, ((rows.filter fun row => weight row = value).card)^2 := by
  unfold energy
  rw [card_eq_sum_card_fiberwise (t := values) (f := fun pair => weight pair.1)
    (fun pair hp => contains _ (mem_product.mp (mem_filter.mp hp).1).1)]
  apply sum_congr rfl
  intro value _
  rw [sq,← card_product]
  congr 1
  ext pair
  simp only [mem_filter,mem_product]
  grind

theorem split {α ι : Type*} [DecidableEq ι] (rows : Finset α) (weight : α → ℤ)
    (labels : Finset ι) (code : α → ι) (contains : ∀ row ∈ rows, code row ∈ labels)
    (limit : ℕ) (overlap : ∀ value : ℤ,
      ((rows.filter fun row => weight row = value).image code).card ≤ limit) :
    energy rows weight ≤ limit * ∑ label ∈ labels, energy (rows.filter (fun row => code row = label)) weight := by
  let values := rows.image weight
  have contains_value (row) (hr : row ∈ rows) : weight row ∈ values := mem_image_of_mem _ hr
  have block (label : ι) := by_value (rows.filter (fun row => code row = label)) weight values
    (fun row hr => contains_value row (mem_filter.mp hr).1)
  rw [by_value rows weight values contains_value]
  simp_rw [block]
  rw [sum_comm (s := labels),mul_sum]
  apply sum_le_sum
  intro value _
  let fiber := rows.filter fun row => weight row = value
  let reps (label : ι) := (fiber.filter fun row => code row = label).card
  have partition : fiber.card = ∑ label ∈ fiber.image code, reps label :=
    card_eq_sum_card_fiberwise (fun _ hr => mem_image_of_mem _ hr)
  change fiber.card^2 ≤ _
  rw [partition]
  have cs := sum_mul_sq_le_sq_mul_sq (fiber.image code) (fun _ => (1:ℕ)) reps
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  apply cs.trans
  apply Nat.mul_le_mul (overlap value)
  have sub : fiber.image code ⊆ labels := by
    intro label hl
    obtain ⟨row,hr,rfl⟩ := mem_image.mp hl
    exact contains row (mem_filter.mp hr).1
  apply (sum_le_sum_of_subset_of_nonneg sub (f := fun label => reps label ^ 2)
    (fun _ _ _ => Nat.zero_le _)).trans
  apply le_of_eq
  apply sum_congr rfl
  intro label _
  simp only [reps,fiber,filter_filter,and_comm]

abbrev Row := Fin 3 → ℕ

def triples (support : Finset ℕ) := Fintype.piFinset fun _ : Fin 3 => support

def cnt (poly : Polynomial ℤ) (support : Finset ℕ) (order : ℕ) : ℕ :=
  energy (Fintype.piFinset fun _ : Fin order => support)
    (fun row => ∑ i, poly.eval (row i : ℤ))

end
end CollisionBlocks

namespace SignedRowCover
open Finset CollisionBlocks
open scoped Classical
noncomputable section

def signed (poly : Polynomial ℤ) (row : Row) :=
  poly.eval (row 0 : ℤ) + poly.eval (row 1 : ℤ) - poly.eval (row 2 : ℤ)

def swapLast (pair : Row × Row) : Row × Row :=
  (![pair.1 0,pair.1 1,pair.2 2],![pair.2 0,pair.2 1,pair.1 2])

theorem recover (pair : Row × Row) : swapLast (swapLast pair) = pair := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem signed_bound (poly : Polynomial ℤ) (support : Finset ℕ) :
    cnt poly support 3 ≤ energy (triples support) (signed poly) := by
  apply card_le_card_of_injOn swapLast
  · intro pair hp
    obtain ⟨both,equal⟩ := mem_filter.mp hp
    obtain ⟨left,right⟩ := mem_product.mp both
    have hl := Fintype.mem_piFinset.mp left
    have hr := Fintype.mem_piFinset.mp right
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i
      · exact hl 0
      · exact hl 1
      · exact hr 2
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i
      · exact hr 0
      · exact hr 1
      · exact hl 2
    · simp only [Fin.sum_univ_three] at equal
      simp [signed,swapLast]
      linarith only [equal]
  · intro first _ second _ eqn
    exact (recover first).symm.trans ((congrArg swapLast eqn).trans (recover second))

abbrev Short := Fin 2 → ℕ

private def remove (index : Fin 3) (pair : Row × Row) : Short × Short :=
  if index = 2 then (![pair.1 0,pair.1 1],![pair.2 0,pair.2 1])
  else if index = 1 then (![pair.1 0,pair.2 2],![pair.2 0,pair.1 2])
  else (![pair.1 1,pair.2 2],![pair.2 1,pair.1 2])

private theorem anchored (poly : Polynomial ℤ) (support : Finset ℕ) (rows : Finset Row)
    (sub : rows ⊆ triples support) (index : Fin 3) (point : ℕ)
    (fixed : ∀ row ∈ rows, row index = point) :
    energy rows (signed poly) ≤ cnt poly support 2 := by
  apply card_le_card_of_injOn (remove index)
  · intro pair hp
    obtain ⟨both,equal⟩ := mem_filter.mp hp
    obtain ⟨left,right⟩ := mem_product.mp both
    have hl : ∀ i, pair.1 i ∈ support := Fintype.mem_piFinset.mp (sub left)
    have hr : ∀ i, pair.2 i ∈ support := Fintype.mem_piFinset.mp (sub right)
    have cancel := (fixed _ left).trans (fixed _ right).symm
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases index <;> fin_cases i <;> simp [remove,hl,hr]
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases index <;> fin_cases i <;> simp [remove,hl,hr]
    · fin_cases index <;> simp [remove,signed,Fin.sum_univ_two] at equal cancel ⊢ <;>
        rw [cancel] at equal <;> linarith only [equal]
  · intro first hf second hs eqn
    obtain ⟨lf,rf⟩ := mem_product.mp (mem_filter.mp hf).1
    obtain ⟨ls,rs⟩ := mem_product.mp (mem_filter.mp hs).1
    have left := (fixed _ lf).trans (fixed _ ls).symm
    have right := (fixed _ rf).trans (fixed _ rs).symm
    have atLeft (i : Fin 2) := congrFun (congrArg Prod.fst eqn) i
    have atRight (i : Fin 2) := congrFun (congrArg Prod.snd eqn) i
    have data := And.intro (And.intro (atLeft 0) (atLeft 1)) (And.intro (atRight 0) (atRight 1))
    fin_cases index <;> simp [remove] at data left right <;>
      apply Prod.ext <;> funext i <;> fin_cases i <;> grind

def covered (poly : Polynomial ℤ) (rows : Finset Row) (limit : ℕ) : Prop :=
  ∀ target : ℤ, ∃ points : Finset ℕ, points.card ≤ limit ∧
    ∀ row ∈ rows, signed poly row = target → ∃ index, row index ∈ points

theorem cover_bound (poly : Polynomial ℤ) (support : Finset ℕ) (rows : Finset Row)
    (sub : rows ⊆ triples support) (limit : ℕ) (small : covered poly rows limit) :
    energy rows (signed poly) ≤ 9 * limit * support.card * cnt poly support 2 := by
  choose points size cover using small
  have selectIndex (row : Row) : ∃ i : Fin 3, row ∈ rows → row i ∈ points (signed poly row) := by
    by_cases hr : row ∈ rows
    · obtain ⟨i,hi⟩ := cover _ row hr rfl
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h => (hr h).elim⟩
  choose chooseIndex hit using selectIndex
  let code (row : Row) := (chooseIndex row,row (chooseIndex row))
  let labels := (univ : Finset (Fin 3)) ×ˢ support
  have incl (row : Row) (hr : row ∈ rows) : code row ∈ labels :=
    mem_product.mpr ⟨mem_univ _,Fintype.mem_piFinset.mp (sub hr) _⟩
  have overlap (target : ℤ) :
      ((rows.filter fun row => signed poly row = target).image code).card ≤ 3*limit := by
    apply (card_le_card (t := (univ : Finset (Fin 3)) ×ˢ points target) ?_).trans
    · rw [card_product,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (size target)
    · intro label hl
      obtain ⟨row,hr,rfl⟩ := mem_image.mp hl
      rw [← (mem_filter.mp hr).2]
      exact mem_product.mpr ⟨mem_univ _,hit row (mem_filter.mp hr).1⟩
  apply (CollisionBlocks.split rows (signed poly) labels code incl (3*limit) overlap).trans
  have each (label : Fin 3 × ℕ) (_ : label ∈ labels) :
      energy (rows.filter (fun row => code row = label)) (signed poly) ≤ cnt poly support 2 := by
    apply anchored poly support _ ((filter_subset _ _).trans sub) label.1 label.2
    intro row hr
    have eqn := (mem_filter.mp hr).2
    rw [← eqn]
  apply (Nat.mul_le_mul_left _ (sum_le_sum each)).trans_eq
  simp only [labels,sum_const,smul_eq_mul,card_product,card_univ,Fintype.card_fin]
  ring

end
end SignedRowCover

namespace SignedSelection
open Finset CollisionBlocks SignedRowCover Polynomial
open scoped Classical
noncomputable section

def distinctRows (support : Finset ℕ) :=
  (triples support).filter Function.Injective

def repeated (support : Finset ℕ) :=
  (triples support).filter (fun row => ¬ Function.Injective row)

private def duplicate (data : (Fin 3 × ℕ) × ℕ) : Row :=
  fun i => if i = data.1.1 then data.2 else data.1.2

private theorem coding (support : Finset ℕ) (row : Row) (member : row ∈ repeated support) :
    ∃ label ∈ (univ : Finset (Fin 3)) ×ˢ support, ∃ point ∈ support, duplicate (label,point) = row := by
  obtain ⟨inside,collision⟩ := mem_filter.mp member
  have facts : ∀ i, row i ∈ support := Fintype.mem_piFinset.mp inside
  by_cases first : row 0 = row 1
  · refine ⟨(2,row 0),mem_product.mpr ⟨mem_univ _,facts _⟩,row 2,facts _,?_⟩
    funext i; fin_cases i <;> simp [duplicate,first]
  by_cases second : row 0 = row 2
  · refine ⟨(1,row 0),mem_product.mpr ⟨mem_univ _,facts _⟩,row 1,facts _,?_⟩
    funext i; fin_cases i <;> simp [duplicate,second]
  have third : row 1 = row 2 := by
    by_contra different
    apply collision
    intro i j equal
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨(0,row 1),mem_product.mpr ⟨mem_univ _,facts _⟩,row 0,facts _,?_⟩
  funext i; fin_cases i <;> simp [duplicate,third]

private theorem level (poly : Polynomial ℤ) (degree : 1 ≤ poly.natDegree)
    (support : Finset ℕ) (target : ℤ) :
    (support.filter fun x : ℕ => poly.eval (x:ℤ) = target).card ≤ poly.natDegree := by
  let inputs := support.filter fun x : ℕ => poly.eval (x:ℤ) = target
  let roots := inputs.image (fun x : ℕ => (x:ℤ))
  have same : roots.card = inputs.card :=
    card_image_of_injective inputs (show Function.Injective (fun x : ℕ => (x:ℤ)) from
      fun _ _ h => Int.ofNat_inj.mp h)
  by_contra! large
  have eqn : poly = C target := Polynomial.eq_of_natDegree_lt_card_of_eval_eq' poly (C target) roots
    (by
      intro point member
      obtain ⟨num,hn,rfl⟩ := mem_image.mp member
      rw [eval_C]
      exact (mem_filter.mp hn).2) (by simpa [same] using large)
  simp [eqn] at degree

theorem repeated_energy (poly : Polynomial ℤ) (degree : 1 ≤ poly.natDegree)
    (support : Finset ℕ) :
    energy (repeated support) (signed poly) ≤ 9 * poly.natDegree * support.card^3 := by
  let labels := (univ : Finset (Fin 3)) ×ˢ support
  let rows := repeated support
  have few : rows.card ≤ 3 * support.card^2 := by
    have subset : rows ⊆ (labels ×ˢ support).image duplicate := by
      intro row hr
      obtain ⟨label,hl,point,hp,eqn⟩ := coding support row hr
      exact mem_image.mpr ⟨(label,point),mem_product.mpr ⟨hl,hp⟩,eqn⟩
    apply ((card_le_card subset).trans card_image_le).trans_eq
    simp [labels]; ring
  have each (target : ℤ) :
      (rows.filter fun row => signed poly row = target).card ≤ 3*support.card*poly.natDegree := by
    let required (label : Fin 3 × ℕ) := if label.1 = 2 then 2*poly.eval (label.2:ℤ)-target else target
    let options (label : Fin 3 × ℕ) := support.filter fun x : ℕ => poly.eval (x:ℤ) = required label
    let permitted := labels.biUnion fun label => (options label).image (fun point => duplicate (label,point))
    have sub : (rows.filter fun row => signed poly row = target) ⊆ permitted := by
      intro row hr
      obtain ⟨member,eqn⟩ := mem_filter.mp hr
      obtain ⟨⟨index,num⟩,hl,point,hp,rfl⟩ := coding support row member
      refine mem_biUnion.mpr ⟨(index,num),hl,mem_image.mpr ⟨point,mem_filter.mpr ⟨hp,?_⟩,rfl⟩⟩
      fin_cases index <;> simp [signed,duplicate,required] at eqn ⊢ <;> linarith
    apply ((card_le_card sub).trans card_biUnion_le).trans
    apply (sum_le_sum (fun label _ => card_image_le.trans
      (level poly degree support (required label)))).trans_eq
    simp [labels]
  unfold energy
  rw [card_eq_sum_card_fiberwise (t := rows) (f := Prod.fst)
    (fun pair hp => (mem_product.mp (mem_filter.mp hp).1).1)]
  have per (left : Row) (_ : left ∈ rows) :
      (((rows ×ˢ rows).filter fun pair => signed poly pair.1 = signed poly pair.2).filter
        (fun pair => pair.1 = left)).card ≤ 3*support.card*poly.natDegree := by
    apply le_trans _ (each (signed poly left))
    apply card_le_card_of_injOn Prod.snd
    · intro pair hp
      obtain ⟨both,equal⟩ := mem_filter.mp hp
      obtain ⟨inside,matchSum⟩ := mem_filter.mp both
      exact mem_filter.mpr ⟨(mem_product.mp inside).2,matchSum.symm.trans (congrArg _ equal)⟩
    · intro first hf second hs eqn
      exact Prod.ext ((mem_filter.mp hf).2.trans (mem_filter.mp hs).2.symm) eqn
  apply (sum_le_sum per).trans
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ few).trans_eq (by ring)

theorem signed_subset (poly : Polynomial ℤ) (degree : 1 ≤ poly.natDegree)
    (support : Finset ℕ) (rows : Finset Row) (sub : rows ⊆ triples support) (limit : ℕ)
    (small : covered poly (rows.filter Function.Injective) limit) :
    energy rows (signed poly) ≤ 18 * limit * support.card * cnt poly support 2 +
      18 * poly.natDegree * support.card^3 := by
  let key (row : Row) := decide (Function.Injective row)
  have overlap (target : ℤ) :
      ((rows.filter fun row => signed poly row = target).image key).card ≤ 2 :=
    (card_le_univ _).trans_eq (by simp)
  have combined := CollisionBlocks.split rows (signed poly) univ key
    (fun _ _ => mem_univ _) 2 overlap
  have clean := cover_bound poly support _ ((filter_subset _ _).trans sub) limit small
  have rest : energy (rows.filter (fun r => ¬ Function.Injective r)) (signed poly) ≤
      9 * poly.natDegree * support.card^3 := by
    apply le_trans _ (repeated_energy poly degree support)
    apply card_le_card
    have incl : rows.filter (fun r => ¬ Function.Injective r) ⊆ repeated support :=
      fun r hr => mem_filter.mpr ⟨sub (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
    intro p hp
    obtain ⟨inside,eqn⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_product.mp inside
    exact mem_filter.mpr ⟨mem_product.mpr ⟨incl l,incl r⟩,eqn⟩
  apply combined.trans
  simp only [Fintype.sum_bool,key,decide_eq_true_eq,decide_eq_false_iff_not]
  linarith only [clean,rest]

theorem selection_bound (poly : Polynomial ℤ) (degree : 1 ≤ poly.natDegree)
    (support : Finset ℕ) (limit : ℕ)
    (small : covered poly (distinctRows support) limit) :
    cnt poly support 3 ≤ 18 * limit * support.card * cnt poly support 2 +
      18 * poly.natDegree * support.card^3 :=
  (signed_bound poly support).trans
    (signed_subset poly degree support (triples support) (by exact fun _ h => h) limit small)

end
end SignedSelection

namespace MatchingReduction
open Finset CollisionBlocks SignedRowCover SignedSelection
open scoped Classical
noncomputable section

def apart (rows : Finset Row) : Prop :=
  ∀ first ∈ rows, ∀ second ∈ rows, first ≠ second → ∀ i j, first i ≠ second j

def bounded (poly : Polynomial ℤ) (source : Finset ℕ) (limit : ℕ) : Prop :=
  ∀ target : ℤ, ∀ rows ⊆ distinctRows source,
    (∀ row ∈ rows, signed poly row = target) → apart rows → rows.card ≤ limit

def boundedOff (poly : Polynomial ℤ) (source : Finset ℕ) (limit : ℕ) (T : Set ℤ) : Prop :=
  ∀ target : ℤ, target ∉ T → ∀ rows ⊆ distinctRows source,
    (∀ row ∈ rows, signed poly row = target) → apart rows → rows.card ≤ limit

theorem cover_off (poly : Polynomial ℤ) (source : Finset ℕ) (test : Finset Row)
    (sub : test ⊆ distinctRows source) (T : Set ℤ)
    (off : ∀ row ∈ test, signed poly row ∉ T)
    (limit : ℕ) (bound : boundedOff poly source limit T) :
    covered poly test (3*limit) := by
  intro target
  by_cases hit : target ∈ T
  · exact ⟨∅,by simp,fun row hr he => (off row hr (he.symm ▸ hit)).elim⟩
  let family := test.filter fun row => signed poly row = target
  let choices := family.powerset.filter apart
  have exists_choice : choices.Nonempty := ⟨∅,by simp [choices,apart]⟩
  obtain ⟨pack,member,largest⟩ := exists_max_image choices Finset.card exists_choice
  obtain ⟨valid,separated⟩ := mem_filter.mp member
  have subset := mem_powerset.mp valid
  have in_source : pack ⊆ distinctRows source := subset.trans ((filter_subset _ _).trans sub)
  have size := bound target hit pack in_source (fun row hr => (mem_filter.mp (subset hr)).2) separated
  let vertices := pack.biUnion fun row => univ.image row
  refine ⟨vertices,?_,?_⟩
  · apply card_biUnion_le.trans
    have each (row : Row) (_ : row ∈ pack) : (univ.image row).card ≤ 3 :=
      card_image_le.trans_eq (by simp)
    apply (sum_le_sum each).trans
    rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ size
  · intro row hr eqn
    by_contra! missing
    have avoid (other : Row) (ho : other ∈ pack) (i j : Fin 3) : row i ≠ other j := by
      intro matchPoint
      exact missing i (mem_biUnion.mpr ⟨other,ho,mem_image.mpr ⟨j,mem_univ _,matchPoint.symm⟩⟩)
    have newRow : row ∉ pack := fun old => avoid row old 0 0 rfl
    have extend : insert row pack ∈ choices := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset (mem_filter.mpr ⟨hr,eqn⟩) subset),?_⟩
      intro first hf second hs diff i j
      rcases mem_insert.mp hf with freshFirst|oldFirst <;>
        rcases mem_insert.mp hs with freshSecond|oldSecond
      · exact (diff (freshFirst.trans freshSecond.symm)).elim
      · rw [freshFirst]
        exact avoid _ oldSecond i j
      · rw [freshSecond]
        exact (avoid _ oldFirst j i).symm
      · exact separated _ oldFirst _ oldSecond diff i j
    have impossible := largest (insert row pack) extend
    rw [card_insert_of_notMem newRow] at impossible
    omega

theorem cover_of_matching (poly : Polynomial ℤ) (source support : Finset ℕ)
    (inside : support ⊆ source) (limit : ℕ) (bound : bounded poly source limit) :
    covered poly (distinctRows support) (3*limit) := by
  refine cover_off poly source (distinctRows support) ?_ ∅ (by simp) limit (fun t _ => bound t)
  intro row hr
  obtain ⟨points,inj⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
    inside (Fintype.mem_piFinset.mp points i),inj⟩

theorem hereditary_finite (poly : Polynomial ℤ) (degree : 1 ≤ poly.natDegree)
    (source support : Finset ℕ) (inside : support ⊆ source)
    (limit : ℕ) (bound : bounded poly source limit) :
    cnt poly support 3 ≤ 54 * limit * support.card * cnt poly support 2 +
      18 * poly.natDegree * support.card^3 := by
  apply (selection_bound poly degree support (3*limit)
    (cover_of_matching poly source support inside limit bound)).trans_eq
  ring

end
end MatchingReduction

namespace MatchingExtraction
open Finset CollisionBlocks SignedRowCover SignedSelection MatchingReduction
open scoped Classical
noncomputable section

abbrev Test := Polynomial ℤ × ℤ

def rowsAt (source : Finset ℕ) (test : Test) :=
  (distinctRows source).filter fun row => signed test.1 row = test.2

def used (pack : Finset Row) := pack.biUnion fun row => univ.image row

private theorem used_inside (source : Finset ℕ) (pack : Finset Row)
    (sub : pack ⊆ distinctRows source) : used pack ⊆ source := by
  intro point hp
  obtain ⟨row,hr,member⟩ := mem_biUnion.mp hp
  obtain ⟨index,_,rfl⟩ := mem_image.mp member
  exact Fintype.mem_piFinset.mp (mem_filter.mp (sub hr)).1 index

theorem used_card (source : Finset ℕ) (pack : Finset Row)
    (sub : pack ⊆ distinctRows source) (distinct : apart pack) :
    (used pack).card = 3*pack.card := by
  have disjoint : (pack : Set Row).PairwiseDisjoint (fun row => univ.image row) := by
    intro first hf second hs ne
    apply disjoint_left.mpr
    intro point left right
    obtain ⟨i,_,rfl⟩ := mem_image.mp left
    obtain ⟨j,_,equal⟩ := mem_image.mp right
    exact distinct first hf second hs ne i j equal.symm
  unfold used
  rw [card_biUnion disjoint]
  calc
    _ = ∑ _row ∈ pack, 3 := by
      apply sum_congr rfl
      intro row hr
      rw [card_image_of_injective _ (mem_filter.mp (sub hr)).2]
      simp
    _ = _ := by simp [mul_comm]

def witnesses (source : Finset ℕ) (test : Test) (count : ℕ) :=
  ((rowsAt source test).powersetCard count).filter apart

def bad (source : Finset ℕ) (sample count : ℕ) (test : Test) :=
  (witnesses source test count).biUnion fun pack =>
    (source.powersetCard sample).filter (used pack ⊆ ·)

theorem bad_count (source : Finset ℕ) (sample count : ℕ) (test : Test) :
    (bad source sample count test).card ≤ (rowsAt source test).card.choose count *
      (source.card-3*count).choose (sample-3*count) := by
  let ways := (source.card-3*count).choose (sample-3*count)
  have per (pack) (hp : pack ∈ witnesses source test count) :
      ((source.powersetCard sample).filter (used pack ⊆ ·)).card ≤ ways := by
    obtain ⟨chosen,disjoint⟩ := mem_filter.mp hp
    obtain ⟨subset,size⟩ := mem_powersetCard.mp chosen
    have sub : pack ⊆ distinctRows source := subset.trans (filter_subset _ _)
    have length := used_card source pack sub disjoint
    rw [size] at length
    by_cases fits : (used pack).card ≤ sample
    · rw [card_filter_powersetCard_subset _ _ _ (used_inside source pack sub) fits,length]
    · have empty : (source.powersetCard sample).filter (used pack ⊆ ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro subset member
        obtain ⟨sampled,includes⟩ := mem_filter.mp member
        exact fits ((card_le_card includes).trans_eq (mem_powersetCard.mp sampled).2)
      rw [empty,card_empty]
      exact Nat.zero_le _
  apply (card_biUnion_le.trans (sum_le_sum per)).trans
  rw [sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  exact (card_filter_le ..).trans_eq (card_powersetCard ..)

theorem extract (source : Finset ℕ) (polys : Finset (Polynomial ℤ)) (tests : Finset Test)
    (sample count : ℕ) (positive : 0 < count)
    (listed : ∀ poly ∈ polys, ∀ row ∈ distinctRows source, (poly,signed poly row) ∈ tests)
    (budget : (∑ test ∈ tests, (rowsAt source test).card.choose count *
      (source.card-3*count).choose (sample-3*count)) < source.card.choose sample) :
    ∃ selected ⊆ source, selected.card = sample ∧
      ∀ poly ∈ polys, bounded poly selected (count-1) := by
  let failed := tests.biUnion (bad source sample count)
  have fewer : failed.card < (source.powersetCard sample).card := by
    rw [card_powersetCard]
    exact lt_of_le_of_lt (card_biUnion_le.trans
      (sum_le_sum fun test _ => bad_count source sample count test)) budget
  obtain ⟨selected,member,outside⟩ := exists_mem_notMem_of_card_lt_card fewer
  obtain ⟨inside,length⟩ := mem_powersetCard.mp member
  refine ⟨selected,inside,length,?_⟩
  intro poly hp target rows subset fixed separate
  by_contra! many
  obtain ⟨pack,included,size⟩ := exists_subset_card_eq (show count ≤ rows.card by omega)
  have parent : pack ⊆ distinctRows source := by
    intro row hr
    obtain ⟨values,injective⟩ := mem_filter.mp (subset (included hr))
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      inside (Fintype.mem_piFinset.mp values i),injective⟩
  obtain ⟨row,hr⟩ := card_pos.mp (show 0 < pack.card by omega)
  have in_tests := listed poly hp row (parent hr)
  rw [fixed row (included hr)] at in_tests
  have witness : pack ∈ witnesses source (poly,target) count := by
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨?_,size⟩,?_⟩
    · intro other ho
      exact mem_filter.mpr ⟨parent ho,fixed _ (included ho)⟩
    · exact fun first hf second hs => separate first (included hf) second (included hs)
  exact outside (mem_biUnion.mpr ⟨(poly,target),in_tests,mem_biUnion.mpr ⟨pack,witness,
    mem_filter.mpr ⟨member,used_inside selected pack (included.trans subset)⟩⟩⟩)

end
end MatchingExtraction
