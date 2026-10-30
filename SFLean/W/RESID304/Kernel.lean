module

public import SFLean.W.RESID304.KernelSymmetry
public import SFLean.W.CCAL67.Kernel

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID304
open SFLean.Full.Contrib SFLean.Full.Thermal.Energy
open CFD23

theorem containerKernel_measurable (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) (t : ℝ) :
    Measurable (Function.uncurry ((containerFieldKernel q).labelled r j W t)) := by
  change Measurable (fun z : Config j × Config j =>
    (containerFieldKernel q).labelled r j W t z.1 z.2)
  by_cases ht : 0 < t
  · obtain ⟨M, _, hM⟩ := hW.2
    have hm := CCAL67.measurable_euclideanKernel_real (Direction j) (fun _ => 1)
      (CFD23.coordinateDomain q r j) (CFD23.coordinateDomain_open q hp r j)
      (CFD23.coordinateField j W) (CFD23.coordinateField_measurable j W hW)
      ((j : ℝ)*M) (CFD23.coordinateField_bound j W M hM) ⟨t, ht⟩
    have he : Measurable (fun z : Config j × Config j =>
        (DEDUP01.configAmbient j z.1, DEDUP01.configAmbient j z.2)) := by fun_prop
    convert hm.comp he using 1
    funext z
    exact CFD23.containerFieldKernel_eq q r j W t ht z.1 z.2
  · simpa only [Function.uncurry, containerFieldKernel, ht, ↓reduceDIte] using
      (measurable_const : Measurable (fun _ : Config j × Config j => (0 : ℝ)))

theorem containerKernel_symmetric (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) (t : ℝ)
    (X Y : Config j) :
    (containerFieldKernel q).labelled r j W t X Y =
      (containerFieldKernel q).labelled r j W t Y X := by
  by_cases ht : 0 < t
  · obtain ⟨M, _, hM⟩ := hW.2
    rw [CFD23.containerFieldKernel_eq q r j W t ht,
      CFD23.containerFieldKernel_eq q r j W t ht]
    exact congrArg Complex.re (kernel_symmetric _ (CFD23.coordinateDomain_open q hp r j)
      _ (CFD23.coordinateField_measurable j W hW) ((j : ℝ)*M)
      (CFD23.coordinateField_bound j W M hM) ⟨t, ht⟩
      (DEDUP01.configAmbient j X) (DEDUP01.configAmbient j Y))
  · simp [containerFieldKernel, ht]

set_option maxHeartbeats 800000 in
theorem containerKernel_permute (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) (t : ℝ)
    (π : Equiv.Perm (Fin j)) (X Y : Config j) :
    (containerFieldKernel q).labelled r j W t (THW079.permuteConfig π X)
      (THW079.permuteConfig π Y) = (containerFieldKernel q).labelled r j W t X Y := by
  by_cases ht : 0 < t
  · obtain ⟨M, _, hM⟩ := hW.2
    let e : Equiv.Perm (Direction j) := π.prodCongr (Equiv.refl (Fin 3))
    have hdom (Z : BHYP.Euclidean (Direction j)) :
        flatPerm e Z ∈ CFD23.coordinateDomain q r j ↔ Z ∈ CFD23.coordinateDomain q r j := by
      change THW079.permuteConfig π ((DEDUP01.configAmbient j).symm Z) ∈
        allowed (CFD.energy q).geometry r j univ ↔
        (DEDUP01.configAmbient j).symm Z ∈ allowed (CFD.energy q).geometry r j univ
      constructor
      · intro h
        have hh := THW039.allowed_permute π.symm h
        have he : THW039.permuteConfig π.symm
            (THW079.permuteConfig π ((DEDUP01.configAmbient j).symm Z)) =
              (DEDUP01.configAmbient j).symm Z := by
          ext i c
          exact congrArg (fun k => Z (k,c)) (π.apply_symm_apply i)
        exact he ▸ hh
      · exact THW039.allowed_permute π
    have hfield (Z : BHYP.Euclidean (Direction j)) :
        CFD23.coordinateField j W (flatPerm e Z) = CFD23.coordinateField j W Z := by
      apply congrArg Neg.neg
      exact Equiv.sum_comp π (fun i => W ((DEDUP01.configAmbient j).symm Z i))
    rw [CFD23.containerFieldKernel_eq q r j W t ht,
      CFD23.containerFieldKernel_eq q r j W t ht]
    exact congrArg Complex.re (kernel_permute e _ (CFD23.coordinateDomain_open q hp r j)
      hdom _ (CFD23.coordinateField_measurable j W hW) hfield ((j : ℝ)*M)
      (CFD23.coordinateField_bound j W M hM) ⟨t, ht⟩
      (DEDUP01.configAmbient j X) (DEDUP01.configAmbient j Y))
  · simp [containerFieldKernel, ht]

end SFLean.Full.W.RESID304
