module

public import SFLean.W.RESID415S.Cone
public import SFLean.W.SDX025.KernelPairing

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID415S
open SFLean.Full.Contrib.RESID415S
open SFLean.Full.W.SDX025

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

lemma columnCoefficient_memLp {K : X → X → ℂ}
    (hK : MemLp (Function.uncurry K) 2 (μ.prod μ)) (g : Lp ℂ 2 μ) :
    MemLp (columnCoefficient μ K g) 2 μ := by
  apply ((kernelSection_norm_memLp (k := fun x y => K y x) (kernel_swap_memLp hK)).const_mul ‖g‖).mono'
    (columnCoefficient_measurable hK g)
  filter_upwards [columnCoefficient_eq_inner hK g] with y hy
  rw [hy]
  simpa only [Real.norm_eq_abs, abs_mul, abs_norm] using norm_inner_le_norm g
    (kernelSection μ (fun x y => K y x) y)

lemma column_pair_integral {K : X → X → ℂ}
    (hK : MemLp (Function.uncurry K) 2 (μ.prod μ)) (g w : Lp ℂ 2 μ) :
    (∫ Z : X × X, star (g Z.1) * K Z.1 Z.2 * w Z.2 ∂μ.prod μ) =
      ∫ y, columnCoefficient μ K g y * w y ∂μ := by
  have hi : Integrable (fun Z : X × X => star (g Z.1) * K Z.1 Z.2 * w Z.2)
      (μ.prod μ) := by
    simpa only [starRingEnd_apply] using kernel_triple_integrable hK w g
  rw [integral_prod_symm _ hi]
  simp only [columnCoefficient, integral_mul_const, starRingEnd_apply]

/-- Positivity of every positive L2 pairing forces order of an L2 kernel.
The countable dense subset is used before discarding the exceptional row set. -/
theorem kernel_nonnegative_of_pairings [SecondCountableTopology (Lp ℂ 2 μ)]
    {K : X → X → ℂ} (hm : Measurable (Function.uncurry K))
    (hK : MemLp (Function.uncurry K) 2 (μ.prod μ))
    (hp : ∀ g w : Lp ℂ 2 μ,
      (∀ᵐ x ∂μ, Nonnegative (g x)) → (∀ᵐ x ∂μ, Nonnegative (w x)) →
      Nonnegative (∫ Z : X × X, star (g Z.1) * K Z.1 Z.2 * w Z.2 ∂μ.prod μ)) :
    ∀ᵐ Z ∂μ.prod μ, Nonnegative (K Z.1 Z.2) := by
  let C : Set (Lp ℂ 2 μ) := {g | ∀ᵐ x ∂μ, Nonnegative (g x)}
  have hc (g : Lp ℂ 2 μ) (hg : g ∈ C) :
      ∀ᵐ y ∂μ, Nonnegative (columnCoefficient μ K g y) := by
    let q := columnCoefficient_memLp hK g
    have hq : ∀ᵐ y ∂μ, Nonnegative (q.toLp (columnCoefficient μ K g) y) := by
      apply nonnegative_of_inner_tests
      intro w hw
      have hp' := hp g w hg hw
      rw [column_pair_integral hK g w] at hp'
      rw [L2.inner_def]
      convert hp' using 1
      apply integral_congr_ae
      filter_upwards [q.coeFn_toLp, hw] with y hy hwy
      have hs : star (w y) = w y := by
        apply Complex.ext <;> simp [hwy.1]
      simp only [RCLike.inner_apply, ← Complex.star_def, hs, hy, mul_comm]
    filter_upwards [hq, q.coeFn_toLp] with y hy hye
    rwa [hye] at hy
  obtain ⟨D, hDc, hDC, hCD⟩ := TopologicalSpace.exists_countable_dense_subset C
  have hrows : ∀ᵐ y ∂μ, ∀ g ∈ D,
      Nonnegative (inner ℂ g (kernelSection μ (fun x y => K y x) y)) := by
    apply (ae_ball_iff hDc).mpr
    intro g hg
    filter_upwards [hc g (hDC hg), columnCoefficient_eq_inner hK g] with y hy he
    rwa [he] at hy
  have hall : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, Nonnegative (K x y) := by
    filter_upwards [hrows, kernel_slices_memLp (k := fun x y => K y x) (kernel_swap_memLp hK)] with y hy hrow
    have hpos : ∀ g ∈ C,
        Nonnegative (inner ℂ g (kernelSection μ (fun x y => K y x) y)) := by
      have hclosed : IsClosed {g : Lp ℂ 2 μ |
          Nonnegative (inner ℂ g (kernelSection μ (fun x y => K y x) y))} :=
        nonnegative_closed.preimage (continuous_id.inner continuous_const)
      exact fun g hg => (closure_minimal hy hclosed) (hCD hg)
    have hsection := nonnegative_of_inner_tests
      (kernelSection μ (fun x y => K y x) y) hpos
    filter_upwards [hsection, kernelSection_coe (k := fun x y => K y x) hrow] with x hx he
    rwa [he] at hx
  have hmeas : MeasurableSet {Z : X × X | Nonnegative (K Z.2 Z.1)} :=
    nonnegative_closed.measurableSet.preimage (hm.comp measurable_swap)
  have hprod := (Measure.ae_prod_iff_ae_ae hmeas).mpr hall
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod

end SFLean.Full.W.RESID415S
