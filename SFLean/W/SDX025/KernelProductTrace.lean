module

public import SFLean.W.SDX025.KernelPairing

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate BigOperators Topology

namespace SFLean.Full.W.SDX025

variable {Y : Type*} [MeasurableSpace Y]

theorem KernelProductTraceStatement_holds (μ : Measure Y) :
    SFLean.Full.Thermal.Sandwich.KernelProductTraceStatement μ := by
  classical
  intro hμ I hI a A B kA kB hkA hkB hA hB
  have : SFinite μ := hμ
  let u : Y → Lp ℂ 2 μ := kernelSection μ (fun x y => conj (kB x y))
  let v : Y → Lp ℂ 2 μ := kernelSection μ (fun x y => kA y x)
  let F : I → Y → ℂ := fun i y => columnCoefficient μ kA (a i) y * B (a i) y
  have hint := kernel_product_integrable hkA hkB
  have hi (i : I) : Integrable (F i) μ ∧
      inner ℂ (a i) ((A * B) (a i)) = ∫ y, F i y ∂μ :=
    kernel_column_pairing hkA A hA (B (a i)) (a i)
  have hcoeff : ∀ᵐ y ∂μ, ∀ i, F i y = inner ℂ (u y) (a i) * inner ℂ (a i) (v y) := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [columnCoefficient_eq_inner hkA (a i), hB (a i),
      kernel_slices_memLp hkB] with y ha hb hy
    dsimp only [F, u, v]
    rw [ha, hb.2, kernel_row_inner hy]
    exact mul_comm _ _
  have hu : MemLp (fun y => ‖u y‖) 2 μ :=
    kernelSection_norm_memLp (k := fun x y => conj (kB x y)) hkB.star
  have hv : MemLp (fun y => ‖v y‖) 2 μ :=
    kernelSection_norm_memLp (k := fun x y => kA y x) (kernel_swap_memLp hkA)
  have hbound : Integrable (fun y => (‖u y‖ ^ 2 + ‖v y‖ ^ 2) / 2) μ :=
    (hu.integrable_sq.add hv.integrable_sq).div_const 2
  have hsum := tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter (Finset I)))
    (F := fun s y => ∑ i ∈ s, F i y) (f := fun y => inner ℂ (u y) (v y))
    (fun y => (‖u y‖ ^ 2 + ‖v y‖ ^ 2) / 2)
    (Eventually.of_forall fun s => (integrable_finsetSum s (fun i _ => (hi i).1)).1)
    (Eventually.of_forall fun s => hcoeff.mono fun y hy => by
      simp_rw [hy]
      exact basis_sum_bound a (u y) (v y) s)
    hbound
    (hcoeff.mono fun y hy => by
      simpa only [HasSum, SummationFilter.unconditional_filter, hy] using
        a.hasSum_inner_mul_inner (u y) (v y))
  have hs : HasSum (fun i => inner ℂ (a i) ((A * B) (a i)))
      (∫ y, inner ℂ (u y) (v y) ∂μ) := by
    unfold HasSum
    change Tendsto (fun s : Finset I => ∑ i ∈ s, inner ℂ (a i) ((A * B) (a i)))
      atTop (𝓝 (∫ y, inner ℂ (u y) (v y) ∂μ))
    convert hsum using 1
    ext s
    rw [integral_finsetSum s (fun i _ => (hi i).1)]
    exact Finset.sum_congr rfl (fun i _ => (hi i).2)
  have hkernel : (∫ y, inner ℂ (u y) (v y) ∂μ) =
      ∫ xy : Y × Y, kA xy.2 xy.1 * kB xy.1 xy.2 ∂μ.prod μ := by
    rw [integral_prod _ hint]
    apply integral_congr_ae
    filter_upwards [kernel_slices_memLp hkB,
      kernel_slices_memLp (k := fun x y => kA y x) (kernel_swap_memLp hkA)]
      with y hb ha
    dsimp only [u, v]
    rw [kernel_row_inner hb]
    apply integral_congr_ae
    filter_upwards [kernelSection_coe (k := fun x y => kA y x) ha] with x hx
    simp only [hx, mul_comm]
  rw [hkernel] at hs
  have hr := hs.mapL Complex.reCLM
  exact ⟨hint, hr.summable, hr.tsum_eq⟩

end SFLean.Full.W.SDX025
