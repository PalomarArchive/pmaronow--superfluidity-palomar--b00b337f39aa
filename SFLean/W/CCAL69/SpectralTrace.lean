module

public import SFLean.Full.Contrib.CCAL69.TraceData

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL69
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.CCAL69

/-- The proved positive-time trace identity also permits exceptional rows. -/
theorem kernelTrace_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : Submodule ℂ (Lp ℂ 2 μ)) (e : HilbertBasis ℕ ℂ S)
    (r : X → Lp ℂ 2 μ) (w : ℕ → ℂ)
    (hm : ∀ᵐ x ∂μ, r x ∈ S)
    (hc : ∀ k, ∀ᵐ x ∂μ,
      inner ℂ (r x) (e k : Lp ℂ 2 μ) = w k * (e k : Lp ℂ 2 μ) x) :
    (∫⁻ x, ENNReal.ofReal (‖r x‖ ^ 2) ∂μ) =
      ∑' k, ENNReal.ofReal (‖w k‖ ^ 2) := by
  let z : X → Lp ℂ 2 μ := fun x => if r x ∈ S then r x else 0
  have hz (x : X) : z x ∈ S := by
    dsimp only [z]
    split_ifs with hx
    · exact hx
    · exact S.zero_mem
  have hze : ∀ᵐ x ∂μ, z x = r x := hm.mono fun x hx => ite_eq_left hx
  have h := SFLean.Full.Contrib.CC01.HalfTrace.kernelTrace (μ := μ) S e
    (fun x y => z x y) w (fun x => Lp.memLp (z x))
    (fun x => by simpa only [Lp.toLp_coeFn] using hz x) (fun k => by
      filter_upwards [hze, hc k] with x hx hk
      simpa only [Lp.toLp_coeFn, hx] using hk)
  calc
    _ = ∫⁻ x, ENNReal.ofReal (‖z x‖ ^ 2) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hze] with x hx
      rw [hx]
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖z x y‖ ^ 2) ∂μ ∂μ := by
      apply lintegral_congr
      intro x
      rw [SFLean.Full.Contrib.CC01.HalfTrace.integral_sq_norm _ (Lp.memLp (z x)),
        Lp.toLp_coeFn]
    _ = _ := h

theorem heatWeight_eq_half_square (T E : ℝ) (_hT : 0 < T) :
    heatWeight T (E : EReal) =
      ENNReal.ofReal (‖(Real.exp (-(T⁻¹/2)*E) : ℂ)‖ ^ 2) := by
  simp only [heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte,
    EReal.toReal_coe, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rw [pow_two, ← Real.exp_add]
  congr 2
  rw [div_eq_mul_inv]
  ring

theorem distinguishedPartition_eq_half_weights (p : Parameters) (hp : parametersValid p)
    (n : ℕ) (W : Point → ℝ) (E : ℕ → ℝ) (v : ℕ → Jet p.geometry (n+1))
    (hd : oldSpectralData p n W E v) :
    distinguishedPartition p (n+1) W =
      ∑' k, ENNReal.ofReal (‖(Real.exp (-(p.T⁻¹/2)*E k) : ℂ)‖ ^ 2) := by
  rw [distinguishedPartition, ite_eq_right (by omega)]
  apply tsum_congr
  intro k
  change heatWeight p.T
    (minmaxOn (distinguishedDomain p.geometry (radius p) n) (fieldEnergy W) k) = _
  rw [hd.2.1 k]
  exact heatWeight_eq_half_square p.T (E k) hp.2.2.2.1

theorem projected_trace_eq_partition (p : Parameters) (hp : parametersValid p)
    (h : HeatKernelData p.geometry) (n : ℕ) (W : Point → ℝ)
    (E : ℕ → ℝ) (v : ℕ → Jet p.geometry (n+1))
    (hd : oldSpectralData p n W E v)
    (hm : ∀ᵐ X ∂configLaw p.geometry (n+1),
      projectedRow p h n W X ∈ oldCarrier p.geometry (radius p) n)
    (hc : ∀ k, ∀ᵐ X ∂configLaw p.geometry (n+1),
      inner ℂ (projectedRow p h n W X) (v k).1 =
        (Real.exp (-(p.T⁻¹/2)*E k) : ℂ) * (v k).1 X) :
    (∫⁻ X, ENNReal.ofReal (‖projectedRow p h n W X‖ ^ 2)
      ∂configLaw p.geometry (n+1)) = distinguishedPartition p (n+1) W := by
  let _ := SFLean.Full.W.THW079.configLaw_sigmaFinite p.geometry (n+1)
  let : CompleteSpace (oldCarrier p.geometry (radius p) n) := by
    dsimp only [oldCarrier]
    exact isClosed_closure.completeSpace_coe
  obtain ⟨e, he⟩ := SFLean.Full.Contrib.CC01.HalfTrace.carrier_basis
    (oldCarrier p.geometry (radius p) n) (fun k => (v k).1) hd.2.2.1 hd.2.2.2.1
  rw [distinguishedPartition_eq_half_weights p hp n W E v hd]
  exact kernelTrace_ae (configLaw p.geometry (n+1))
    (oldCarrier p.geometry (radius p) n) e (projectedRow p h n W)
    (fun k => (Real.exp (-(p.T⁻¹/2)*E k) : ℂ)) hm
    (fun k => by simpa only [he] using hc k)

end SFLean.Full.W.CCAL69
