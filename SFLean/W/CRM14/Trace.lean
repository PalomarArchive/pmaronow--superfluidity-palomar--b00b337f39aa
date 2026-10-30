module

public import SFLean.W.CRM14.Carrier
public import SFLean.Full.Contrib.CRM14.HeatAction

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CRM14
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CRM

theorem heatWeight_half_square (T : ℝ) (_hT : 0 < T) (E : ℝ) :
    heatWeight T (E : EReal) =
      ENNReal.ofReal (‖(Real.exp (-(T⁻¹/2) * E) : ℂ)‖ ^ 2) := by
  simp only [heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [pow_two, ← Real.exp_add]
  congr 2
  rw [div_eq_mul_inv]
  ring

theorem oldRow_coefficient_of_heatAction
    (hAction : SFLean.Full.Contrib.CRM14.DistinguishedHeatActionStatement)
    (hf : LabelledFKStatement) (hb : NativeKernelBoundsStatement)
    (hfk : SFLean.Full.Contrib.BHYP.FeynmanKacStatement)
    (q : SFLean.Full.Contrib.SUPC.Job) (hq : parametersValid (energyParameters q))
    (n : ℕ) (E : ℕ → ℝ) (v : ℕ → Jet (energyParameters q).geometry (n+1))
    (hv : DistinguishedBasis (energyParameters q) n E v) (t : ℝ) (ht : 0 < t) (k : ℕ) :
    ∀ᵐ X ∂configLaw (energyParameters q).geometry (n+1),
      inner ℂ (oldRow hb (coordinates (SFLean.Full.Contrib.SUPC.region q)) hq.1
        (radius (energyParameters q)) n t (div_pos hq.2.2.1 hq.2.2.2.2) ht X) (v k).1 =
          (Real.exp (-t * E k) : ℂ) * (v k).1 X := by
  unfold parametersValid at hq
  filter_upwards [hAction hf hb hfk q hq n E v hv t ht k] with X hX
  rw [L2.inner_def]
  calc
    _ = ∫ Y, (oldKernel (coordinates (SFLean.Full.Contrib.SUPC.region q))
        (radius (energyParameters q)) n t X Y : ℂ) * (v k).1 Y
        ∂configLaw (energyParameters q).geometry (n+1) := by
      apply integral_congr_ae
      filter_upwards [oldRow_ae hb (coordinates (SFLean.Full.Contrib.SUPC.region q)) hq.1
        (radius (energyParameters q)) n t (div_pos hq.2.2.1 hq.2.2.2.2) ht X] with Y hY
      simp only [hY, RCLike.inner_apply, starRingEnd_apply]
      rw [show star (oldKernel (coordinates (SFLean.Full.Contrib.SUPC.region q))
        (radius (energyParameters q)) n t X Y : ℂ) =
          (oldKernel (coordinates (SFLean.Full.Contrib.SUPC.region q))
            (radius (energyParameters q)) n t X Y : ℂ) from Complex.conj_ofReal _]
      exact mul_comm _ _
    _ = _ := hX

theorem DistinguishedTraceStatement_of_heatAction
    (hAction : SFLean.Full.Contrib.CRM14.DistinguishedHeatActionStatement) :
    SFLean.Full.Contrib.CRM.DistinguishedTraceStatement := by
  intro hf hb _hconfig hfk hmin q hq n E v hv
  let U := coordinates (SFLean.Full.Contrib.SUPC.region q)
  let p := energyParameters q
  have hU : geometryValid (.container U) := hq.1
  have hr : 0 < radius p := div_pos hq.2.2.1 hq.2.2.2.2
  have hT : 0 < p.T := hq.2.2.2.1
  let t := p.T⁻¹/2
  have ht : 0 < t := half_pos (inv_pos.mpr hT)
  let S := (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let := SFLean.Full.W.THW018.pointLaw_sigmaFinite (.container U)
  let : SigmaFinite (configLaw (.container U) (n+1)) := by unfold configLaw; infer_instance
  obtain ⟨e, he⟩ := SFLean.Full.Contrib.CC01.HalfTrace.carrier_basis
    S (fun k => (v k).1) hv.2.2.1 rfl
  have hS (X : Config (n+1)) : oldRow hb U hU (radius p) n t hr ht X ∈ S := by
    have h := oldRow_mem_carrier hb U hU (radius p) n t hr ht X
    change oldRow hb U hU (radius p) n t hr ht X ∈
      closure (Prod.fst '' distinguishedDomain p.geometry (radius p) n) at h
    rw [← hv.2.2.2.1] at h
    exact h
  have hc (k : ℕ) : ∀ᵐ X ∂configLaw (.container U) (n+1),
      inner ℂ (oldRow hb U hU (radius p) n t hr ht X) (e k : Scalar p.geometry (n+1)) =
        (Real.exp (-t * E k) : ℂ) * (e k : Scalar p.geometry (n+1)) X := by
    rw [show (e k : Scalar p.geometry (n+1)) = (v k).1 from he k]
    exact oldRow_coefficient_of_heatAction hAction hf hb hfk q hq n E v hv t ht k
  have htrace := SFLean.Full.Contrib.CC01.HalfTrace.kernelTrace (μ := configLaw (.container U) (n+1))
    S e (fun X Y => (oldKernel U (radius p) n t X Y : ℂ))
    (fun k => (Real.exp (-t * E k) : ℂ))
    (fun X => (oldKernel_memLp hb U hU (radius p) n t hr ht X).ofReal) hS hc
  have htrace' : (∫⁻ X, ENNReal.ofReal (‖oldRow hb U hU (radius p) n t hr ht X‖ ^ 2)
      ∂configLaw (.container U) (n+1)) =
        ∑' k, ENNReal.ofReal (‖(Real.exp (-t * E k) : ℂ)‖ ^ 2) := by
    calc
      _ = ∫⁻ X, ∫⁻ Y, ENNReal.ofReal (‖(oldKernel U (radius p) n t X Y : ℂ)‖ ^ 2)
          ∂configLaw (.container U) (n+1) ∂configLaw (.container U) (n+1) := by
        apply lintegral_congr
        intro X
        exact (SFLean.Full.Contrib.CC01.HalfTrace.integral_sq_norm _
          (oldKernel_memLp hb U hU (radius p) n t hr ht X).ofReal).symm
      _ = _ := htrace
  rw [fixedTrace_eq_row_norm hb U hU p rfl hr hT n]
  change (∑' k, heatWeight p.T
    (minmaxOn (distinguishedDomain p.geometry (radius p) n) (fieldEnergy (fun _ => 0)) k)) = _
  simp_rw [hmin p hq n E v hv, heatWeight_half_square p.T hT]
  exact htrace'.symm

end SFLean.Full.W.CRM14
