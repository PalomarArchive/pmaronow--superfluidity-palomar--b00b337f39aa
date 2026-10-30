module

public import SFLean.Full.Operators.Foundation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW017

open SFLean.Full.Operators

theorem scalar_continuous (N : ℕ) :
    Continuous (scalar : ContainerJet N → ContainerL2 N) :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none).continuous

theorem smooth_scalar_support {N : ℕ} {U : Set R3} {a : ℝ}
    {u : ContainerJet N} (hu : u ∈ containerSmoothJets N U a) :
    ∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → scalar u X = 0 := by
  obtain ⟨f, _, _, hs, _, hf, hg, rfl⟩ := hu
  filter_upwards [hf.coeFn_toLp] with X hX hnot
  change hf.toLp f X = 0
  rw [hX]
  exact image_eq_zero_of_notMem_tsupport (fun h => hnot (hs h))

theorem scalar_support {N : ℕ} {U : Set R3} {a : ℝ}
    {u : ContainerJet N} (hu : u ∈ containerFormDomain N U a) :
    ∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → scalar u X = 0 := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  have hscalar := (scalar_continuous N).tendsto u |>.comp hlim
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hscalar).exists_seq_tendsto_ae
  have hzero : ∀ k, ∀ᵐ X ∂ambientLaw N,
      X ∉ containerAllowed N U a → scalar (v (s k)) X = 0 :=
    fun k => smooth_scalar_support (hv (s k))
  filter_upwards [hs, ae_all_iff.mpr hzero] with X hX hz hnot
  exact tendsto_nhds_unique hX
    (tendsto_const_nhds.congr (fun k => (hz k hnot).symm))

end SFLean.Full.W.OPW017
