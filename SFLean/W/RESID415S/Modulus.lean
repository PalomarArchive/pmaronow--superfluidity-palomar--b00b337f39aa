module

public import SFLean.Full.Contrib.RESID415S.Modulus
public import SFLean.W.RESID415S.Contraction

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID415S
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID415S
open OAI.ComplexRegularization

/-- Native scalar modulus on the specified configuration law. -/
def nativeModulusScalar {g : Geometry} {j : ℕ} (u : Scalar g j) : Scalar g j :=
  OAI.HardSphere.modulus_lipschitz.compLp (by simp) u

lemma nativeModulusScalar_coe {g : Geometry} {j : ℕ} (u : Scalar g j) :
    nativeModulusScalar u =ᵐ[configLaw g j] fun X => (‖u X‖ : ℂ) :=
  OAI.HardSphere.modulus_lipschitz.coeFn_compLp (by simp) u

lemma nativeModulusCoefficient_meas {g : Geometry} {j : ℕ} (u : Scalar g j) :
    AEStronglyMeasurable (fun X => differential 0 (u X)) (configLaw g j) := by
  apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun n X =>
    differential (OAI.HardSphere.regularizationScale n) (u X))
  · intro n
    have he : differential (OAI.HardSphere.regularizationScale n) =
        fderiv ℝ (regularize (OAI.HardSphere.regularizationScale n)) :=
      funext fun z => (fderiv_eq (OAI.HardSphere.regularizationScale_pos n) z).symm
    rw [he]
    exact ((smooth (OAI.HardSphere.regularizationScale_pos n)).continuous_fderiv
      (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  · exact Eventually.of_forall fun X =>
      tendsto_differential (u X) OAI.HardSphere.tendsto_regularizationScale

def nativeModulusPartial {g : Geometry} {j : ℕ} (u v : Scalar g j) : Scalar g j :=
  OAI.L2Contraction.fieldApply (fun X => differential 0 (u X))
    (nativeModulusCoefficient_meas u) (Eventually.of_forall fun X => differential_le 0 (u X)) v

def nativeModulusJet {g : Geometry} {j : ℕ} (u : Jet g j) : Jet g j :=
  (nativeModulusScalar u.1, fun p => nativeModulusPartial u.1 (u.2 p))

lemma native_regularization_partial_tendsto {g : Geometry} {j : ℕ}
    (u v : Scalar g j) :
    Tendsto (fun n => contractPartial
      (OAI.HardSphere.regularization (OAI.HardSphere.regularizationScale n)
        (OAI.HardSphere.regularizationScale_pos n)) u v) atTop
      (𝓝 (nativeModulusPartial u v)) := by
  refine THW039.dominated_toLp_tendsto
    (fun n => OAI.L2Contraction.field_memLp _
      (OAI.L2Contraction.coeff_meas _
        (OAI.HardSphere.regularization _ (OAI.HardSphere.regularizationScale_pos n)).derivative_continuous u)
      (Eventually.of_forall fun X =>
        (OAI.HardSphere.regularization _ (OAI.HardSphere.regularizationScale_pos n)).derivative_le
          (u X)) v)
    (OAI.L2Contraction.field_memLp _ (nativeModulusCoefficient_meas u)
      (Eventually.of_forall fun X => differential_le 0 (u X)) v)
    (Lp.memLp v) ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro X
    change ‖fderiv ℝ (regularize (OAI.HardSphere.regularizationScale n)) (u X) (v X)‖ ≤ ‖v X‖
    rw [fderiv_eq (OAI.HardSphere.regularizationScale_pos n)]
    exact differential_apply_le _ _ _
  · apply Eventually.of_forall
    intro X
    change Tendsto (fun n =>
      fderiv ℝ (regularize (OAI.HardSphere.regularizationScale n)) (u X) (v X)) atTop
      (𝓝 (differential 0 (u X) (v X)))
    simp only [fderiv_eq (OAI.HardSphere.regularizationScale_pos _)]
    exact ((ContinuousLinearMap.apply ℝ ℂ (v X)).continuous.tendsto _).comp
      (tendsto_differential (u X) OAI.HardSphere.tendsto_regularizationScale)

lemma native_regularization_scalar_tendsto {g : Geometry} {j : ℕ} (u : Scalar g j) :
    Tendsto (fun n => contractScalar
      (OAI.HardSphere.regularization (OAI.HardSphere.regularizationScale n)
        (OAI.HardSphere.regularizationScale_pos n)) u) atTop
      (𝓝 (nativeModulusScalar u)) := by
  have he (f : ℂ → ℂ) (hf : LipschitzWith 1 f) (h0 : f 0 = 0) :
      hf.compLp h0 u = (hf.comp_memLp h0 (Lp.memLp u)).toLp (f ∘ u) := by
    apply Lp.ext
    exact (hf.coeFn_compLp h0 u).trans (MemLp.coeFn_toLp _).symm
  simp only [contractScalar, nativeModulusScalar, he]
  refine THW039.dominated_toLp_tendsto
    (fun n => (OAI.HardSphere.regularization _ (OAI.HardSphere.regularizationScale_pos n)).lipschitz.comp_memLp
      (OAI.HardSphere.regularization _ (OAI.HardSphere.regularizationScale_pos n)).zero (Lp.memLp u))
    (OAI.HardSphere.modulus_lipschitz.comp_memLp (by simp) (Lp.memLp u))
    (Lp.memLp u) ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro X
    have h := (OAI.HardSphere.regularization (OAI.HardSphere.regularizationScale n)
      (OAI.HardSphere.regularizationScale_pos n)).lipschitz.norm_sub_le (u X) 0
    simpa only [OAI.HardSphere.SmoothContraction.zero, sub_zero, NNReal.coe_one,
      one_mul, Function.comp_apply] using h
  · exact Eventually.of_forall fun X =>
      tendsto_regularize (u X) OAI.HardSphere.tendsto_regularizationScale

lemma native_regularization_jet_tendsto {g : Geometry} {j : ℕ} (u : Jet g j) :
    Tendsto (fun n => contractJet
      (OAI.HardSphere.regularization (OAI.HardSphere.regularizationScale n)
        (OAI.HardSphere.regularizationScale_pos n)) u) atTop (𝓝 (nativeModulusJet u)) :=
  (native_regularization_scalar_tendsto u.1).prodMk_nhds
    (tendsto_pi_nhds.mpr fun p => native_regularization_partial_tendsto u.1 (u.2 p))

lemma nativeModulusJet_mem_domain {g : Geometry} {r : ℝ} {j : ℕ}
    {O : Set Point} {b : Bool} {u : Jet g j} (hu : u ∈ formDomain g r j O b) :
    nativeModulusJet u ∈ formDomain g r j O b :=
  isClosed_closure.mem_of_tendsto (native_regularization_jet_tendsto u)
    (Eventually.of_forall fun n => contractJet_mem_domain
      (OAI.HardSphere.regularization (OAI.HardSphere.regularizationScale n)
        (OAI.HardSphere.regularizationScale_pos n)) hu)

lemma kinetic_nativeModulusJet_le {g : Geometry} {j : ℕ} (u : Jet g j) :
    kinetic (nativeModulusJet u) ≤ kinetic u := by
  apply Finset.sum_le_sum
  intro p _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact OAI.L2Contraction.norm_fieldApply_le _ (nativeModulusCoefficient_meas u.1)
    (Eventually.of_forall fun X => differential_le 0 (u.1 X)) (u.2 p)

theorem NativeModulusStatement_holds : NativeModulusStatement := by
  intro g _ r j _ _ u hu
  exact ⟨nativeModulusJet u, nativeModulusJet_mem_domain hu,
    nativeModulusScalar_coe u.1, kinetic_nativeModulusJet_le u⟩

end SFLean.Full.W.RESID415S
