module

public import SFLean.Full.Contrib.CC01.Rot.Density
public import SFLean.Full.Contrib.CC01.Rot.Composition
public import Mathlib.Topology.MetricSpace.Equicontinuity

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

/-- Only convergence at zero on compact smooth supported tests remains here. -/
def TestAtZeroStatement : Prop :=
  ∀ p, Valid p → ∀ f, Test p f →
    Tendsto (fun t : ℝ => transition p t (Operators.scalar (testJet p f))) (𝓝[>] 0)
      (𝓝 (Operators.scalar (testJet p f)))

def convergenceSpace (p : Problem) : Submodule ℂ (Hilbert p) where
  carrier := {f | Tendsto (fun t : ℝ => shiftedTransition p t f) (𝓝 0)
    (𝓝 (shiftedTransition p 0 f))}
  zero_mem' := by
    change Tendsto (fun t : ℝ => shiftedTransition p t 0) (𝓝 0) (𝓝 (shiftedTransition p 0 0))
    simp only [map_zero]
    exact tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    change Tendsto (fun t : ℝ => shiftedTransition p t (f + g)) (𝓝 0)
      (𝓝 (shiftedTransition p 0 (f + g)))
    simpa only [map_add] using hf.add hg
  smul_mem' := by
    intro c f hf
    change Tendsto (fun t : ℝ => shiftedTransition p t (c • f)) (𝓝 0)
      (𝓝 (shiftedTransition p 0 (c • f)))
    simpa only [map_smul] using hf.const_smul c

theorem shifted_norm_all (p : Problem) (hp : Valid p) (t : ℝ) (f : Hilbert p) :
    ‖shiftedTransition p t f‖ ≤ ‖f‖ := by
  rw [← MGX105.shiftedTransition_clamp]
  exact shiftedContraction construction p hp (max 0 t) (le_max_left _ _) f

theorem convergenceSpace_closed (p : Problem) (hp : Valid p) :
    IsClosed (convergenceSpace p : Set (Hilbert p)) := by
  apply Equicontinuous.isClosed_setOfPred_tendsto _ (shiftedTransition p 0).continuous
  apply Metric.equicontinuous_of_continuity_modulus id tendsto_id
  intro f g t
  simpa only [id_eq, dist_eq_norm, map_sub] using shifted_norm_all p hp t (f - g)

theorem test_convergence (htest : TestAtZeroStatement) (p : Problem) (hp : Valid p)
    {f : State p → ℂ} (hf : Test p f) :
    Operators.scalar (testJet p f) ∈ convergenceSpace p := by
  let u := Operators.scalar (testJet p f)
  have hm := MGX042.smooth_memLp hf.1
  have he : u = hm.toLp f := by simp [u, testJet, toL2, hm, Operators.scalar, Operators.makeJet]
  have hs : Supported (Operators.torusLaw p.N p.M) p.domain u := by
    rw [he]
    exact carrier_supported p hp (test_mem_carrier p hf hm)
  have hcut : MGX104.domainCut p hp u = u := by
    apply Lp.ext
    filter_upwards [MGX104.domainCut_ae p hp u, hs] with X hX hsX
    rw [hX]
    by_cases hx : X ∈ p.domain
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hsX hx]
  have hz : shiftedTransition p 0 u = u := by
    simp only [shiftedTransition, max_self, mul_zero, Real.exp_zero, Complex.ofReal_one,
      one_smul, smul_apply, MGX104.transition_zero_eq_cut construction p hp, hcut]
  change Tendsto (fun t : ℝ => shiftedTransition p t u) (𝓝 0) (𝓝 (shiftedTransition p 0 u))
  change ContinuousAt (fun t : ℝ => shiftedTransition p t u) 0
  apply continuousAt_iff_continuous_left'_right'.mpr
  constructor
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => shiftedTransition p 0 u)
      (𝓝[<] 0) (𝓝 (shiftedTransition p 0 u))).congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact congrArg (fun A : Hilbert p →L[ℂ] Hilbert p => A u)
      (MGX105.shiftedTransition_nonpos p (le_of_lt ht)).symm
  · have hc : Continuous (fun t : ℝ => (Real.exp (-shift p * max 0 t) : ℂ)) := by fun_prop
    have h := ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).smul (htest p hp f hf)
    change Tendsto (fun t : ℝ => shiftedTransition p t u) (𝓝[>] 0) (𝓝 (shiftedTransition p 0 u))
    rw [hz]
    simpa only [max_self, mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul,
      shiftedTransition, smul_apply] using h

theorem supported_convergence (htest : TestAtZeroStatement) (p : Problem) (hp : Valid p)
    {f : Hilbert p} (hf : Supported (Operators.torusLaw p.N p.M) p.domain f) :
    f ∈ convergenceSpace p := by
  have hsmooth : smoothJets p ⊆
      (Operators.scalar : Jet p → Hilbert p) ⁻¹' (convergenceSpace p : Set (Hilbert p)) := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := MGX045.smoothJet_eq_testJet hu
    exact test_convergence htest p hp hg
  have hdomain : formDomain p ⊆
      (Operators.scalar : Jet p → Hilbert p) ⁻¹' (convergenceSpace p : Set (Hilbert p)) :=
    closure_minimal hsmooth ((convergenceSpace_closed p hp).preimage (MGX119.scalar_continuous p))
  have hle : labelledCarrier p ≤ convergenceSpace p := by
    apply Submodule.topologicalClosure_minimal _ _ (convergenceSpace_closed p hp)
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact hdomain hu
  apply hle
  rw [carrier_eq_supported p hp]
  exact (MGX119.outside_eq_zero_iff p hp.2.1 f).mpr hf

theorem continuity_of_tests (htest : TestAtZeroStatement) : N11ContinuityStatement := by
  intro _ _ p hp f
  apply MGX105.shiftedTransition_continuous_of_add_and_zero construction p hp
    (composition construction MGX015.N4FreeAdditivityStatement_holds p hp)
  intro g
  have hs : Supported (Operators.torusLaw p.N p.M) p.domain (MGX104.domainCut p hp g) := by
    filter_upwards [MGX104.domainCut_ae p hp g] with X hX
    intro hout
    rw [hX, indicator_of_notMem hout]
  have h := supported_convergence htest p hp hs
  have he (t : ℝ) : shiftedTransition p t (MGX104.domainCut p hp g) = shiftedTransition p t g := by
    have hcut := MGX104.transition_cut_input construction p hp (max 0 t) (le_max_left _ _) g
    rw [MGX105.transition_clamp] at hcut
    exact congrArg (fun u => (Real.exp (-shift p * max 0 t) : ℂ) • u) hcut
  change Tendsto _ (𝓝 0) (𝓝 _) at h
  simpa only [he] using h

/-- A finite generator limit already gives convergence at zero on each test. -/
theorem generator_test_zero (p : Problem) (hgen : GeneratorAt p) {f : State p → ℂ} (hf : Test p f) :
    Tendsto (fun t : ℝ => transition p t (Operators.scalar (testJet p f))) (𝓝[>] 0)
      (𝓝 (Operators.scalar (testJet p f))) := by
  let u := Operators.scalar (testJet p f)
  have h := ((tendsto_id.mono_left nhdsWithin_le_nhds :
    Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)).smul (hgen f hf).2.2)
  simp only [zero_smul, id_eq] at h
  have hd : Tendsto (fun t : ℝ => u - transition p t u) (𝓝[>] 0) (𝓝 0) := by
    apply h.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht0), one_smul]
  have hh := (tendsto_const_nhds (x := u)).sub hd
  simpa only [sub_zero, sub_sub_cancel] using hh

end SFLean.Full.Contrib.CC01.Rot
