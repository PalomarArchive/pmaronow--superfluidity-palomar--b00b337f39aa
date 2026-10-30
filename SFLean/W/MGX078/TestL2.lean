module

public import SFLean.W.MGX078.DerivativeChart
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX078
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem descend_zero_off_domain (p : Problem) {f : Operators.Ambient p.N → ℂ}
    (hs : tsupport f ⊆ euclideanDomain p) {X : State p} (hX : X ∉ p.domain) :
    descend p.N p.M f X = 0 := by
  unfold descend
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hd := (hs h).2
  change chartProject p.N p.M (chartRepresentative p.N p.M X) ∈ p.domain at hd
  rw [chartProject_representative] at hd
  exact hX hd

theorem descend_memLp (hlaws : R02NamedLawsStatement) (p : Problem) (hp : Valid p)
    {f : Operators.Ambient p.N → ℂ} (hf : MemLp f 2 (Operators.ambientLaw p.N))
    (hs : tsupport f ⊆ euclideanDomain p) :
    MemLp (descend p.N p.M f) 2 (Operators.torusLaw p.N p.M) := by
  have h := (memLp_indicator_iff_restrict hp.2.1.measurableSet).mpr
    ((hf.restrict (euclideanDomain p)).comp_measurePreserving
      (chartRepresentative_preserving hlaws p hp))
  change MemLp (p.domain.indicator (descend p.N p.M f)) 2
    (Operators.torusLaw p.N p.M) at h
  have he : p.domain.indicator (descend p.N p.M f) = descend p.N p.M f := by
    funext X
    by_cases hX : X ∈ p.domain
    · exact indicator_of_mem hX _
    · rw [indicator_of_notMem hX, descend_zero_off_domain p hs hX]
  rwa [he] at h

theorem chartForward_toLp (hlaws : R02NamedLawsStatement) (p : Problem) (hp : Valid p)
    (E : Operators.ContainerL2 p.N →L[ℂ] Hilbert p)
    (F : Hilbert p →L[ℂ] Operators.ContainerL2 p.N) (hEF : ChartMaps p E F)
    {f : Operators.Ambient p.N → ℂ} (hf : MemLp f 2 (Operators.ambientLaw p.N))
    (hs : tsupport f ⊆ euclideanDomain p)
    (hg : MemLp (descend p.N p.M f) 2 (Operators.torusLaw p.N p.M)) :
    E (hf.toLp f) = hg.toLp (descend p.N p.M f) := by
  apply Lp.ext
  have h := (chartRepresentative_preserving hlaws p hp).quasiMeasurePreserving.ae
    (ae_restrict_of_ae hf.coeFn_toLp)
  rw [ae_restrict_iff' hp.2.1.measurableSet] at h
  filter_upwards [hEF.2.2.1 (hf.toLp f), hEF.2.2.2.1 (hf.toLp f), h, hg.coeFn_toLp]
    with X hE hzero hf hg
  rw [hg]
  by_cases hX : X ∈ p.domain
  · exact (hE hX).trans (hf hX)
  · rw [hzero hX, descend_zero_off_domain p hs hX]

theorem ambient_test_memLp (N : ℕ) {f : Operators.Ambient N → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    MemLp f 2 (Operators.ambientLaw N) ∧
      ∀ d, MemLp (Operators.ambientDerivative N f d) 2 (Operators.ambientLaw N) := by
  have : IsLocallyFiniteMeasure (Operators.ambientLaw N) := by
    unfold Operators.ambientLaw
    infer_instance
  refine ⟨hf.continuous.memLp_of_hasCompactSupport hc, ?_⟩
  intro d
  exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ _)

theorem descend_derivative_memLp (hlaws : R02NamedLawsStatement) (p : Problem) (hp : Valid p)
    {f : Operators.Ambient p.N → ℂ} (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ euclideanDomain p)
    (hg : ∀ d, MemLp (Operators.ambientDerivative p.N f d) 2 (Operators.ambientLaw p.N)) :
    ∀ d, MemLp (Operators.torusDerivative p.N p.M (descend p.N p.M f) d) 2
      (Operators.torusLaw p.N p.M) := by
  intro d
  rw [descend_derivative p hp hc hs d]
  exact descend_memLp hlaws p hp (hg d)
    ((ambientDerivative_tsupport_subset p.N f d).trans hs)

theorem transport_testJet (hlaws : R02NamedLawsStatement) (p : Problem) (hp : Valid p)
    (E : Operators.ContainerL2 p.N →L[ℂ] Hilbert p)
    (F : Hilbert p →L[ℂ] Operators.ContainerL2 p.N) (hEF : ChartMaps p E F)
    {f : Operators.Ambient p.N → ℂ} (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ euclideanDomain p)
    (hf : MemLp f 2 (Operators.ambientLaw p.N))
    (hgrad : ∀ d, MemLp (Operators.ambientDerivative p.N f d) 2 (Operators.ambientLaw p.N))
    (hg : MemLp (descend p.N p.M f) 2 (Operators.torusLaw p.N p.M))
    (hggrad : ∀ d, MemLp (Operators.torusDerivative p.N p.M (descend p.N p.M f) d) 2
      (Operators.torusLaw p.N p.M)) :
    jetTransport p E (Operators.makeJet (hf.toLp f)
      (fun d => (hgrad d).toLp (Operators.ambientDerivative p.N f d))) =
    Operators.makeJet (hg.toLp (descend p.N p.M f))
      (fun d => (hggrad d).toLp (Operators.torusDerivative p.N p.M (descend p.N p.M f) d)) := by
  apply (WithLp.equiv 2 _).injective
  funext z
  cases z with
  | none => exact chartForward_toLp hlaws p hp E F hEF hf hs hg
  | some d =>
    change E ((hgrad d).toLp _) = (hggrad d).toLp _
    have hm := descend_memLp hlaws p hp (hgrad d)
      ((ambientDerivative_tsupport_subset p.N f d).trans hs)
    have he := chartForward_toLp hlaws p hp E F hEF (hgrad d)
      ((ambientDerivative_tsupport_subset p.N f d).trans hs) hm
    exact he.trans (MemLp.toLp_congr hm (hggrad d)
      (Eventually.of_forall fun X => congrFun (descend_derivative p hp hc hs d).symm X))

end SFLean.Full.W.MGX078
