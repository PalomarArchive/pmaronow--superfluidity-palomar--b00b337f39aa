module

public import SFLean.W.FOX013.Integrability
public import SFLean.W.SLW011.RawLoop
public import SFLean.W.PATH028.Haar
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FOX013
open SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Operators.Fix

theorem integral_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (K : A → Measure B) (hK : Measurable K) (f : B → ℂ)
    (hf : Integrable f (μ.bind K)) :
    (∫ s, f s ∂μ.bind K) = ∫ x, ∫ s, f s ∂K x ∂μ := by
  let k : ProbabilityTheory.Kernel A B := ⟨K, hK⟩
  exact ProbabilityTheory.Kernel.integral_comp
    (κ := ProbabilityTheory.Kernel.const Unit μ) (η := k) (a := ()) hf

theorem torusLaw_eq_paths (N : ℕ) (L : Length) :
    torusLaw N L = Paths.torusLebesgue N L := by
  have hc : circleLaw L = PATH028.circleLebesgue L := by
    let : Fact (0 < L.val) := ⟨L.property⟩
    simpa only [circleLaw, realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume,
      restrict_Ico_eq_restrict_Ioc, zero_add, PATH028.circleLebesgue] using
      (AddCircle.measurePreserving_mk L.val 0).map_eq
  simp only [torusLaw, PATH028.torusLebesgue_eq_pi, hc]

theorem torusLoopLaw_bind (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) :
    torusLoopLaw N L a T = (torusLaw N L).bind
      (fun X => Slabs.rawSlab (Slabs.torusGas N L a) (duration T) (X, X)) := by
  rw [torusLaw_eq_paths, SLW011.diagonal_mixture _ _ _
    (SLW011.measurable_torusGas_bridge N L a (duration T))
    (PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet,
    SLW011.torus_unrestricted_mixture]
  rfl

theorem integral_torus_rawSlab (N : ℕ) (L : Length) (a : ℝ) (T : Temperature)
    (θ : ℝ) (X Y : Configuration N L) :
    (∫ s, twistPhase (firstWinding N L s) θ
      ∂Slabs.rawSlab (Slabs.torusGas N L a) (duration T) (X, Y)) =
        torusPhaseKernel N L a T θ X Y := by
  let F : Paths.Sample N L → ℂ := fun s => twistPhase (firstWinding N L s) θ
  have hm := measurable_twist N L θ
  have hi (σ : Equiv.Perm (Fin N)) : Integrable F
      ((torusPhaseBridge N L a T X Y σ).map
        (fun x => ((⟨σ, σ.bijective⟩ : Paths.PermCode N), x))) := by
    let := finite_torusBridge N L (duration T) (Paths.representative N L X)
      (Paths.representative N L (fun i => Y (σ i)))
    let : IsFiniteMeasure (torusPhaseBridge N L a T X Y σ) := by
      unfold torusPhaseBridge
      infer_instance
    exact Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
      (ae_of_all _ fun s => (twist_norm _ _).le)
  have hsum := integrable_sum_measure (μ := fun σ : Equiv.Perm (Fin N) =>
    (torusPhaseBridge N L a T X Y σ).map
      (fun x => ((⟨σ, σ.bijective⟩ : Paths.PermCode N), x))) hi
    (summable_of_hasFiniteSupport (Set.toFinite _))
  change (∫ s, F s ∂(N.factorial : ℝ≥0∞)⁻¹ • Measure.sum
    (fun σ : Equiv.Perm (Fin N) => (torusPhaseBridge N L a T X Y σ).map
      (fun x => ((⟨σ, σ.bijective⟩ : Paths.PermCode N), x)))) = _
  rw [integral_smul_measure, integral_sum_measure hsum, tsum_fintype]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  unfold torusPhaseKernel
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable

theorem TorusTwistedLoopDisintegrationStatementV2_holds :
    SFLean.Full.Operators.Fix.TorusTwistedLoopDisintegrationStatementV2 := by
  intro _ hheat hmass N hN L a T ha hne θ
  have hfinite : torusLoopLaw N L a T univ ≠ ⊤ := by
    rw [← hmass N hN L a T ha hne]
    exact (hheat N hN L a ha hne 0 T.val⁻¹ (inv_pos.mpr T.property)).2.1
  let : IsFiniteMeasure (torusLoopLaw N L a T) := ⟨lt_top_iff_ne_top.mpr hfinite⟩
  have hi : Integrable (fun s => twistPhase (firstWinding N L s) θ)
      (torusLoopLaw N L a T) :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_twist N L θ).aestronglyMeasurable
      (ae_of_all _ fun s => (twist_norm _ _).le)
  refine ⟨hi, ?_⟩
  rw [torusLoopLaw_bind] at hi ⊢
  rw [integral_bind _ _
    (SLW011.measurable_rawSlab_diagonal _ _
      (SLW011.measurable_torusGas_bridge N L a (duration T))
      (PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet) _ hi]
  apply integral_congr_ae
  exact ae_of_all _ fun X => (integral_torus_rawSlab N L a T θ X X).symm

end SFLean.Full.W.FOX013
