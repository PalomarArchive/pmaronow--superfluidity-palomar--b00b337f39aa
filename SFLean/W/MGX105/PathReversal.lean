module

public import SFLean.Full.Magnetic.SemigroupNodes
public import SFLean.W.MGX105.AreaReversal
public import OAI.Analysis.HardSphere.Conditioning.ReverseConfigurationPath
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX105
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem named_torusLaw (N : ℕ) (L : Length) :
    Operators.torusLaw N L =
      (MeasureSpace.volume : Measure (Paths.Configuration N L)) := by
  have hcircle : Operators.circleLaw L =
      (MeasureSpace.volume : Measure (AddCircle L.val)) := by
    unfold Operators.circleLaw
    have hr : Operators.realLebesgue = (MeasureSpace.volume : Measure ℝ) := rfl
    rw [hr, Measure.restrict_congr_set Ico_ae_eq_Ioc]
    simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq
  simp only [Operators.torusLaw, hcircle]
  rw [MeasureTheory.volume_pi, MeasureTheory.volume_pi]

theorem freeLaw_eq_donor (p : Problem) (t : ℝ) :
    freeLaw p t = OAI.HardSphere.freePathLaw p.N p.M t := by
  unfold freeLaw OAI.HardSphere.freePathLaw
  rw [named_torusLaw]
  rfl

def reversePath (p : Problem) : Path p ≃ᵐ Path p :=
  OAI.HardSphere.reversePathEquiv p.N p.M

theorem reverse_preserving (p : Problem) (t : ℝ) :
    MeasurePreserving (reversePath p) (freeLaw p t) (freeLaw p t) := by
  rw [freeLaw_eq_donor]
  exact OAI.HardSphere.reverse_freePath_preserving p.N p.M t

theorem reverse_survival (p : Problem) (x : Path p) :
    reversePath p x ∈ survival p ↔ x ∈ survival p := by
  change (∀ s, x (OAI.HardSphere.Wiener.reverseTime s) ∈ p.domain) ↔ ∀ s, x s ∈ p.domain
  constructor
  · intro h s
    simpa only [OAI.HardSphere.Wiener.reverseTime_reverse] using h (OAI.HardSphere.Wiener.reverseTime s)
  · intro h s
    exact h _

theorem chartPath_reverse (p : Problem) (x : Path p) :
    chartPath p (reversePath p x) =
      (chartPath p x).comp OAI.HardSphere.Wiener.reverseTime := by
  classical
  have hc : Continuous (fun s => Paths.representative p.N p.M
      (reversePath p x s)) ↔ Continuous (fun s => Paths.representative p.N p.M (x s)) := by
    constructor
    · intro h
      change Continuous (fun s => Paths.representative p.N p.M
        (x (OAI.HardSphere.Wiener.reverseTime s))) at h
      simpa only [Function.comp_def, OAI.HardSphere.Wiener.reverseTime_reverse] using
        h.comp OAI.HardSphere.Wiener.reverseTime.continuous
    · intro h
      exact h.comp OAI.HardSphere.Wiener.reverseTime.continuous
  unfold chartPath
  dsimp only
  split_ifs with h h'
  · rfl
  · exact (h' (hc.mp h)).elim
  · exact (h (hc.mpr (by assumption))).elim
  · rfl

theorem pathArea_reverse (p : Problem) (x : Path p) :
    pathArea p (reversePath p x) = -pathArea p x := by
  unfold pathArea
  rw [chartPath_reverse, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact singleArea_reverse p.center (Paths.containerParticlePath p.N (chartPath p x) i)

theorem timeLaw_eq : timeLaw = (MeasureSpace.volume : Measure Paths.Time) := by
  have hr : Operators.realLebesgue = (MeasureSpace.volume : Measure ℝ) := rfl
  rw [timeLaw, hr, ← unitInterval.measurePreserving_coe.map_eq,
    Measure.map_map]
  · have hc : (clampTime ∘ ((↑) : Paths.Time → ℝ)) = id := by
      funext s
      apply Subtype.ext
      simp only [Function.comp_apply, clampTime, max_eq_right s.property.1,
        min_eq_right s.property.2, id_eq]
    rw [hc, Measure.map_id]
  · exact (by unfold clampTime; fun_prop : Continuous clampTime).measurable
  · exact continuous_subtype_val.measurable

theorem potentialIntegral_reverse (p : Problem) (t : ℝ) (x : Path p) :
    potentialIntegral p t (reversePath p x) = potentialIntegral p t x := by
  unfold potentialIntegral
  rw [timeLaw_eq]
  congr 1
  exact unitInterval.measurePreserving_symm.integral_comp
    (show MeasurableEmbedding unitInterval.symm from
      unitInterval.symmMeasurableEquiv.measurableEmbedding) (fun s => p.potential (x s))

theorem multiplier_reverse (p : Problem) (t : ℝ) (x : Path p) :
    multiplier p t (reversePath p x) = star (multiplier p t x) := by
  classical
  by_cases hx : x ∈ survival p
  · have hr := (reverse_survival p x).mpr hx
    simp only [multiplier, indicator_of_mem hx, indicator_of_mem hr,
      pathArea_reverse, potentialIntegral_reverse, inner_neg_right,
      Complex.ofReal_neg]
    change Complex.exp _ = (starRingEnd ℂ) (Complex.exp _)
    rw [← Complex.exp_conj]
    congr 1
    simp
  · have hr := fun h => hx ((reverse_survival p x).mp h)
    simp only [multiplier, indicator_of_notMem hx, indicator_of_notMem hr, star_zero]

end SFLean.Full.W.MGX105
