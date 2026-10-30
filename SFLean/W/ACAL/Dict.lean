module

public import SFLean.Full.Contrib.ACAL.Dict
public import SFLean.W.F2TA002.Comparison
public import SFLean.W.THW003.Identification

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.ACAL
open SFLean.Full.Contrib.ACAL
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem TorusJetDictionaryStatement_holds : TorusJetDictionaryStatement :=
  SFLean.Full.W.THW003.TorusJetIdentificationStatement_holds

theorem energy_density (q : SFLean.Full.Contrib.SUPT.Job) :
    density (energyParameters q) = SFLean.Full.Contrib.SUPT.density q := rfl

theorem site_injective {K : ℕ} : Function.Injective (@site K) := by
  intro v w h
  funext c
  have hc := congrFun h c
  change ((v c).val : ℤ) = ((w c).val : ℤ) at hc
  exact Fin.ext (by exact_mod_cast hc)

theorem sites_card (q : SFLean.Full.Contrib.SUPT.Job)
    (A : Finset (Fin 3 → Fin q.K.val)) : (sites q A).card = A.card :=
  Finset.card_image_of_injective A site_injective

theorem sites_interior (q : SFLean.Full.Contrib.SUPT.Job)
    (A : Finset (Fin 3 → Fin q.K.val)) : interiorSites (energyParameters q).geometry (sites q A) := by
  refine ⟨?_, trivial⟩
  intro v hv c
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
  constructor
  · exact Int.natCast_nonneg _
  · change ((w c).val : ℝ) < (q.K.val : ℝ)
    exact_mod_cast (w c).isLt

theorem projectConfiguration_measurable (q : SFLean.Full.Contrib.SUPT.Job) :
    Measurable (projectConfiguration q) := by
  apply Continuous.measurable
  unfold projectConfiguration
  fun_prop

theorem energy_parameters_valid (s : SpatialData) (hs : SFLean.Full.Contrib.SUPT.BaseSpatial s)
    (D : ℝ) (q : SFLean.Full.Contrib.SUPT.Job) (hq : SFLean.Full.Contrib.SUPT.InRange s D q) :
    parametersValid (energyParameters q) := by
  apply parametersValid_of_geometry
  · exact ⟨⟨q.K.val, hq.1, rfl⟩, pow_pos (SFLean.Full.Contrib.SUPT.length q).property 3⟩
  · exact hq.2.1
  · change 0 < q.alpha
    linarith [hs.1.1, hq.2.2.1]
  · exact q.T.property

theorem CloseDictionaryStatement_holds : CloseDictionaryStatement := by
  intro s q v X
  simp only [closeCount, energyParameters, distance, sitePoint, site, Int.cast_natCast,
    Thermal.closeLabels, scale,
    Thermal.closeScale, SFLean.Full.Contrib.SUPT.params, localParameters,
    density, size, SFLean.Full.Contrib.SUPT.length, integerLength,
    SFLean.Full.Contrib.SUPT.density]
  simp only [SFLean.Full.Challenge.V2.Stiffness.Paths.torusDistance,
    OAI.HardSphere.torusDistance, SFLean.Full.Challenge.V2.Stiffness.Thermal.cellCenter,
    SFLean.Full.Contrib.ACAL.projectConfiguration, Real.rpow_eq_pow, neg_div]
  rfl

end SFLean.Full.W.ACAL
