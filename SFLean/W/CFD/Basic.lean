module

public import SFLean.Full.Contrib.CFD.Dict
public import SFLean.W.AFD.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD
open SFLean.Full.Contrib SFLean.Full.Contrib.CFD SFLean.Full.Thermal.Energy

theorem point_preserving :
    MeasurePreserving pointEquiv euclideanLaw Defs.Paths.euclideanLebesgue := by
  let : Measure.IsAddHaarMeasure realLaw := by unfold realLaw; infer_instance
  simpa only [pointEquiv, MeasurableEquiv.coe_toLp, euclideanLaw, realLaw,
    OrthonormalBasis.addHaar_eq_volume, Defs.Paths.euclideanLebesgue, volume_pi] using
    PiLp.volume_preserving_toLp (Fin 3)

theorem physical_geometry (q : SUPC.Job) :
    (physical (energy q)).geometry = (SUPC.native q).geometry := by
  change Thermal.Slab.Geometry.container (pointEquiv.symm ⁻¹' (pointEquiv ⁻¹' SUPC.region q)) = _
  congr 1

theorem physical_native (q : SUPC.Job) :
    physical (energy q) = {SUPC.native q with t := 1} := by
  change Thermal.Slab.Parameters.mk (physical (energy q)).geometry q.N q.alpha q.T.val 1 = _
  rw [physical_geometry]
  rfl

theorem energy_volume (q : SUPC.Job) :
    size (energy q).geometry = Thermal.Slab.physicalVolume (SUPC.native q).geometry := by
  change (euclideanLaw (pointEquiv ⁻¹' SUPC.region q)).toReal =
    (Defs.Paths.euclideanLebesgue (SUPC.region q)).toReal
  rw [← point_preserving.map_eq, pointEquiv.measurableEmbedding.map_apply]

theorem energy_density (q : SUPC.Job) : density (energy q) = SUPC.density q := by
  unfold density SUPC.density Thermal.Slab.density
  rw [energy_volume]
  rfl

theorem ParameterDictionaryStatement_holds : CFD.ParameterDictionaryStatement := by
  intro s hs q hq
  have ho : IsOpen (pointEquiv ⁻¹' SUPC.region q) :=
    (SUPC.region_open q hq.1).preimage (PiLp.continuous_toLp 2 _)
  have hb : Bornology.IsBounded (pointEquiv ⁻¹' SUPC.region q) := by
    have he : pointEquiv ⁻¹' SUPC.region q = WithLp.ofLp '' SUPC.region q := by
      ext x
      constructor
      · intro hx
        exact ⟨pointEquiv x, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    rw [he]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap.lipschitz.isBounded_image
      (SUPC.region_bounded q hq.1)
  have hvol : 0 < size (energy q).geometry := by
    rw [energy_volume]
    exact SUPC.volume_pos q hq.1
  have hfinite : euclideanLaw (pointEquiv ⁻¹' SUPC.region q) ≠ ⊤ :=
    (ENNReal.toReal_pos_iff.mp hvol).2.ne
  have hne : (pointEquiv ⁻¹' SUPC.region q).Nonempty := by
    obtain ⟨x, hx⟩ := SUPC.region_nonempty q hq.1
    exact ⟨pointEquiv.symm x, by simpa⟩
  have hnonzero : euclideanLaw (pointEquiv ⁻¹' SUPC.region q) ≠ 0 := by
    exact (ENNReal.toReal_pos_iff.mp hvol).1.ne'
  have hα : 0 < q.alpha := by have h := hs.1.1; have h' := hq.2.2.1; linarith
  have hp : parametersValid (energy q) := parametersValid_of_geometry _
    ⟨⟨ho, hb, hne, hnonzero, hfinite⟩, hvol⟩ hq.2.1 hα q.T.property
  refine ⟨hp, ⟨hq.2.2.1, hq.2.2.2.1⟩, ?_⟩
  change 1 < density (energy q) ∧ q.T.val ≤ (s.alpha0/16)/Real.log (density (energy q))
  rw [energy_density]
  exact ⟨lt_of_lt_of_le (by norm_num) hq.2.2.2.2.2.1, hq.2.2.2.2.1⟩

theorem ConfigurationLawStatement_holds : CFD.ConfigurationLawStatement := by
  intro p J
  let : Measure.IsAddHaarMeasure realLaw := by unfold realLaw; infer_instance
  let : SigmaFinite Defs.Paths.euclideanLebesgue := by
    unfold Defs.Paths.euclideanLebesgue
    infer_instance
  have hp : MeasurePreserving (configEquiv J)
      (Measure.pi fun _ : Fin J => euclideanLaw) (Defs.Paths.configurationLebesgue J) :=
    measurePreserving_pi _ _ (fun _ => point_preserving)
  change MeasurePreserving (configEquiv J) (configLaw p.geometry J)
    (Thermal.Slab.positionLaw (slabGeometry p.geometry) J)
  cases hg : p.geometry with
  | container U => exact hp
  | torus L =>
    have hm : MeasurableSet (Defs.Paths.fundamentalCube J L) := by
      simp only [Defs.Paths.fundamentalCube, ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun c =>
        measurableSet_Ico.preimage (by fun_prop)
    have hr := hp.restrict_preimage hm
    change MeasurePreserving (configEquiv J) (configLaw (.torus L) J)
      ((Defs.Paths.configurationLebesgue J).restrict (Defs.Paths.fundamentalCube J L))
    convert hr using 1
    dsimp only [configLaw, pointLaw, euclideanLaw]
    simp_rw [← Measure.restrict_pi_pi]
    congr 1
    ext X
    simp [configEquiv, AFD.configEquiv, Defs.Paths.fundamentalCube]
    rfl

theorem VacuumStatement_holds : CFD.VacuumStatement := by
  intro p
  exact ⟨THW068.vacuumVector _, THW068.vacuumVector_domain _ _,
    THW068.vacuumVector_norm _, by simp [kinetic, Direction]⟩

theorem basis_of_weak (p : Parameters) (e : SpectralWitness p.geometry)
    (he : WeakEigenbasisStatement p e)
    (hi : Thermal.Energy.MinmaxIdentificationStatement p e) :
    ∃ d : ThermalData p.geometry, MinmaxBasisStatement p d ∧
      Fix2.THM1.VacuumNormalizationStatementV2 p d := by
  obtain ⟨u, hu, hn, hk⟩ := VacuumStatement_holds p
  let d : ThermalData p.geometry :=
    ⟨fun j W k => if h : j = 0 then h.symm ▸ u else e.vector j W k⟩
  refine ⟨d, ?_, ?_⟩
  · intro j hj hne W hW
    have hd : d.eigenjet j W = e.vector j W := by
      funext k
      simp [d, Nat.ne_of_gt hj]
    rw [hd]
    have hid := hi he j hj hne W hW
    obtain ⟨_, _, hon, hspan, hvec⟩ := he j hj hne W hW
    refine ⟨fun k => ?_, ?_, hon, hspan⟩
    · rw [hid k]
      simp
    · intro k
      simpa only [hid k, EReal.toReal_coe] using hvec k
  · intro W _
    simpa [d] using And.intro hu (And.intro hn hk)

end SFLean.Full.W.CFD
