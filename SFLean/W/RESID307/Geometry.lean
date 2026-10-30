module

public import SFLean.W.RESID307.Charts
public import SFLean.W.THW009.ContainerRestriction
public import SFLean.W.PATH030.StartLaw

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff

namespace SFLean.Full.W.RESID307
open SFLean.Full.Thermal.Energy
open SFLean.Full.Defs.Paths (R3 Start configurationLebesgue euclideanLebesgue startLaw)
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich (Assignment colorAllowed)

def pointChart : Point ≃L[ℝ] R3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

def configurationChart (N : ℕ) : Config N ≃L[ℝ] Start N :=
  ContinuousLinearEquiv.piCongrRight fun _ => pointChart

theorem configurationChart_single (N : ℕ) (p : Direction N) :
    configurationChart N (Pi.single p.1 (Pi.single p.2 1)) =
      Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2) := by
  classical
  ext i c
  simp [configurationChart, pointChart, Pi.single_apply,
    EuclideanSpace.basisFun_apply, apply_ite]

theorem pointChart_preserving :
    MeasurePreserving pointChart euclideanLaw euclideanLebesgue := by
  simpa only [pointChart, PiLp.coe_symm_continuousLinearEquiv, euclideanLaw, realLaw,
    OrthonormalBasis.addHaar_eq_volume, euclideanLebesgue, volume_pi] using
    PiLp.volume_preserving_toLp (Fin 3)

theorem configurationChart_preserving (N : ℕ) :
    MeasurePreserving (configurationChart N) (configLaw (.container univ) N)
      (configurationLebesgue N) := by
  have : SigmaFinite euclideanLaw := by
    unfold euclideanLaw realLaw
    infer_instance
  have : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  exact measurePreserving_pi _ _ (fun _ => pointChart_preserving)

theorem cubeLaw_torus (N : ℕ) (L : SFLean.Full.Defs.Paths.Length) :
    cubeLaw N 0 L.val = configLaw (.torus L) N := by
  have : SigmaFinite realLaw := by unfold realLaw; infer_instance
  have : NullSingletonClass realLaw := by unfold realLaw; infer_instance
  unfold cubeLaw configLaw pointLaw
  congr 1
  funext i
  rw [THW002.cube_eq_pi, euclideanLaw, Measure.restrict_pi_pi]
  simp only [Pi.zero_apply, zero_add, restrict_Ico_eq_restrict_Icc]

theorem configurationChart_torus (N : ℕ) (L : SFLean.Full.Defs.Paths.Length) :
    MeasurePreserving (configurationChart N) (cubeLaw N 0 L.val) (startLaw N L) := by
  rw [cubeLaw_torus, PATH030.startLaw_pi]
  have : SigmaFinite realLaw := by unfold realLaw; infer_instance
  have : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  have : SigmaFinite (PATH030.cubeLaw L) := by
    unfold PATH030.cubeLaw
    infer_instance
  exact measurePreserving_pi _ _ (fun _ => PATH030.cube_toLp L)

def chartCube (N : ℕ) (c : Point) (l : ℝ) : Set (Start N) :=
  (configurationChart N) '' THW002.configCube N c l

theorem chartCube_measurable (N : ℕ) (c : Point) (l : ℝ) :
    MeasurableSet (chartCube N c l) :=
  ((THW002.configCube_compact N c l).image (configurationChart N).continuous).measurableSet

theorem configurationChart_cube (N : ℕ) (c : Point) (l : ℝ) :
    MeasurePreserving (configurationChart N) (cubeLaw N c l)
      ((configurationLebesgue N).restrict (chartCube N c l)) := by
  have h := (configurationChart_preserving N).restrict_preimage (chartCube_measurable N c l)
  rw [show (configurationChart N) ⁻¹' chartCube N c l = THW002.configCube N c l from
    Set.preimage_image_eq _ (configurationChart N).injective,
    ← THW002.cubeLaw_restrict] at h
  exact h

theorem native_sector_subset_chartCube (a : PathJob) (ha : a.Valid)
    (U : Set R3) (hgeo : a.q.geometry = .container U)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    ∃ c : Point, ∃ l : ℝ, 0 < l ∧ colorAllowed a.geometry σ ⊆ chartCube a.q.N c l := by
  have hb : Bornology.IsBounded (a.geometry.originalRegion ∪ ⋃ n, a.geometry.region n) := by
    have h := F2SAN007.pathGeometricRealization_container a U hgeo ha
    exact h.2.2.2.2.2.2.2.2.2.2.2.isBounded.subset subset_closure
  let A := a.geometry.originalRegion ∪ ⋃ n, a.geometry.region n
  have hb' : Bornology.IsBounded (pointChart.symm '' A) :=
    pointChart.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hb
  obtain ⟨c, l, hl, hsub⟩ := THW009.bounded_subset_cube (pointChart.symm '' A) hb'
  refine ⟨c, l, hl, ?_⟩
  intro x hx
  refine ⟨(configurationChart a.q.N).symm x, ?_, (configurationChart a.q.N).apply_symm_apply x⟩
  intro i _
  apply hsub
  refine ⟨x i, ?_, rfl⟩
  cases hσ : σ i with
  | none => exact Or.inl (hx.1 i hσ)
  | some n => exact Or.inr (mem_iUnion.mpr ⟨n, hx.2.2 i n hσ⟩)

end SFLean.Full.W.RESID307
