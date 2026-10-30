module

public import SFLean.Full.Contrib.CMM.Dict
public import SFLean.W.F2SAN005.SectorSplit
public import SFLean.W.F2SAN006.Kernels
public import SFLean.W.F2SAN007.ColorBounds
public import SFLean.W.F2SAN008.BindingReduction
public import SFLean.W.LTX021.KernelTools
public import SFLean.W.RESID21.Bounds

@[expose] public section

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CMM08
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Start)

theorem sectorENN_ne_top (a : Contrib.CMM.Application) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (X Y : Start a.q.N) :
    a.sectorENN u σ X Y ≠ ⊤ := by
  let μ (i : Fin a.q.N) := Thermal.Slab.freeBridge a.q.geometry 1
    (kineticCoefficient 3 σ i * u) (fun _ => X i) (fun _ => Y i)
  let (i : Fin a.q.N) : IsFiniteMeasure (μ i) :=
    F2SAN005.freeBridge_finite _ _ _ _ _
  change ENNReal.ofReal (Real.exp (-u * sectorGap a.geometry σ)) *
    Measure.pi μ _ ≠ ⊤
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem measurable_sectorENN (a : Contrib.CMM.Application) (ha : a.Valid)
    (u : ℝ) (σ : Assignment a.q.N (a.nstar + 1)) :
    Measurable (fun p : Start a.q.N × Start a.q.N => a.sectorENN u σ p.1 p.2) := by
  let μ (p : Start a.q.N × Start a.q.N) (i : Fin a.q.N) :=
    Thermal.Slab.freeBridge a.q.geometry 1 (kineticCoefficient 3 σ i * u)
      (fun _ => p.1 i) (fun _ => p.2 i)
  have hμi (i : Fin a.q.N) : Measurable (fun p => μ p i) := by
    have hmap : Measurable (fun p : Start a.q.N × Start a.q.N =>
        ((fun _ : Fin 1 => p.1 i), (fun _ : Fin 1 => p.2 i))) := by fun_prop
    have hb := (F2SAN006.measurable_freeBridge a.q.geometry 1
      (kineticCoefficient 3 σ i * u)).comp hmap
    exact hb
  have hμ : Measurable (fun p => Measure.pi (μ p)) :=
    LTX021.measurable_pi_finite μ hμi
      (fun _ _ => F2SAN005.freeBridge_finite _ _ _ _ _)
  exact ((Measure.measurable_coe (F2SAN005.measurable_colorSurvival a ha σ)).comp
    hμ).const_mul _

theorem measurable_sector (a : Contrib.CMM.Application) (ha : a.Valid)
    (u : ℝ) (σ : Assignment a.q.N (a.nstar + 1)) :
    Measurable (fun p : Start a.q.N × Start a.q.N => (a.sector u σ p.1 p.2 : ℂ)) :=
  Complex.measurable_ofReal.comp (measurable_sectorENN a ha u σ).ennreal_toReal

theorem freeBridge_mass_bounded (g : Thermal.Slab.Geometry) (u : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x y : R3,
      Thermal.Slab.freeBridge g 1 u (fun _ => x) (fun _ => y) univ ≤ C := by
  cases g with
  | torus L =>
    exact ⟨RESID21.bridgeBound L u, ENNReal.ofReal_ne_top,
      RESID21.freeBridge_uniform_bound L u⟩
  | container U =>
    refine ⟨ENNReal.ofReal ((4 * Real.pi * (Thermal.Slab.duration u).val) ^
      (-3 / 2 : ℝ)), ENNReal.ofReal_ne_top, ?_⟩
    intro x y
    simp only [Thermal.Slab.freeBridge, F2SAN009.euclideanBridge_mass,
      Defs.Paths.endpointWeight, Fin.prod_univ_one]
    apply ENNReal.ofReal_le_ofReal
    unfold Defs.Paths.heatDensity
    have hu := (Thermal.Slab.duration u).property
    apply mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem sector_uniform_bound (a : Contrib.CMM.Application) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : Start a.q.N, ‖(a.sector u σ X Y : ℂ)‖ ≤ C := by
  choose C hC hbound using fun i : Fin a.q.N =>
    freeBridge_mass_bounded a.q.geometry (kineticCoefficient 3 σ i * u)
  let B := ENNReal.ofReal (Real.exp (-u * sectorGap a.geometry σ)) * ∏ i, C i
  have hB : B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun i _ => hC i)
  refine ⟨B.toReal, ENNReal.toReal_nonneg, fun X Y => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  change |(a.sectorENN u σ X Y).toReal| ≤ _
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_mono hB
  change ENNReal.ofReal (Real.exp (-u * sectorGap a.geometry σ)) * _ ≤ B
  apply mul_le_mul_right
  let (i : Fin a.q.N) : IsFiniteMeasure (Thermal.Slab.freeBridge a.q.geometry 1
      (kineticCoefficient 3 σ i * u) (fun _ => X i) (fun _ => Y i)) :=
    F2SAN005.freeBridge_finite _ _ _ _ _
  apply (measure_mono (subset_univ _) : Measure.pi _ _ ≤ Measure.pi _ univ).trans
  rw [Measure.pi_univ]
  exact Finset.prod_le_prod fun i _ => hbound i (X i) (Y i)

theorem sector_law_finite (a : Contrib.CMM.Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    IsFiniteMeasure (a.geometry.law.restrict (colorAllowed a.geometry σ)) := by
  cases hg : a.q.geometry with
  | torus L =>
    constructor
    apply lt_of_le_of_lt (Measure.restrict_apply_le _ _)
    change Thermal.Slab.positionLaw a.q.geometry a.q.N univ < ⊤
    rw [hg]
    exact PATH024.startLaw_finite _ _
  | container U =>
    have hgeo := F2SAN007.pathGeometricRealization_container a U hg ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcompact⟩ := hgeo
    let S := closure (a.geometry.originalRegion ∪ ⋃ n, a.geometry.region n)
    let T : Set (Start a.q.N) := Set.univ.pi fun _ => S
    have hT : IsCompact T := isCompact_univ_pi fun _ => hcompact
    have hsub : colorAllowed a.geometry σ ⊆ T := by
      intro X hX i _
      apply subset_closure
      cases hi : σ i with
      | none => exact Or.inl (hX.1 i hi)
      | some n => exact Or.inr (mem_iUnion.mpr ⟨n, hX.2.2 i n hi⟩)
    have : IsLocallyFiniteMeasure (Defs.Paths.configurationLebesgue a.q.N) := by
      unfold Defs.Paths.configurationLebesgue Defs.Paths.euclideanLebesgue
      infer_instance
    apply isFiniteMeasure_restrict.mpr
    change Thermal.Slab.positionLaw a.q.geometry a.q.N (colorAllowed a.geometry σ) ≠ ⊤
    rw [hg]
    change Defs.Paths.configurationLebesgue a.q.N (colorAllowed a.geometry σ) ≠ ⊤
    exact ne_top_of_le_ne_top hT.measure_ne_top (measure_mono hsub)

theorem sector_memLp (a : Contrib.CMM.Application) (ha : a.Valid) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    MemLp (fun p : Start a.q.N × Start a.q.N => (a.sector u σ p.1 p.2 : ℂ))
      2 ((a.geometry.law.restrict (colorAllowed a.geometry σ)).prod
        (a.geometry.law.restrict (colorAllowed a.geometry σ))) := by
  let : IsFiniteMeasure (a.geometry.law.restrict (colorAllowed a.geometry σ)) :=
    sector_law_finite a ha σ
  obtain ⟨C, _, hC⟩ := sector_uniform_bound a u σ
  exact MemLp.of_bound (measurable_sector a ha u σ).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun p => hC p.1 p.2)

end SFLean.Full.W.CMM08
