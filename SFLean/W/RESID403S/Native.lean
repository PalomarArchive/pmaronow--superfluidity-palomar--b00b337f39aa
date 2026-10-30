module

public import SFLean.W.RESID403S.Cube
public import SFLean.Full.Contrib.RESID4.Native

@[expose] public section

noncomputable section
open MeasureTheory Set Function
open scoped ContDiff BigOperators

namespace SFLean.Full.W.RESID403S
open SFLean.Full.Thermal.Energy (Point CubeJet CubeScalar cubeLaw cubeH1 Direction)
open SFLean.Full.Defs.Paths (Start R3)
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Operators (FormJet)
open SFLean.Full.Contrib.RESID309
open SFLean.Full.W.RESID307

theorem native_graph_coordinates (a : PathJob) (hN : 0 < a.q.N)
    (σ : Assignment a.q.N (a.nstar + 1))
    (c : Point) (l : ℝ) (hl : 0 < l) (ν : Measure (Start a.q.N))
    (he : MeasurePreserving (configurationChart a.q.N) (cubeLaw a.q.N c l) ν)
    (hS : MeasurableSet (colorAllowed a.geometry σ))
    (U : Set (Start a.q.N)) (hU : IsOpen U) (hae : ∀ᵐ x ∂ν, x ∈ U)
    (hq : ∀ x ∈ U, (fun i => (pathCharts a).project (x i)) = x)
    (n : ℕ) (hn : 0 < n) :
    ∃ F : FormJet (Lp ℂ 2 (ν.restrict (colorAllowed a.geometry σ)))
        (Direction a.q.N) →L[ℂ] (Fin (n ^ (a.q.N * 3)) → ℂ),
      ∀ z ∈ nativeSmoothGraph a σ (ν.restrict (colorAllowed a.geometry σ)),
        ‖z none‖ ^ 2 ≤ l ^ 2 / (n : ℝ) ^ 2 *
          (∑ p, ‖z (some p)‖ ^ 2) + ∑ j, ‖F z j‖ ^ 2 := by
  let : NeZero a.q.N := ⟨by omega⟩
  let J := chartScalar (configurationChart a.q.N) ν he (colorAllowed a.geometry σ) hS
  let R := cubeJetMap J
  refine ⟨(cubeCoordinates a.q.N c hl n).comp R, ?_⟩
  intro z hz
  have hcore : R z ∈ cubeH1 a.q.N c l := by
    rcases hz with ⟨f, hs, _hc, hsupp, hf, hd, rfl⟩
    have hdf : ∀ p : Direction a.q.N, MemLp
        (fun x => fderiv ℝ
          (fun y : Start a.q.N => f (fun i => Thermal.Slab.canonical a.q.geometry (y i))) x
          (configurationChart a.q.N (Pi.single p.1 (Pi.single p.2 1))))
        2 (ν.restrict (colorAllowed a.geometry σ)) := by
      intro p
      rw [← nativeDerivative_chart]
      exact hd p
    convert chartJet_mem_cube (configurationChart a.q.N) ν he
      (colorAllowed a.geometry σ) U hS hU hae
      (fun x i => Thermal.Slab.canonical a.q.geometry (x i)) hq f hs hsupp hf hdf using 1
    congr 2
    funext p
    cases p with
    | none => rfl
    | some p =>
      exact MemLp.toLp_congr (hd p) (hdf p)
        (Filter.Eventually.of_forall fun x => congrFun (nativeDerivative_chart a f p) x)
  have hb := cubeCoordinates_bound c hl hn (R z) hcore
  change ‖J (z none)‖ ^ 2 ≤ l ^ 2 / (n : ℝ) ^ 2 *
    (∑ p, ‖J (z (some p))‖ ^ 2) + ∑ j, ‖cubeCoordinates a.q.N c hl n (R z) j‖ ^ 2 at hb
  simpa only [J.norm_map, ContinuousLinearMap.comp_apply] using hb

theorem native_cell_of_chart (a : Contrib.CMM.Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1))
    (c : Point) (l : ℝ) (hl : 0 < l) (ν : Measure (Start a.q.N))
    (he : MeasurePreserving (configurationChart a.q.N) (cubeLaw a.q.N c l) ν)
    (hμ : a.geometry.law.restrict (colorAllowed a.geometry σ) =
      ν.restrict (colorAllowed a.geometry σ))
    (hS : MeasurableSet (colorAllowed a.geometry σ))
    (U : Set (Start a.q.N)) (hU : IsOpen U) (hae : ∀ᵐ x ∂ν, x ∈ U)
    (hq : ∀ x ∈ U, (fun i => (pathCharts a).project (x i)) = x) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ F : SectorJet (d := 3) a.geometry σ →L[ℂ] (Fin (n ^ (3 * a.q.N)) → ℂ),
        ∀ z ∈ sectorSmoothCore a.geometry (pathCharts a) σ,
          ‖z none‖ ^ 2 ≤ C / (n : ℝ) ^ 2 * regularizedValue a σ z +
            ∑ j, ‖F z j‖ ^ 2 := by
  refine ⟨l ^ 2, sq_pos_of_pos hl, ?_⟩
  intro n hn
  have hc := native_graph_coordinates a ha.2.1.2.1 σ c l hl ν he hS U hU hae hq n hn
  rw [← hμ, nativeSmoothGraph_eq_core] at hc
  rw [Nat.mul_comm a.q.N 3] at hc
  obtain ⟨F, hF⟩ := hc
  refine ⟨F, ?_⟩
  intro z hz
  have hg : (∑ p : Fin a.q.N × Fin 3, ‖z (some p)‖ ^ 2) ≤ regularizedValue a σ z := by
    rw [Fintype.sum_prod_type]
    have hb := F2SAN001.sectorJetKinetic_bounds a.geometry 3 (by norm_num) σ z
    have heq := F2SAN001.sectorJet_shift_eq a.geometry 3 σ z
    change regularizedValue a σ z = _ at heq
    rw [heq]
    exact hb.1.trans (le_add_of_nonneg_right (sq_nonneg _))
  exact (hF z hz).trans (add_le_add
    (mul_le_mul_of_nonneg_left hg (by positivity)) le_rfl)

theorem NativeCellEstimateStatement_holds :
    SFLean.Full.Contrib.RESID4.NativeCellEstimateStatement := by
  intro a ha σ
  cases hgeo : a.q.geometry with
  | torus L =>
    apply native_cell_of_chart a ha σ 0 L.val L.property
      (SFLean.Full.Defs.Paths.startLaw a.q.N L) (configurationChart_torus a.q.N L)
      _ (AMM18.native_colorAllowed_open a ha σ).measurableSet
      (AMM18.openCube a.q.N L) (AMM18.openCube_open a.q.N L) (AMM18.openCube_ae a.q.N L)
    · intro x hx
      change (fun i => Thermal.Slab.canonical a.q.geometry (x i)) = x
      rw [hgeo]
      exact AMM18.canonical_eq_of_mem_cube (AMM18.openCube_subset _ _ hx)
    · change (Thermal.Slab.positionLaw a.q.geometry a.q.N).restrict _ = _
      rw [hgeo]
      rfl
  | container U =>
    obtain ⟨c, l, hl, hsub⟩ := native_sector_subset_chartCube a ha U hgeo σ
    have hS := (AMM18.native_colorAllowed_open a ha σ).measurableSet
    apply native_cell_of_chart a ha σ c l hl
      ((SFLean.Full.Defs.Paths.configurationLebesgue a.q.N).restrict (chartCube a.q.N c l))
      (configurationChart_cube a.q.N c l) _ hS univ isOpen_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _)
    · intro x _
      change (fun i => Thermal.Slab.canonical a.q.geometry (x i)) = x
      rw [hgeo]
      rfl
    · change (Thermal.Slab.positionLaw a.q.geometry a.q.N).restrict _ = _
      rw [hgeo, Thermal.Slab.positionLaw, Measure.restrict_restrict hS,
        inter_eq_left.mpr hsub]

end SFLean.Full.W.RESID403S
