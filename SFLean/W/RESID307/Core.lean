module

public import SFLean.W.RESID307.Geometry
public import SFLean.Full.Contrib.CMM07.SpectralGaps

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff

namespace SFLean.Full.W.RESID307
open SFLean.Full.Operators (FormJet HasCompactFormEmbedding)
open SFLean.Full.Thermal.Energy (Point Config cubeLaw)
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Start)

def nativeSmoothGraph (a : PathJob) (σ : Assignment a.q.N (a.nstar + 1))
    (μ : Measure (Start a.q.N)) :
    Set (FormJet (Lp ℂ 2 μ) (Fin a.q.N × Fin 3)) :=
  {z | ∃ f : Start a.q.N → ℂ,
    ContDiff ℝ ∞ (fun y : Start a.q.N => f (fun i => (pathCharts a).project (y i))) ∧
    HasCompactSupport f ∧ tsupport f ⊆ colorAllowed a.geometry σ ∧
    ∃ hf : MemLp f 2 μ, ∃ hg : ∀ p, MemLp (liftedDerivative (pathCharts a) f p) 2 μ,
      z = WithLp.toLp 2 (fun p => match p with
        | none => hf.toLp f
        | some j => (hg j).toLp (liftedDerivative (pathCharts a) f j))}

theorem nativeSmoothGraph_eq_core (a : PathJob)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    nativeSmoothGraph a σ (a.geometry.law.restrict (colorAllowed a.geometry σ)) =
      sectorSmoothCore a.geometry (pathCharts a) σ := by
  ext z
  constructor <;> rintro ⟨f, hs, hc, ht, hf, hg, heq⟩ <;>
    refine ⟨f, hs, hc, ht, hf, hg, heq.trans ?_⟩ <;>
    apply PiLp.ext <;> intro p <;> cases p <;> rfl

theorem nativeDerivative_chart (a : PathJob) (f : Start a.q.N → ℂ)
    (p : Fin a.q.N × Fin 3) :
    liftedDerivative (pathCharts a) f p = fun x =>
      fderiv ℝ (fun y : Start a.q.N =>
        f (fun i => Thermal.Slab.canonical a.q.geometry (y i))) x
        (configurationChart a.q.N (Pi.single p.1 (Pi.single p.2 1))) := by
  funext x
  rw [configurationChart_single]
  rfl

theorem native_compact_of_chart (a : PathJob)
    (σ : Assignment a.q.N (a.nstar + 1))
    (c : Point) (l : ℝ) (hl : 0 < l) (ν : Measure (Start a.q.N))
    (he : MeasurePreserving (configurationChart a.q.N) (cubeLaw a.q.N c l) ν)
    (hμ : a.geometry.law.restrict (colorAllowed a.geometry σ) =
      ν.restrict (colorAllowed a.geometry σ))
    (hS : MeasurableSet (colorAllowed a.geometry σ))
    (U : Set (Start a.q.N)) (hU : IsOpen U) (hae : ∀ᵐ x ∂ν, x ∈ U)
    (hq : ∀ x ∈ U, (fun i => (pathCharts a).project (x i)) = x) :
    HasCompactFormEmbedding (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) := by
  have hlin : ∃ Q : Submodule ℂ (SectorJet (d := 3) a.geometry σ),
      (Q : Set _) = closure (sectorSmoothCore a.geometry (pathCharts a) σ) :=
    ⟨F2SAN001.sectorClosedJets a.geometry (pathCharts a) σ,
      F2SAN001.sectorClosedJets_carrier a.geometry (pathCharts a) σ⟩
  rw [← nativeSmoothGraph_eq_core a σ] at hlin ⊢
  change ∃ Q : Submodule ℂ (FormJet
    (Lp ℂ 2 (a.geometry.law.restrict (colorAllowed a.geometry σ))) (Fin a.q.N × Fin 3)),
    (Q : Set _) = closure (nativeSmoothGraph a σ
      (a.geometry.law.restrict (colorAllowed a.geometry σ))) at hlin
  change HasCompactFormEmbedding (closure (nativeSmoothGraph a σ
    (a.geometry.law.restrict (colorAllowed a.geometry σ))))
  rw [hμ] at hlin ⊢
  obtain ⟨Q, hQ⟩ := hlin
  let J := chartScalar (configurationChart a.q.N) ν he (colorAllowed a.geometry σ) hS
  apply compactEmbedding_of_cube _ Q hQ c l hl (cubeJetMap J)
  · rintro z ⟨f, hs, _hc, hsupp, hf, hd, rfl⟩
    have hdf : ∀ p : Fin a.q.N × Fin 3, MemLp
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
        (Eventually.of_forall fun x => congrFun (nativeDerivative_chart a f p) x)
  · intro u
    exact J.norm_map _
  · intro u p
    exact J.norm_map _

theorem native_core_compact_torus (a : PathJob) (ha : a.Valid)
    (L : SFLean.Full.Defs.Paths.Length) (hgeo : a.q.geometry = .torus L)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    HasCompactFormEmbedding (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) := by
  apply native_compact_of_chart a σ 0 L.val L.property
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

theorem native_core_compact_container (a : PathJob) (ha : a.Valid)
    (U : Set R3) (hgeo : a.q.geometry = .container U)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    HasCompactFormEmbedding (closure (sectorSmoothCore a.geometry (pathCharts a) σ)) := by
  obtain ⟨c, l, hl, hsub⟩ := native_sector_subset_chartCube a ha U hgeo σ
  have hS := (AMM18.native_colorAllowed_open a ha σ).measurableSet
  apply native_compact_of_chart a σ c l hl
    ((SFLean.Full.Defs.Paths.configurationLebesgue a.q.N).restrict (chartCube a.q.N c l))
    (configurationChart_cube a.q.N c l) _ hS univ isOpen_univ
    (Eventually.of_forall fun _ => mem_univ _)
  · intro x _
    change (fun i => Thermal.Slab.canonical a.q.geometry (x i)) = x
    rw [hgeo]
    rfl
  · change (Thermal.Slab.positionLaw a.q.geometry a.q.N).restrict _ = _
    rw [hgeo, Thermal.Slab.positionLaw, Measure.restrict_restrict hS,
      inter_eq_left.mpr hsub]

theorem NativeCoreCompactEmbeddingStatement_holds :
    SFLean.Full.Contrib.CMM07.NativeCoreCompactEmbeddingStatement := by
  intro a ha σ
  cases hgeo : a.q.geometry with
  | torus L => exact native_core_compact_torus a ha L hgeo σ
  | container U => exact native_core_compact_container a ha U hgeo σ

end SFLean.Full.W.RESID307
