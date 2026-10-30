module

public import SFLean.W.RESID406S.Weights
public import SFLean.W.CMM25.Geometry

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID406S
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib
open SFLean.Full.Contrib.SUPT

theorem fieldTime_integrable {N : ℕ} (W : R3 → ℝ) (hW : Measurable W)
    (hb : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (x : ContainerPath N) :
    Integrable (fun u => ∑ i, W (x u i)) Fix2.OP.timeLaw := by
  let : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨RESID310.timeLaw_univ⟩
  exact Integrable.of_bound (Finset.measurable_sum _ fun i _ =>
    hW.comp (by fun_prop)).aestronglyMeasurable N
    (Filter.Eventually.of_forall fun u => AFD09.field_sum_bound W hb (x u))

theorem potentialTime_eq (a : CMM.Application) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (x : ContainerPath a.q.N) :
    (∫ u, RESID406.potential a W σ (x u) ∂Fix2.OP.timeLaw) =
      sectorGap a.geometry σ - Thermal.Slab.timePotential W x := by
  let : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨RESID310.timeLaw_univ⟩
  unfold RESID406.potential
  rw [integral_sub (integrable_const _) (fieldTime_integrable W hW.1 hW.2.1 x),
    integral_const, measureReal_def, RESID310.timeLaw_univ, ENNReal.toReal_one, one_smul,
    timePotential_eq W hW.1 hW.2.1 x]

theorem euclidean_pathWeight (a : CMM.Application) (U : Set R3)
    (hgeo : a.q.geometry = .container U) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N)
    (w : Direction a.q.N → Noise) :
    BHYP.pathWeight (RESID310.flatAllowed a σ) (RESID406.euclideanPotential a W σ) t
      (BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
        (RESID310.flatten a.q.N X) (RESID310.flatten a.q.N Y) w) =
      pathWeight a W σ t (mixedPaths a.q.N t (colorCoefficients σ) X Y w) := by
  have hs : (∀ u, BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
      (RESID310.flatten a.q.N X) (RESID310.flatten a.q.N Y) w u ∈
        RESID310.flatAllowed a σ) ↔
      mixedPaths a.q.N t (colorCoefficients σ) X Y w ∈ survivingPaths a σ := by
    simp only [RESID310.flatAllowed, mem_preimage, RESID310.bridgePoint_unflatten,
      survivingPaths, hgeo, Thermal.Slab.canonical, mem_ofPred_eq]
  have hv : (fun u => RESID406.euclideanPotential a W σ
      (BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
        (RESID310.flatten a.q.N X) (RESID310.flatten a.q.N Y) w u)) =
      fun u => RESID406.potential a W σ (mixedPaths a.q.N t (colorCoefficients σ) X Y w u) := by
    funext u
    unfold RESID406.euclideanPotential
    rw [RESID310.bridgePoint_unflatten]
  unfold BHYP.pathWeight pathWeight
  rw [hv, potentialTime_eq a W hW σ]
  split_ifs with h
  · rw [indicator_of_mem (hs.mp h)]
    congr 1
    ring
  · rw [indicator_of_notMem (fun hx => h (hs.mpr hx))]

theorem representative_bridge (a : CMM.Application) (L : Length)
    (hgeo : a.q.geometry = .torus L) (σ : Assignment a.q.N (a.nstar + 1))
    (t : Duration) (X Y : Start a.q.N) (w : Direction a.q.N → Noise) (u : Time) :
    RESID311.representative a.q.N L (BHYP.periodicProject (Direction a.q.N) L
      (fun p => BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
        (WSFK.flatStart X) (WSFK.flatStart Y) w u p)) =
      fun i => Thermal.Slab.canonical a.q.geometry
        (mixedPaths a.q.N t (colorCoefficients σ) X Y w u i) := by
  rw [hgeo]
  funext i
  ext c
  change (QuotientAddGroup.equivIcoMod L.property 0
    ((BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
      (WSFK.flatStart X) (WSFK.flatStart Y) w u (i,c) : ℝ) : AddCircle L.val)).val =
    (QuotientAddGroup.equivIcoMod L.property 0
      (((mixedPaths a.q.N t (colorCoefficients σ) X Y w u i) c : ℝ) : AddCircle L.val)).val
  rw [WSFK.mixed_bridgePoint σ t X Y w u i c]

theorem periodic_pathWeight (a : CMM.Application) (L : Length)
    (hgeo : a.q.geometry = .torus L) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : Duration) (X Y : Start a.q.N)
    (w : Direction a.q.N → Noise) :
    BHYP.pathWeight (RESID311.allowed a L σ) (RESID406.periodicPotential a W L σ) t
      (fun u => BHYP.periodicProject (Direction a.q.N) L
        (fun p => BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
          (WSFK.flatStart X) (WSFK.flatStart Y) w u p)) =
      pathWeight a W σ t (mixedPaths a.q.N t (colorCoefficients σ) X Y w) := by
  have hs : (∀ u, BHYP.periodicProject (Direction a.q.N) L
      (fun p => BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
        (WSFK.flatStart X) (WSFK.flatStart Y) w u p) ∈ RESID311.allowed a L σ) ↔
      mixedPaths a.q.N t (colorCoefficients σ) X Y w ∈ survivingPaths a σ := by
    simp only [RESID311.allowed, mem_preimage, representative_bridge a L hgeo σ,
      survivingPaths, mem_ofPred_eq]
  have hv : (fun u => RESID406.periodicPotential a W L σ
      (BHYP.periodicProject (Direction a.q.N) L
        (fun p => BHYP.bridgePoint (Direction a.q.N) (WSFK.flatRates σ) t
          (WSFK.flatStart X) (WSFK.flatStart Y) w u p))) =
      fun u => RESID406.potential a W σ (mixedPaths a.q.N t (colorCoefficients σ) X Y w u) := by
    funext u
    unfold RESID406.periodicPotential RESID406.potential
    rw [representative_bridge a L hgeo σ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact CMM25.boundedField_canonical hW _
  unfold BHYP.pathWeight pathWeight
  rw [hv, potentialTime_eq a W hW σ]
  split_ifs with h
  · rw [indicator_of_mem (hs.mp h)]
    congr 1
    ring
  · rw [indicator_of_notMem (fun hx => h (hs.mpr hx))]

end SFLean.Full.W.RESID406S
