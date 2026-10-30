module

public import SFLean.W.DEDUP201.Transport

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.DEDUP201
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

theorem torusSlab_definition (N : ℕ) (L : Length) (r : ℝ) (β t : Duration)
    (h : 2*t.val < β.val) :
    SFLean.Full.Challenge.V2.Stiffness.torusSlab N L r β t h =
      (SFLean.Full.Defs.Paths.partition N L r β)⁻¹ •
        (torusLebesgue N L).bind (fun X => (torusLebesgue N L).bind (fun Y =>
          symmetrizedKernel N L r
            (SFLean.Full.Challenge.V2.Stiffness.remainderTime β t h) Y X •
          (torusBridge N L (SFLean.Full.Challenge.V2.Stiffness.twice t)
            (representative N L X) (representative N L Y)).restrict (survives N L r))) := by
  rfl

attribute [local irreducible] torusBridge symmetrizedKernel

def quotientDensity (N : ℕ) (L : Length) (r v : ℝ) (Z : ℝ≥0∞)
    (x : ConfigurationPath N L) : ℝ≥0∞ :=
  Z⁻¹ * symmetrizedKernel N L r (duration v) (x oneTime) (x zeroTime) *
    (survives N L r).indicator (fun _ => 1) x

theorem measurable_quotientDensity (N : ℕ) (L : Length) (r v : ℝ) (Z : ℝ≥0∞) :
    Measurable (quotientDensity N L r v Z) := by
  have he : Measurable (fun x : ConfigurationPath N L => (x oneTime, x zeroTime)) :=
    (ContinuousMap.measurable_eval oneTime).prodMk (ContinuousMap.measurable_eval zeroTime)
  exact (((FOX002.symmetrizedKernel_measurable N L r (duration v)).comp he).const_mul _).mul
    (measurable_const.indicator (SLW028.measurableSet_survives N L r))

theorem commonPaths_map_of_torus (q : Parameters) (L : Length)
    (hg : q.geometry = .torus L) :
    (commonPaths q).map (projectedPath q.N L) =
      (quotientMotion q.N L (delta q)).withDensity
        (quotientDensity q.N L (radius q) (beta q-delta q) (partition q)) := by
  have hp := (PATH024.continuous_projectedPath q.N L).measurable
  have hm : MeasurePreserving (projectedPath q.N L)
      (freeMotion q.geometry q.N (delta q)) (quotientMotion q.N L (delta q)) :=
    ⟨hp, by rw [hg]; exact freeMotion_map q.N L (delta q)⟩
  have hd : F2SAN006.commonDensity q = fun x =>
      quotientDensity q.N L (radius q) (beta q-delta q) (partition q)
        (projectedPath q.N L x) := by
    funext x
    unfold F2SAN006.commonDensity quotientDensity
    rw [hg, F2SAN006.symmetric_torus_project, F2SAN006.survival_torus]
    rfl
  change ((freeMotion q.geometry q.N (delta q)).withDensity
    (F2SAN006.commonDensity q)).map (projectedPath q.N L) = _
  rw [hd]
  exact PATH018.map_density hm (measurable_quotientDensity _ _ _ _ _)

theorem quotientMotion_density (N : ℕ) (L : Length) (r u v : ℝ) (Z : ℝ≥0∞) :
    (quotientMotion N L u).withDensity (quotientDensity N L r v Z) =
      Z⁻¹ • (torusLebesgue N L).bind (fun X => (torusLebesgue N L).bind (fun Y =>
        symmetrizedKernel N L r (duration v) Y X •
          (torusBridge N L (duration u) (representative N L X)
            (representative N L Y)).restrict (survives N L r))) := by
  let μ := torusLebesgue N L
  let S := survives N L r
  let B (p : Configuration N L × Configuration N L) :=
    torusBridge N L (duration u) (representative N L p.1) (representative N L p.2)
  let k (p : Configuration N L × Configuration N L) :=
    symmetrizedKernel N L r (duration v) p.2 p.1
  have hS : MeasurableSet S := SLW028.measurableSet_survives N L r
  have hB : Measurable B := SLW028.torusGas_bridge_family N L 1 (duration u)
  have hk : Measurable k := (FOX002.symmetrizedKernel_measurable N L r (duration v)).comp
    measurable_swap
  have hR : Measurable (fun p => (B p).restrict S) :=
    SLW028.measurable_measure_restrict hB hS
  have hW : Measurable (fun p => k p • (B p).restrict S) :=
    SLW028.measurable_measure_smul hk hR
  let := SLW028.sFinite_torusLebesgue N L
  have hM := SLW028.measurable_bind_family μ hB
  have hWM := SLW028.measurable_bind_family μ hW
  have hd := measurable_quotientDensity N L r v Z
  have hbridge (X Y : Configuration N L) :
      (B (X,Y)).withDensity (quotientDensity N L r v Z) =
        Z⁻¹ • (k (X,Y) • (B (X,Y)).restrict S) := by
    have he : ∀ᵐ x ∂B (X,Y), x zeroTime = X ∧ x oneTime = Y := by
      simpa only [B, PATH024.project_representative] using
        SLW028.torusBridge_endpoints N L (duration u)
          (representative N L X) (representative N L Y)
    have heq : quotientDensity N L r v Z =ᵐ[B (X,Y)]
        S.indicator (fun _ => Z⁻¹ * k (X,Y)) := by
      filter_upwards [he] with x hx
      change Z⁻¹ * symmetrizedKernel N L r (duration v) (x oneTime) (x zeroTime) *
        S.indicator (fun _ => 1) x = S.indicator (fun _ => Z⁻¹ * k (X,Y)) x
      rw [hx.1, hx.2]
      by_cases hs : x ∈ S
      · simp only [indicator_of_mem hs, mul_one]
        rfl
      · simp only [indicator_of_notMem hs, mul_zero]
    rw [withDensity_congr_ae heq, withDensity_indicator hS, withDensity_const, mul_smul]
  change (μ.bind (fun X => μ.bind (fun Y => B (X,Y)))).withDensity
    (quotientDensity N L r v Z) = Z⁻¹ • μ.bind (fun X => μ.bind
      (fun Y => k (X,Y) • (B (X,Y)).restrict S))
  rw [density_bind μ hM hd]
  have hinner (X : Configuration N L) :
      (μ.bind (fun Y => B (X,Y))).withDensity (quotientDensity N L r v Z) =
        Z⁻¹ • μ.bind (fun Y => k (X,Y) • (B (X,Y)).restrict S) := by
    have hrow : Measurable (fun Y => B (X,Y)) :=
      hB.comp (f := fun Y => (X,Y)) (measurable_const.prodMk measurable_id)
    have hwrow : Measurable (fun Y => k (X,Y) • (B (X,Y)).restrict S) :=
      hW.comp (f := fun Y => (X,Y)) (measurable_const.prodMk measurable_id)
    rw [density_bind μ hrow hd]
    simp_rw [hbridge]
    exact bind_const_smul μ hwrow Z⁻¹
  simp_rw [hinner]
  exact bind_const_smul μ hWM Z⁻¹

theorem duration_val (u : Duration) : duration u.val = u := by
  apply Subtype.ext
  simp [duration, u.property]

theorem commonPaths_torus_slab (q : Parameters) (L : Length)
    (hg : q.geometry = .torus L) (β t : Duration)
    (hb : beta q = β.val) (hd : delta q = 2*t.val) (h : 2*t.val < β.val) :
    (commonPaths q).map (projectedPath q.N L) =
      SFLean.Full.Challenge.V2.Stiffness.torusSlab q.N L (radius q) β t h := by
  have hβ : duration (beta q) = β := by rw [hb]; exact duration_val β
  have hδ : duration (delta q) = SFLean.Full.Challenge.V2.Stiffness.twice t := by
    rw [hd]
    exact duration_val (SFLean.Full.Challenge.V2.Stiffness.twice t)
  have hv : duration (beta q-delta q) =
      SFLean.Full.Challenge.V2.Stiffness.remainderTime β t h := by
    rw [hb, hd]
    exact duration_val (SFLean.Full.Challenge.V2.Stiffness.remainderTime β t h)
  have hZ : partition q = SFLean.Full.Defs.Paths.partition q.N L (radius q) β := by
    unfold SFLean.Full.Thermal.Slab.partition
    rw [hg, partitionAt_torus, hβ]
  rw [commonPaths_map_of_torus q L hg, quotientMotion_density, torusSlab_definition,
    hZ, hδ, hv]

theorem CommonSlabDictionaryStatement_holds :
    SFLean.Full.Contrib.AMM.CommonSlabDictionaryStatement := by
  intro s _ q hq
  have h : 2*q.t.val < q.T.val⁻¹ := hq.2.2.2.2.2.2.1
  change (commonPaths (SFLean.Full.Contrib.SUPT.native q)).map
    (projectedPath q.N (SFLean.Full.Contrib.SUPT.length q)) = _
  rw [SFLean.Full.Contrib.SUPT.slab, dite_eq_left h]
  exact commonPaths_torus_slab (SFLean.Full.Contrib.SUPT.native q)
    (SFLean.Full.Contrib.SUPT.length q) rfl
    (SFLean.Full.Challenge.V2.Stiffness.betaOf q.T) q.t rfl rfl h

end SFLean.Full.W.DEDUP201
