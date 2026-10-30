module

public import SFLean.W.AMM29.Measurable
public import SFLean.W.AFD09.WeightSymmetry
public import SFLean.W.MGX067.BridgeReversal

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID20

open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths
open SFLean.Full.W.F2SAN005 (assemblePaths)

def sectorWeight (a : Application) (W : R3 → ℝ) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) (w : Fin a.q.N → Path 1) : ℝ≥0∞ :=
  {w : Fin a.q.N → Path 1 | ∀ t : Time, assemblePaths a.q.N w t ∈
    @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ}.indicator
      (fun w => ENNReal.ofReal (Real.exp
        (-u * sectorGap a.pathJob.geometry σ + u * timePotential W (assemblePaths a.q.N w)))) w

theorem measurable_sectorWeight (a : Application) (ha : a.Valid)
    (W : R3 → ℝ) (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (σ : Assignment a.q.N (a.nstar + 1)) :
    Measurable (sectorWeight a W u σ) := by
  have hs : MeasurableSet {w : Fin a.q.N → Path 1 | ∀ t : Time,
      (fun i => canonical (SFLean.Full.Contrib.SUPT.native a.q).geometry (w i t 0)) ∈
        @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ} :=
    SFLean.Full.W.F2SAN005.measurable_colorSurvival a.pathJob ha.2.2 σ
  have he : {w : Fin a.q.N → Path 1 | ∀ t : Time, assemblePaths a.q.N w t ∈
      @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ} =
    {w : Fin a.q.N → Path 1 | ∀ t : Time,
      (fun i => canonical (SFLean.Full.Contrib.SUPT.native a.q).geometry (w i t 0)) ∈
        @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ} := by
    ext w
    exact forall_congr' (fun t =>
      (SFLean.Full.W.F2SAN005.colorAllowed_canonical a.pathJob σ _).symm)
  exact (((measurable_const.add
    ((SFLean.Full.W.AMM29.measurable_timePotential _ W hW.1 hW.2.1).const_mul u)).exp).ennreal_ofReal).indicator (he ▸ hs)

theorem mixedFieldKernel_weight (a : Application) (ha : a.Valid)
    (W : R3 → ℝ) (u : ℝ) (σ : Assignment a.q.N (a.nstar + 1))
    (X Y : Start a.q.N) :
    mixedFieldKernel a W u σ X Y =
      ∫⁻ w, sectorWeight a W u σ w ∂Measure.pi (fun i =>
        freeBridge (SFLean.Full.Contrib.SUPT.native a.q).geometry 1
          (kineticCoefficient 3 σ i * u) (fun _ => X i) (fun _ => Y i)) := by
  classical
  have hs : MeasurableSet {w : Fin a.q.N → Path 1 | ∀ t : Time,
      (fun i => canonical (SFLean.Full.Contrib.SUPT.native a.q).geometry (w i t 0)) ∈
        @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ} :=
    SFLean.Full.W.F2SAN005.measurable_colorSurvival a.pathJob ha.2.2 σ
  rw [mixedFieldKernel, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro w
  have hh : (∀ t : Time,
      (fun i => canonical (SFLean.Full.Contrib.SUPT.native a.q).geometry (w i t 0)) ∈
        @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ) ↔
      ∀ t : Time, assemblePaths a.q.N w t ∈ @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ :=
    forall_congr' (fun t => SFLean.Full.W.F2SAN005.colorAllowed_canonical a.pathJob σ _)
  simp only [sectorWeight, Set.indicator_apply, Set.mem_ofPred_eq, hh]
  split_ifs
  · rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  · rfl

def prefixPaths {N : ℕ} (s t : Duration) (w : Fin N → Path 1) : Fin N → Path 1 :=
  fun i => (splitEuclidean 1 s t (w i)).2.1

def suffixPaths {N : ℕ} (s t : Duration) (w : Fin N → Path 1) : Fin N → Path 1 :=
  fun i => (splitEuclidean 1 s t (w i)).2.2

theorem assemble_prefix {N : ℕ} (s t : Duration) (w : Fin N → Path 1) :
    assemblePaths N (prefixPaths s t w) = (splitEuclidean N s t (assemblePaths N w)).2.1 := rfl

theorem assemble_suffix {N : ℕ} (s t : Duration) (w : Fin N → Path 1) :
    assemblePaths N (suffixPaths s t w) = (splitEuclidean N s t (assemblePaths N w)).2.2 := rfl

theorem sectorWeight_split (a : Application) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (s t : Duration) (σ : Assignment a.q.N (a.nstar + 1)) (w : Fin a.q.N → Path 1) :
    sectorWeight a W (s.val + t.val) σ w =
      sectorWeight a W s.val σ (prefixPaths s t w) *
        sectorWeight a W t.val σ (suffixPaths s t w) := by
  classical
  have hs := SFLean.Full.W.SLW031.split_allTimes_iff a.q.N
    (@colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ) s t (assemblePaths a.q.N w)
  have hp := SFLean.Full.W.AFD09.timePotential_split W hW.1 hW.2.1 s t
    (assemblePaths a.q.N w)
  simp only [← assemble_prefix, ← assemble_suffix] at hs hp
  simp only [sectorWeight, Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hh : ∀ u : Time, assemblePaths a.q.N w u ∈ @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ
  · have h := hs.mp hh
    simp only [hh, h.1, h.2, forall_true_iff, ite_true]
    rw [show -(s.val + t.val) * sectorGap a.pathJob.geometry σ +
      (s.val + t.val) * timePotential W (assemblePaths a.q.N w) =
      (-s.val * sectorGap a.pathJob.geometry σ +
        s.val * timePotential W (assemblePaths a.q.N (prefixPaths s t w))) +
      (-t.val * sectorGap a.pathJob.geometry σ +
        t.val * timePotential W (assemblePaths a.q.N (suffixPaths s t w))) by rw [hp]; ring,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  · rcases not_and_or.mp (mt hs.mpr hh) with h | h
    · simp only [hh, h, ite_false, zero_mul]
    · simp only [hh, h, ite_false, mul_zero]

theorem sectorWeight_reverse (a : Application) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (σ : Assignment a.q.N (a.nstar + 1)) (w : Fin a.q.N → Path 1) :
    sectorWeight a W u σ (fun i => SFLean.Full.W.MGX067.reversePath 1 (w i)) =
      sectorWeight a W u σ w := by
  classical
  have he : assemblePaths a.q.N (fun i => SFLean.Full.W.MGX067.reversePath 1 (w i)) =
      SFLean.Full.W.AFD09.reversePath (assemblePaths a.q.N w) := rfl
  have hs : (∀ t : Time,
      assemblePaths a.q.N (fun i => SFLean.Full.W.MGX067.reversePath 1 (w i)) t ∈
        @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ) ↔
      ∀ t : Time, assemblePaths a.q.N w t ∈ @colorAllowed R3 _ a.q.N (a.nstar + 1) a.pathJob.geometry σ := by
    constructor
    · intro h t
      simpa only [assemblePaths, SFLean.Full.W.MGX067.reversePath_apply,
        ContinuousMap.coe_mk, OAI.HardSphere.Wiener.reverseTime_reverse] using
        h (OAI.HardSphere.Wiener.reverseTime t)
    · intro h t
      exact h (OAI.HardSphere.Wiener.reverseTime t)
  simp only [sectorWeight, Set.indicator_apply, Set.mem_ofPred_eq]
  simp only [hs]
  simp only [he, SFLean.Full.W.AFD09.timePotential_reverse W hW.1 hW.2.1]

end SFLean.Full.W.RESID20
