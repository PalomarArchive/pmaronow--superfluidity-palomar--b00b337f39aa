module

public import SFLean.W.NIX007.CenteredCube
public import SFLean.W.NIX008.EuclideanVolumeTransfer
public import SFLean.W.NIX009.Geometry
public import SFLean.W.NIX033.CutoffMetric
public import SFLean.W.NIX034.WeakCalculus
public import SFLean.W.NIX038.Regularity

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.CC01.Mult
open SFLean.Full.Operators SFLean.Full.Normal

theorem cutoff_function_lipschitz (n : ℕ) (L : Length) {a : ℝ}
    (ha : 0 < a) (i : Fin n) : ∃ K : ℝ≥0, LipschitzWith K
      (fun Z : Configuration (n + 1) L => cutoff a (torusDistance L (Z 0) (Z i.succ))) := by
  let E : ℝ≥0 := (Fintype.card (Fin 3) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  have he (j : Fin (n + 1)) : LipschitzWith E
      (fun Z : Configuration (n + 1) L => WithLp.toLp 2 (Z j)) := by
    have hj : LipschitzWith 1 (fun Z : Configuration (n + 1) L => Z j) :=
      LipschitzWith.eval j
    convert! (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 3 => AddCircle L.val)).comp hj
      using 1
    simp only [mul_one, E]
  have hd := LipschitzWith.dist.comp ((he 0).prodMk (he i.succ))
  refine ⟨⟨a⁻¹, inv_nonneg.mpr ha.le⟩ * (2 * max E E), ?_⟩
  convert! (NIX033.cutoff_lipschitz ha).comp hd using 1
  ext Z
  exact congrArg (cutoff a) (NIX033.torusDistance_as_dist L (Z 0) (Z i.succ))

theorem raw_function_lipschitz (n : ℕ) (L : Length) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ≥0, LipschitzWith K (rawFunction n L a) := by
  classical
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [rawFunction, rawOrbital, nearestCutoff]
  | succ m =>
    choose K hK using cutoff_function_lipschitz (m + 1) L ha
    have hmin := NIX034.finite_minimum_lipschitz _ K hK
    have hc := (Complex.isometry_ofReal.lipschitzWith_iff _).mpr hmin
    let c : ℂ := ((Real.sqrt (L.val ^ 3))⁻¹ : ℝ)
    refine ⟨‖c‖₊ * ∑ i, K i, ?_⟩
    have hs := (lipschitzWith_smul (β := ℂ) c).comp hc
    have hrfun : rawFunction (m + 1) L a = fun Z => c *
        ((sInf (Set.range (fun i : Fin (m + 1) =>
          cutoff a (torusDistance L (Z 0) (Z i.succ)))) : ℝ) : ℂ) := by
      funext Z
      simp [rawFunction, rawOrbital, nearestCutoff, tailConfiguration, c]
    rw [hrfun]
    simpa only [Function.comp_def, smul_eq_mul] using hs

theorem orbital_mass : OrbitalMassStatement :=
  NIX009.OrbitalMassAssemblyStatement_holds NIX009.TorusVolumeStatement_holds
    (NIX008.EuclideanVolumeTransferStatement_holds NIX007.CenteredCubeStatement_holds).1

theorem orbital_function_lipschitz (n : ℕ) (L : Length) {a : ℝ}
    (ha : 0 < a) (he : exclusion n L a < 1) :
    ∃ K : ℝ≥0, LipschitzWith K (orbitalFunction n L a) := by
  obtain ⟨K, hK⟩ := raw_function_lipschitz n L ha
  exact NIX038.orbitalFunction_lipschitz orbital_mass ha he hK

end SFLean.Full.W.CC01.Mult
