module

public import SFLean.W.NIX023.Weak

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.NIX023

open SFLean.Full.Operators SFLean.Full.Normal

theorem smooth_bounds {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ∞ (fun Y : Lift N => f (project N L Y))) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ Z, ‖f Z‖ ≤ B) ∧
      ∀ p Z, ‖torusDerivative N L f p Z‖ ≤ B := by
  let F : C(Configuration N L, ℂ) :=
    ⟨f, OAI.HardSphere.continuous_of_continuous_lift hf.continuous⟩
  let D : Direction N → C(Configuration N L, ℂ) := fun p =>
    ⟨torusDerivative N L f p, OAI.HardSphere.continuous_coordDerivative hf p⟩
  refine ⟨‖F‖ + ∑ p, ‖D p‖, add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    fun Z => (F.norm_coe_le_norm Z).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)), ?_⟩
  intro p Z
  exact ((D p).norm_coe_le_norm Z).trans
    ((Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) => norm_nonneg (D q))
      (Finset.mem_univ p)).trans (le_add_of_nonneg_left (norm_nonneg F)))

theorem derivative_le_lipschitz {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    {K : ℝ≥0} (hf : LipschitzWith K (fun Y : Lift N => f (project N L Y)))
    (p : Direction N) (Z : Configuration N L) : ‖torusDerivative N L f p Z‖ ≤ K := by
  unfold torusDerivative
  calc
    _ ≤ ‖fderiv ℝ (fun Y : Lift N => f (project N L Y)) (representative N L Z)‖ *
        ‖Pi.single p.1 (Pi.single p.2 1)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (fun Y : Lift N => f (project N L Y)) (representative N L Z)‖ := by
      simp only [Pi.norm_single, norm_one, mul_one]
    _ ≤ K := norm_fderiv_le_of_lipschitz ℝ hf

theorem product_bounds {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ∞ (fun Y : Lift N => f (project N L Y)))
    (g : ℕ → Configuration N L → ℂ)
    (hg : ∀ i, ContDiff ℝ ∞ (fun Y : Lift N => g i (project N L Y)))
    (C : ℝ≥0) (hC : ∀ i, LipschitzWith C (fun Y : Lift N => g i (project N L Y)))
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ i Z, ‖g i Z‖ ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i,
      (∀ Z, ‖f Z * g i Z‖ ≤ R) ∧ ∀ p Z,
        ‖torusDerivative N L (fun X => f X * g i X) p Z‖ ≤ R := by
  obtain ⟨A, hA, hAf, hAd⟩ := smooth_bounds hf
  let R := A * B + (A * (C : ℝ) + B * A)
  have hR : 0 ≤ R := add_nonneg (mul_nonneg hA hB)
    (add_nonneg (mul_nonneg hA C.coe_nonneg) (mul_nonneg hB hA))
  refine ⟨R, hR, fun i => ⟨?_, ?_⟩⟩
  · intro Z
    rw [norm_mul]
    exact (mul_le_mul (hAf Z) (hbound i Z) (norm_nonneg _) hA).trans
      (le_add_of_nonneg_right (add_nonneg (mul_nonneg hA C.coe_nonneg) (mul_nonneg hB hA)))
  · intro p Z
    have hd := congrFun (OAI.HardSphere.coordDerivative_mul
      (hf.differentiable (by simp)) ((hg i).differentiable (by simp)) p) Z
    change torusDerivative N L (fun X => f X * g i X) p Z =
      f Z * torusDerivative N L (g i) p Z + g i Z * torusDerivative N L f p Z at hd
    rw [hd]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (hAf Z) (derivative_le_lipschitz (hC i) p Z) (norm_nonneg _) hA
    have h2 := mul_le_mul (hbound i Z) (hAd p Z) (norm_nonneg _) hB
    exact (add_le_add h1 h2).trans (le_add_of_nonneg_left (mul_nonneg hA hB))

def smoothJet {N : ℕ} {L : Length} (f : Configuration N L → ℂ)
    (hf : ContDiff ℝ ∞ (fun Y : Lift N => f (project N L Y))) : TorusJet N L :=
  makeJet ((smooth_memLp hf).toLp f)
    (fun p => (smooth_derivative_memLp hf p).toLp (torusDerivative N L f p))

theorem smoothJet_core {n : ℕ} {L : Length} {a : ℝ} {f : Configuration (n + 1) L → ℂ}
    (hf : ContDiff ℝ ∞ (fun Y : Lift (n + 1) => f (project (n + 1) L Y)))
    (hs : tsupport f ⊆ torusAllowed (n + 1) L a)
    (hσ : ∀ (σ : Equiv.Perm (Fin n)) Z, f (oldPermute σ Z) = f Z) :
    smoothJet f hf ∈ distinguishedSmoothJets n L a :=
  ⟨f, hf, HasCompactSupport.of_compactSpace _, hs, hσ,
    smooth_memLp hf, smooth_derivative_memLp hf, rfl⟩

theorem smoothJet_bound {N : ℕ} {L : Length} (f : ℕ → Configuration N L → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (fun Y : Lift N => f i (project N L Y)))
    (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ i, (∀ Z, ‖f i Z‖ ≤ R) ∧ ∀ p Z, ‖torusDerivative N L (f i) p Z‖ ≤ R) :
    ∃ C : ℝ, ∀ i, ‖smoothJet (f i) (hf i)‖ ≤ C := by
  letI := torusLaw_finite N L
  let B : ℝ := (measureUnivNNReal (torusLaw N L) : ℝ) ^ ((2 : ℝ≥0∞).toReal⁻¹) * R
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) hR
  have hv {g : Configuration N L → ℂ} (hg : MemLp g 2 (torusLaw N L))
      (h : ∀ Z, ‖g Z‖ ≤ R) : ‖hg.toLp g‖ ≤ B := by
    apply Lp.norm_le_of_ae_bound hR
    filter_upwards [hg.coeFn_toLp] with Z hZ
    rw [hZ]
    exact h Z
  refine ⟨Real.sqrt (∑ _ : Option (Direction N), B ^ 2), fun i => ?_⟩
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro p _
  have hh : ‖(smoothJet (f i) (hf i)) p‖ ≤ B := by
    cases p with
    | none => exact hv (smooth_memLp (hf i)) (hb i).1
    | some p => exact hv (smooth_derivative_memLp (hf i) p) ((hb i).2 p)
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2

end SFLean.Full.W.NIX023
