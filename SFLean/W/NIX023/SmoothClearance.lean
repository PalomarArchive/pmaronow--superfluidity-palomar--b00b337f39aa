module

public import SFLean.W.NIX023.Average
public import SFLean.W.NIX023.Bounds
public import SFLean.W.NIX023.Domain
public import SFLean.W.NIX023.Geometry

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.NIX023

open SFLean.Full.Operators SFLean.Full.Normal

def smoothingRadius (δ : ℝ) (j : ℕ) : ℝ := min (δ / 4) 1 / ((j : ℝ) + 1)

theorem smoothingRadius_pos {δ : ℝ} (hδ : 0 < δ) (j : ℕ) : 0 < smoothingRadius δ j := by
  unfold smoothingRadius
  exact div_pos (lt_min (by linarith) (by norm_num)) (by positivity)

theorem smoothingRadius_le {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    smoothingRadius δ j ≤ δ / 4 ∧ smoothingRadius δ j ≤ 1 := by
  have ht : 0 ≤ min (δ / 4) 1 := le_of_lt (lt_min (by linarith) (by norm_num))
  have hd : 1 ≤ (j : ℝ) + 1 := by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hr := div_le_self ht hd
  exact ⟨hr.trans (min_le_left _ _), hr.trans (min_le_right _ _)⟩

theorem smoothingRadius_tendsto (δ : ℝ) :
    Tendsto (smoothingRadius δ) atTop (𝓝 0) := by
  change Tendsto (fun j : ℕ => min (δ / 4) 1 / ((j : ℝ) + 1)) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, one_mul, mul_zero] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (min (δ / 4) 1)

def smoothingBump (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) : ContDiffBump (0 : Flat N) where
  rIn := smoothingRadius δ j / 2
  rOut := smoothingRadius δ j
  rIn_pos := half_pos (smoothingRadius_pos hδ j)
  rIn_lt_rOut := half_lt_self (smoothingRadius_pos hδ j)

set_option maxHeartbeats 1000000 in
theorem SmoothClearanceStatement_holds : SFLean.Full.Normal.SmoothClearanceStatement := by
  intro n L a _ f Φ K hf _ hs hfσ hΦ hΦσ hc
  obtain ⟨δ, hδ, hc⟩ := hc
  let Ψ : ℕ → Configuration (n + 1) L → ℂ := fun j =>
    average (mollify L (smoothingBump (n + 1) hδ j) Φ)
  have hΨ : ∀ j, ContDiff ℝ ∞ (fun Y : Lift (n + 1) => Ψ j (project (n + 1) L Y)) :=
    fun j => average_smooth (mollify_smooth L _ Φ hΦ.continuous)
  have hΨσ : ∀ j (σ : Equiv.Perm (Fin n)) Z, Ψ j (oldPermute σ Z) = Ψ j Z :=
    fun j => average_invariant _
  have hΨc : ∀ j Z, (∃ i : Fin n, torusDistance L (Z 0) (Z i.succ) < a + δ / 2) →
      Ψ j Z = 0 := fun j =>
    average_clearance (mollify_clearance _ (smoothingRadius_le hδ j).1 hc)
  obtain ⟨C, hC⟩ := average_mollify_lipschitz hΦ
  have hCL : ∀ j, LipschitzWith C
      (fun Y : Lift (n + 1) => Ψ j (project (n + 1) L Y)) := fun j => hC _
  let E : ℝ := ‖averageWeight n‖ * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (K : ℝ)
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) K.coe_nonneg
  have hflat : LipschitzWith K (fun x : Flat (n + 1) => Φ (OAI.HardSphere.euclideanProject L x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hd := (flatProject_lipschitz (n + 1) L).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul] at hd
    exact (hΦ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)
  have happ : ∀ j Z, dist (Ψ j Z) (Φ Z) ≤ E * smoothingRadius δ j := by
    intro j Z
    have h := average_dist_le (mollify_approximation L (smoothingBump (n + 1) hδ j)
      hΦ.continuous hflat) Z
    rw [average_fixed hΦσ] at h
    exact h.trans_eq (mul_assoc _ _ _).symm
  let Φc : C(Configuration (n + 1) L, ℂ) := ⟨Φ, hΦ.continuous⟩
  have hnorm : ∀ j Z, ‖Ψ j Z‖ ≤ E + ‖Φc‖ := by
    intro j Z
    calc
      ‖Ψ j Z‖ = ‖(Ψ j Z - Φ Z) + Φ Z‖ := by rw [sub_add_cancel]
      _ ≤ ‖Ψ j Z - Φ Z‖ + ‖Φ Z‖ := norm_add_le _ _
      _ ≤ E * smoothingRadius δ j + ‖Φc‖ :=
        add_le_add (by simpa only [dist_eq_norm] using happ j Z) (Φc.norm_coe_le_norm Z)
      _ ≤ E + ‖Φc‖ := add_le_add
        (mul_le_of_le_one_right hE (smoothingRadius_le hδ j).2) le_rfl
  let G : Configuration (n + 1) L → ℂ := fun Z => f (tailConfiguration Z)
  have hG : ContDiff ℝ ∞ (fun Y : Lift (n + 1) => G (project (n + 1) L Y)) :=
    hf.comp (contDiff_pi.mpr fun i => contDiff_apply ℝ (Fin 3 → ℝ) i.succ)
  let F : ℕ → Configuration (n + 1) L → ℂ := fun j Z => G Z * Ψ j Z
  have hF : ∀ j, ContDiff ℝ ∞ (fun Y : Lift (n + 1) => F j (project (n + 1) L Y)) :=
    fun j => hG.mul (hΨ j)
  obtain ⟨R, hR, hb⟩ := product_bounds hG Ψ hΨ C hCL (E + ‖Φc‖)
    (add_nonneg hE (norm_nonneg _)) hnorm
  obtain ⟨J, hJ⟩ := smoothJet_bound F hF R hR hb
  let U : ℕ → TorusJet (n + 1) L := fun j => smoothJet (F j) (hF j)
  have hU : ∀ j, U j ∈ distinguishedSmoothJets n L a := by
    intro j
    exact smoothJet_core (hF j) (insertion_support (half_pos hδ) hs (hΨc j))
      (insertion_invariant hfσ (hΨσ j))
  let H : Configuration (n + 1) L → ℂ := fun Z => G Z * Φ Z
  letI := torusLaw_finite (n + 1) L
  have hH : MemLp H 2 (torusLaw (n + 1) L) :=
    ((OAI.HardSphere.continuous_of_continuous_lift hG.continuous).mul hΦ.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨A, hA, hAf, _⟩ := smooth_bounds hG
  let M : ℝ := (measureUnivNNReal (torusLaw (n + 1) L) : ℝ) ^ ((2 : ℝ≥0∞).toReal⁻¹)
  have hnormdiff (j : ℕ) : ‖scalar (U j) - hH.toLp H‖ ≤ M * (A * E * smoothingRadius δ j) := by
    apply Lp.norm_le_of_ae_bound
      (mul_nonneg (mul_nonneg hA hE) (smoothingRadius_pos hδ j).le)
    filter_upwards [Lp.coeFn_sub (scalar (U j)) (hH.toLp H),
      (smooth_memLp (hF j)).coeFn_toLp, hH.coeFn_toLp] with Z hsub h1 h2
    change scalar (U j) Z = F j Z at h1
    rw [hsub, Pi.sub_apply, h1, h2]
    change ‖G Z * Ψ j Z - G Z * Φ Z‖ ≤ _
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul (hAf Z) (by simpa only [dist_eq_norm] using happ j Z)
      (norm_nonneg _) hA).trans_eq (mul_assoc _ _ _).symm
  have hl : Tendsto (fun j => scalar (U j)) atTop (𝓝 (hH.toLp H)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun j => norm_nonneg _) hnormdiff
    simpa only [mul_zero, mul_assoc] using
      (smoothingRadius_tendsto δ).const_mul (M * (A * E))
  exact bounded_core_limit U hU H hH J hJ hl

end SFLean.Full.W.NIX023
