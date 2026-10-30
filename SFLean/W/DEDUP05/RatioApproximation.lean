module

public import SFLean.W.DEDUP05.Mollify
public import SFLean.W.DEDUP05.ContainerRatio

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP05
open SFLean.Full.Thermal.Energy

theorem containerRatio_zero_of_near {n : ℕ} (U : Set Point) {r : ℝ}
    (hr : 0 < r) (w : Orbital) (Y : Config (n+1)) (i : Fin n)
    (hi : distance (.container U) (Y 0) (Y i.succ) < r+r/10) :
    containerRatio U r w Y = 0 := by
  unfold containerRatio
  rw [THW036.minimumCutoff_eq_zero hr (Fin.tail Y) (Y 0) i (by
    change distance (.container U) (Y 0) (Y i.succ) ≤ 11*r/10
    linarith), zero_div]

theorem containerRatio_approximations (U : Set Point) {r : ℝ} (hr : 0 < r) (w : Orbital)
    (hw : orbitalValid (.container U) w) (n : ℕ) :
    ∃ (ψ : ℕ → Config (n+1) → ℂ) (C : ℝ≥0) (ε : ℕ → ℝ),
      (∀ k, ContDiff ℝ ∞ (ψ k)) ∧
      (∀ k Y, ‖ψ k Y‖ ≤ 2) ∧
      (∀ k p Y, ‖derivative (n+1) (ψ k) p Y‖ ≤ C) ∧
      (∀ k Y, Y ∈ tsupport (ψ k) → ∀ i : Fin n,
        r < distance (.container U) (Y 0) (Y i.succ)) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ k Y, dist (ψ k Y) (containerRatio U r w Y : ℂ) ≤ ε k) := by
  obtain ⟨K, hK⟩ := containerRatio_lipschitz U r w hw n
  have hflat : LipschitzWith 1 (flatToConfig (n+1)) := flat_config_lipschitz (n+1)
  let F : NIX023.Flat (n+1) → ℂ := fun x => (containerRatio U r w (flatToConfig (n+1) x) : ℂ)
  have hF : LipschitzWith K F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Complex.isometry_ofReal.dist_eq]
    exact (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one, one_mul] using hflat.dist_le_mul x y) K.coe_nonneg)
  choose Kd hKd using container_distance_lipschitz U n
  let D : ℝ≥0 := 1+∑ i, Kd i
  have hD : (0 : ℝ) < D := by dsimp [D]; positivity
  have hDi (i : Fin n) : Kd i ≤ D :=
    (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (show (0 : ℝ≥0) ≤ 1 from bot_le))
  have hdist (i : Fin n) : LipschitzWith D (fun x : NIX023.Flat (n+1) =>
      distance (.container U) (flatToConfig (n+1) x 0) (flatToConfig (n+1) x i.succ)) := by
    have h : LipschitzWith (Kd i) (fun x : NIX023.Flat (n+1) =>
        distance (.container U) (flatToConfig (n+1) x 0) (flatToConfig (n+1) x i.succ)) := by
      simpa only [mul_one, Function.comp_def] using (hKd i).comp hflat
    exact h.weaken (hDi i)
  let δ : ℝ := r/10
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let η : ℝ := δ/(D : ℝ)
  have hη : 0 < η := div_pos hδ hD
  let φ (k) := NIX023.smoothingBump (n+1) hη k
  let ψ (k) := fun Y : Config (n+1) => flatAverage (φ k) F (OAI.HardSphere.euclideanFlatten (n+1) Y)
  let C : ℝ≥0 := K * ‖OAI.HardSphere.euclideanFlatten (n+1)‖₊
  have hs (k) : ContDiff ℝ ∞ (ψ k) :=
    (flatAverage_smooth (φ k) hF.continuous).comp (OAI.HardSphere.euclideanFlatten (n+1)).contDiff
  have hB (k Y) : ‖ψ k Y‖ ≤ 2 := by
    apply flatAverage_bound (φ k) 2
    intro x
    simpa only [F, Complex.norm_real, Real.norm_eq_abs] using
      containerRatio_bound U r w (flatToConfig (n+1) x)
  have hLip (k) : LipschitzWith C (ψ k) :=
    (flatAverage_lipschitz (φ k) hF).comp (OAI.HardSphere.euclideanFlatten (n+1)).lipschitzWith
  have hC (k p Y) : ‖derivative (n+1) (ψ k) p Y‖ ≤ C := by
    calc
      _ ≤ ‖fderiv ℝ (ψ k) Y‖ * ‖Pi.single p.1 (Pi.single p.2 (1 : ℝ))‖ :=
        (fderiv ℝ (ψ k) Y).le_opNorm _
      _ ≤ C := by
        simpa only [Pi.norm_single, norm_one, mul_one] using
          norm_fderiv_le_of_lipschitz ℝ (hLip k)
  have hrad (k) : (D : ℝ)*(φ k).rOut ≤ δ/2 := by
    have h := mul_le_mul_of_nonneg_left (NIX023.smoothingRadius_le hη k).1 D.coe_nonneg
    have he : (D : ℝ)*(η/4) = δ/4 := by
      dsimp [η]
      field_simp
    change (D : ℝ)*NIX023.smoothingRadius η k ≤ δ/2
    linarith
  have hz (k) (Y : Config (n+1)) (i : Fin n)
      (hi : distance (.container U) (Y 0) (Y i.succ) < r+δ/2) : ψ k Y = 0 := by
    apply flatAverage_vanish (φ k) (hdist i) (hrad k) (a := r) (δ := δ)
    · intro x hx
      rw [show F x = (containerRatio U r w (flatToConfig (n+1) x) : ℂ) from rfl,
        containerRatio_zero_of_near U hr w _ i hx, Complex.ofReal_zero]
    · exact hi
  have hc (k Y) (hY : Y ∈ tsupport (ψ k)) (i : Fin n) :
      r < distance (.container U) (Y 0) (Y i.succ) := by
    have hsupp : tsupport (ψ k) ⊆
        {Z | r+δ/2 ≤ distance (.container U) (Z 0) (Z i.succ)} := by
      apply closure_minimal
      · intro Z hZ
        exact le_of_not_gt (fun h => hZ (hz k Z i h))
      · exact isClosed_le continuous_const (hKd i).continuous
    have h := hsupp hY
    change r+δ/2 ≤ distance (.container U) (Y 0) (Y i.succ) at h
    linarith
  refine ⟨ψ, C, fun k => (K : ℝ)*NIX023.smoothingRadius η k, hs, hB, hC, hc, ?_, ?_⟩
  · simpa only [mul_zero] using (NIX023.smoothingRadius_tendsto η).const_mul (K : ℝ)
  · intro k Y
    exact flatAverage_approximation (φ k) hF (OAI.HardSphere.euclideanFlatten (n+1) Y)

end SFLean.Full.W.DEDUP05
