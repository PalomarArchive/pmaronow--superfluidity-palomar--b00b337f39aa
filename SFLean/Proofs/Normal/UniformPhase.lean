module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section

/-!
# Uniform normal-phase response and variance limits

Source: Aronow–Lopatto, edaf382, Theorem 1.5 (`thm:main-normal`),
final paragraph of the proof in `03b-normal.tex`.
The finite-box estimates and the scalar decay node are explicit arguments.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace SFLean.Normal
namespace UniformPhase

/-- The response majorant as a function of the scaled length `L * sqrt T`. -/
lemma fs_bound_scaled (ε L T : ℝ) (_hε : 0 < ε) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    normalFsBound ε L T =
      (57 / (4 * Real.pi) ^ (3 / 4 : ℝ)) *
        ((L * Real.sqrt T) ^ (3 / 2 : ℝ) *
          Real.exp (-(Real.sqrt (Real.log (1 + ε)) / 4) * (L * Real.sqrt T))) := by
  have hs : (L * Real.sqrt T) ^ (2 : ℕ) = L ^ 2 * T := by
    rw [mul_pow, Real.sq_sqrt hT]
  have hp : (L ^ 2 * T) ^ (3 / 4 : ℝ) =
      (L * Real.sqrt T) ^ (3 / 2 : ℝ) := by
    rw [← hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ L * Real.sqrt T)]
    norm_num
  unfold normalFsBound
  rw [Real.div_rpow (by positivity) (by positivity), hp, Real.sqrt_mul hT]
  have he : -(L / 4) * (Real.sqrt T * Real.sqrt (Real.log (1 + ε))) =
      -(Real.sqrt (Real.log (1 + ε)) / 4) * (L * Real.sqrt T) := by ring
  rw [he]
  ring

/-- Beyond a fixed scaled length, increasing temperature decreases the response bound. -/
lemma fs_bound_le_at_threshold (hdec : NodeDecayStatement) (ε L T₀ T : ℝ)
    (hε : 0 < ε) (hL : 0 ≤ L) (hT₀ : 0 < T₀) (hT : T₀ ≤ T)
    (hlarge : (3 / 2 : ℝ) / (Real.sqrt (Real.log (1 + ε)) / 4) ≤
      L * Real.sqrt T₀) :
    normalFsBound ε L T ≤ normalFsBound ε L T₀ := by
  have hlog : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  rw [fs_bound_scaled ε L T hε hL (hT₀.le.trans hT),
    fs_bound_scaled ε L T₀ hε hL hT₀.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact hdec.1 (3 / 2) (Real.sqrt (Real.log (1 + ε)) / 4)
    (L * Real.sqrt T₀) (L * Real.sqrt T) (by norm_num) (by positivity) hlarge
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hT) hL)

/-- The same majorant with powers of the box length factored out. -/
lemma fs_bound_length (ε L T : ℝ) (_hε : 0 < ε) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    normalFsBound ε L T =
      (57 * (T / (4 * Real.pi)) ^ (3 / 4 : ℝ)) *
        (L ^ (3 / 2 : ℝ) * Real.exp (-(Real.sqrt (T * Real.log (1 + ε)) / 4) * L)) := by
  unfold normalFsBound
  rw [show L ^ 2 * T / (4 * Real.pi) = L ^ 2 * (T / (4 * Real.pi)) by ring,
    Real.mul_rpow (sq_nonneg L) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hL]
  norm_num
  ring

/-- Every additional fixed power of length is dominated by the exponential decay. -/
lemma weighted_fs_bound_tendsto (hdec : NodeDecayStatement) (ε T p : ℝ)
    (hε : 0 < ε) (hT : 0 < T) :
    Tendsto (fun L : ℝ => L ^ p * normalFsBound ε L T) atTop (𝓝 0) := by
  have hlog : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hb : 0 < Real.sqrt (T * Real.log (1 + ε)) / 4 := by positivity
  have hd := (hdec.2 (p + 3 / 2) (Real.sqrt (T * Real.log (1 + ε)) / 4) hb).const_mul
    (57 * (T / (4 * Real.pi)) ^ (3 / 4 : ℝ))
  simp only [mul_zero] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [fs_bound_length ε L T hε hL.le hT.le, Real.rpow_add hL]
  ring

/-- The response identity gives its sign and the exact density factor for variance. -/
lemma pc_density (G : TorusGas) (hpc : PCStatement G) (N : ℕ) (L a T : ℝ)
    (hstd : Std G N L a T⁻¹) (hT : 0 < T) :
    0 ≤ G.fs N L a T ∧
      variance (W1 G N L a T⁻¹) (G.μ N L a T⁻¹) =
        (2 * rhoL N L * L / T) * G.fs N L a T := by
  have hn : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_zero_of_lt (lt_of_lt_of_le Nat.zero_lt_one hstd.1))
  have hl : L ≠ 0 := ne_of_gt hstd.2.1
  have hp := hpc N L a T⁻¹ hstd
  simp only [inv_inv] at hp
  constructor
  · rw [hp]
    exact mul_nonneg (by positivity) (variance_nonneg _ _)
  · rw [hp]
    unfold rhoL
    field_simp

end UniformPhase

/-- N11b: Theorem 1.5's response and coordinate variance converge uniformly to zero. -/
theorem node_n11b (G : TorusGas) : NodeN11Statement G := by
  intro hI hdec ε a ρ N L hreg hbounds
  rcases hreg with ⟨hε, _, _, hρ, _, _, hL, hdensity⟩
  rcases hbounds with ⟨L₀, _, hbounds⟩
  have hHi : 0 < tHi ε ρ := by unfold tHi; positivity
  have hlog : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hsqrt : 0 < Real.sqrt (tHi ε ρ) := Real.sqrt_pos.2 hHi
  have hfs : Tendsto (fun k => normalFsBound ε (L k) (tHi ε ρ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (UniformPhase.weighted_fs_bound_tendsto hdec ε (tHi ε ρ) 0 hε hHi).comp hL
  have hweighted : Tendsto (fun k => L k * normalFsBound ε (L k) (tHi ε ρ))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (UniformPhase.weighted_fs_bound_tendsto hdec ε (tHi ε ρ) 1 hε hHi).comp hL
  have hvar : Tendsto (fun k => (2 * rhoL (N k) (L k) / tHi ε ρ) *
      (L k * normalFsBound ε (L k) (tHi ε ρ))) atTop (𝓝 0) := by
    simpa using ((hdensity.const_mul 2).div_const (tHi ε ρ)).mul hweighted
  have hlarge : ∀ᶠ k in atTop, L₀ ≤ L k ∧ 0 < L k ∧
      (3 / 2 : ℝ) / (Real.sqrt (Real.log (1 + ε)) / 4) ≤
        L k * Real.sqrt (tHi ε ρ) := by
    filter_upwards [hL.eventually (eventually_ge_atTop L₀),
      hL.eventually (eventually_gt_atTop 0),
      hL.eventually (eventually_ge_atTop
        (((3 / 2 : ℝ) / (Real.sqrt (Real.log (1 + ε)) / 4)) /
          Real.sqrt (tHi ε ρ)))] with k hk₀ hkpos hkscale
    exact ⟨hk₀, hkpos, (div_le_iff₀ hsqrt).mp hkscale⟩
  have hest : ∀ᶠ k in atTop, ∀ T ∈ Ici (tHi ε ρ),
      (0 ≤ G.fs (N k) (L k) a T ∧
        G.fs (N k) (L k) a T ≤ normalFsBound ε (L k) (tHi ε ρ)) ∧
      variance (W1 G (N k) (L k) a T⁻¹) (G.μ (N k) (L k) a T⁻¹) ≤
        (2 * rhoL (N k) (L k) / tHi ε ρ) *
          (L k * normalFsBound ε (L k) (tHi ε ρ)) := by
    filter_upwards [hlarge] with k hk T hT
    have hTpos : 0 < T := hHi.trans_le hT
    have hLpos : 0 < L k := hk.2.1
    rcases hbounds k hk.1 T hT with ⟨hstd, _, hbound, _⟩
    have hmono := UniformPhase.fs_bound_le_at_threshold hdec ε (L k) (tHi ε ρ) T
      hε hk.2.1.le hHi hT hk.2.2
    have hfsle := hbound.trans hmono
    have hpc := UniformPhase.pc_density G hI.pc (N k) (L k) a T hstd hTpos
    refine ⟨⟨hpc.1, hfsle⟩, ?_⟩
    have hdnonneg : 0 ≤ rhoL (N k) (L k) := by unfold rhoL; positivity
    have hc : 0 ≤ 2 * rhoL (N k) (L k) * L k := by positivity
    calc
      variance (W1 G (N k) (L k) a T⁻¹) (G.μ (N k) (L k) a T⁻¹) =
          (2 * rhoL (N k) (L k) * L k / T) * G.fs (N k) (L k) a T := hpc.2
      _ ≤ (2 * rhoL (N k) (L k) * L k / tHi ε ρ) * G.fs (N k) (L k) a T :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc hHi hT) hpc.1
      _ ≤ (2 * rhoL (N k) (L k) * L k / tHi ε ρ) *
          normalFsBound ε (L k) (tHi ε ρ) :=
        mul_le_mul_of_nonneg_left hfsle (by positivity)
      _ = (2 * rhoL (N k) (L k) / tHi ε ρ) *
          (L k * normalFsBound ε (L k) (tHi ε ρ)) := by ring
  constructor
  · apply Metric.tendstoUniformlyOn_iff.2
    intro δ hδ
    filter_upwards [hest, hfs.eventually (eventually_lt_nhds hδ)] with k hk hsmall T hT
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hk T hT).1.1]
    exact (hk T hT).1.2.trans_lt hsmall
  · apply Metric.tendstoUniformlyOn_iff.2
    intro δ hδ
    filter_upwards [hest, hvar.eventually (eventually_lt_nhds hδ)] with k hk hsmall T hT
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (variance_nonneg _ _)]
    exact (hk T hT).2.trans_lt hsmall

end SFLean.Normal
