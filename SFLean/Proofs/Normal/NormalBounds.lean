module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

/-!
Theorem 1.5 (`thm:main-normal`), finite-box conclusions, manuscript edaf382.
Source: 01-intro:143–150 and the proof in 03b-normal.
The side-length threshold excludes a finite initial prefix and is chosen before T.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SFLean.Normal

/-- An eventual index condition holds above a positive side-length threshold. -/
theorem normal_side_length_threshold (L : ℕ → ℝ) (P : ℕ → Prop)
    (hP : ∀ᶠ k in atTop, P k) :
    ∃ B : ℝ, 0 < B ∧ ∀ k, B ≤ L k → P k := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hP
  let B := 1 + ∑ i ∈ Finset.range K, |L i|
  have hsum : 0 ≤ ∑ i ∈ Finset.range K, |L i| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg (L i))
  refine ⟨B, by dsimp [B]; linarith, ?_⟩
  intro k hk
  apply hK k
  by_contra hlt
  have hmem : k ∈ Finset.range K := Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)
  have hterm : |L k| ≤ ∑ i ∈ Finset.range K, |L i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (L i)) hmem
  have habs := le_abs_self (L k)
  dsimp [B] at hk
  linarith

/-- The decay-rate lower bound and wavelength identity give the printed probability bound. -/
theorem normal_pstar_bound (N : ℕ) (ε L a T : ℝ)
    (_hε : 0 < ε) (hL : 0 < L) (hT : 0 < T)
    (_hex : epsEx N L a < 1) (_hfug : 0 < fug N L a T⁻¹)
    (hscale : (L / lam T⁻¹) ^ 3 = (L ^ 2 * T / (4 * Real.pi)) ^ (3 / 2 : ℝ))
    (hgamma : Real.sqrt (T * Real.log (1 + ε)) / 2 ≤ gammaStar N L a T⁻¹) :
    pStar N L a T⁻¹ ≤ normalProbBound ε L T := by
  unfold pStar normalProbBound
  rw [hscale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hgamma hL.le]

/-- Taking the square root of the probability bound gives the exact response constant. -/
theorem normal_sqrt_probability_bound (ε L T : ℝ) (_hε : 0 < ε) (hT : 0 < T)
    (hconstant : 4 * Real.sqrt 190 < 57) :
    4 * Real.sqrt (normalProbBound ε L T) ≤ normalFsBound ε L T := by
  let X := L ^ 2 * T / (4 * Real.pi)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hpower : Real.sqrt (X ^ (3 / 2 : ℝ)) = X ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX]
    norm_num
  have hexp : Real.sqrt (Real.exp (-(L / 2) * Real.sqrt (T * Real.log (1 + ε)))) =
      Real.exp (-(L / 4) * Real.sqrt (T * Real.log (1 + ε))) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  have hroot : Real.sqrt (normalProbBound ε L T) =
      Real.sqrt 190 * X ^ (3 / 4 : ℝ) *
        Real.exp (-(L / 4) * Real.sqrt (T * Real.log (1 + ε))) := by
    change Real.sqrt (190 * X ^ (3 / 2 : ℝ) *
      Real.exp (-(L / 2) * Real.sqrt (T * Real.log (1 + ε)))) = _
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hpower, hexp]
  rw [hroot]
  unfold normalFsBound
  change 4 * (Real.sqrt 190 * X ^ (3 / 4 : ℝ) * _) ≤ 57 * X ^ (3 / 4 : ℝ) * _
  calc
    _ = (4 * Real.sqrt 190) * X ^ (3 / 4 : ℝ) *
        Real.exp (-(L / 4) * Real.sqrt (T * Real.log (1 + ε))) := by ring
    _ ≤ _ := by gcongr

/-- Node N10: Theorem 1.5's finite-box bounds from the exact frozen dependencies. -/
theorem node_n10 (G : TorusGas) : NodeN10Statement G := by
  intro _hI hdomain hfinite hnum hdensity hactivity ε a ρ N L hreg
  rcases hreg with ⟨hε, hε1, ha, hρ, hdilute, hN, _hL, hrho⟩
  have hThi : 0 < tHi ε ρ := by unfold tHi; positivity
  have hlog : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hcoef : 1 < (1 + ε) ^ (1 / 2 : ℝ) :=
    Real.one_lt_rpow (by linarith) (by norm_num)
  have hrhogap : ρ < (1 + ε) ^ (1 / 2 : ℝ) * ρ := by nlinarith
  have hevent : ∀ᶠ k in atTop,
      1 ≤ N k ∧ rhoL (N k) (L k) ≤ (1 + ε) ^ (1 / 2 : ℝ) * ρ :=
    (hN.eventually_ge_atTop 1).and (hrho.eventually_le_const hrhogap)
  obtain ⟨B, hB, hBspec⟩ := normal_side_length_threshold L _ hevent
  let c := Real.sqrt (tHi ε ρ * Real.log (1 + ε)) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨max B (3 / c), lt_of_lt_of_le hB (le_max_left _ _), ?_⟩
  intro k hk T hT
  have hLk : 0 < L k := hB.trans_le ((le_max_left _ _).trans hk)
  have hNk := (hBspec k ((le_max_left _ _).trans hk)).1
  have hrhok := (hBspec k ((le_max_left _ _).trans hk)).2
  have hTpos : 0 < T := hThi.trans_le hT
  have hβ : 0 < T⁻¹ := inv_pos.mpr hTpos
  obtain ⟨hex, _hexponent, hfugpos, _hfugle, hfug, hgamma, hscale⟩ :=
    hactivity hnum hdensity ε a ρ (N k) (L k) T hε hε1 ha hρ hNk hLk
      hdilute hrhok hT
  have hstd : Std G (N k) (L k) a T⁻¹ :=
    ⟨hNk, hLk, ha, hβ, hdomain (N k) (L k) a 1 hLk ha (by norm_num) hex⟩
  have hroot : c ≤ Real.sqrt (T * Real.log (1 + ε)) / 2 := by
    dsimp [c]
    gcongr
  have hcL : 3 ≤ L k * c :=
    (div_le_iff₀ hc).mp ((le_max_right _ _).trans hk)
  have hgammaL : 1 ≤ gammaStar (N k) (L k) a T⁻¹ * L k := by
    have hcgamma := hroot.trans hgamma
    nlinarith [mul_le_mul_of_nonneg_right hcgamma hLk.le]
  have hpartA := hfinite.1 (N k) (L k) a T⁻¹ hstd hex hfug hgammaL
  have hpartB := hfinite.2 (N k) (L k) a T⁻¹ hstd hex hfug hgammaL
  have hpstar := normal_pstar_bound (N k) ε (L k) a T hε hLk hTpos hex hfugpos
    hscale hgamma
  have hfs : G.fs (N k) (L k) a T ≤ normalFsBound ε (L k) T := by
    have hfs' := hpartB.2.2.1.trans hpartB.2.2.2.1
    simp only [inv_inv] at hfs'
    exact hfs'.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpstar)
      (by norm_num)).trans (normal_sqrt_probability_bound ε (L k) T hε hTpos
        hnum.2.2.2.2.1))
  have hprob : (G.μ (N k) (L k) a T⁻¹).real
      {ω | G.W (N k) (L k) a T⁻¹ ω ≠ 0} ≤ normalProbBound ε (L k) T := by
    have hmass := (hpartA.1.trans hpartA.2).trans (ENNReal.ofReal_le_ofReal hpstar)
    have hreal := ENNReal.toReal_mono (by simp) hmass
    rw [ENNReal.toReal_ofReal (by unfold normalProbBound; positivity)] at hreal
    exact hreal
  exact ⟨hstd, hpartB.1, hfs, hprob⟩

end SFLean.Normal
