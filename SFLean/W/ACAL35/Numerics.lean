module

public import SFLean.Full.Contrib.ACAL35.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL35
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem choose_constants (c Cf E : ℝ) (hc : 0 < c) (hf : 0 < Cf) (hE : 0 < E) :
    ∃ alphaMin eta D0 : ℝ,
      2 ≤ alphaMin ∧ 0 < eta ∧ eta < 1 ∧ 1 < D0 ∧
      4*Cf ≤ c*alphaMin ∧ 4*Cf*eta ≤ c ∧
      2 ≤ eta*D0 ∧ 8*E ≤ c*eta*D0 := by
  let eta := min (1/2 : ℝ) (c/(4*Cf))
  have he : 0 < eta := lt_min (by norm_num) (div_pos hc (by positivity))
  have he1 : eta < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let am := max (2 : ℝ) (4*Cf/c)
  have ham : 4*Cf ≤ c*am := by
    have hh := (div_le_iff₀ hc).mp (le_max_right (2 : ℝ) (4*Cf/c))
    dsimp only [am]
    nlinarith
  have hec : 4*Cf*eta ≤ c := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*Cf)).mp
      (min_le_right (1/2 : ℝ) (c/(4*Cf)))
    dsimp only [eta]
    nlinarith
  let D0 := 2 + 2/eta + 8*(E+1)/(c*eta)
  have hd : 1 < D0 := by
    dsimp only [D0]
    have h1 : 0 < 2/eta := div_pos (by norm_num) he
    have h2 : 0 < 8*(E+1)/(c*eta) := div_pos (by positivity) (mul_pos hc he)
    linarith
  have hscale : eta*D0 = 2*eta + 2 + 8*(E+1)/c := by
    dsimp only [D0]
    field_simp
  have hscale' : c*eta*D0 = 2*c*eta + 2*c + 8*(E+1) := by
    rw [mul_assoc, hscale]
    field_simp
  refine ⟨am, eta, D0, le_max_left _ _, he, he1, hd, ham, hec, ?_, ?_⟩
  · rw [hscale]
    have : 0 ≤ 8*(E+1)/c := by positivity
    linarith
  · rw [hscale']
    nlinarith

theorem filling_number_bounds (p : Parameters) (hp : parametersValid p)
    (A : Finset Site) (hA : A.Nonempty) (hsize : (A.card : ℝ) ≤ size p.geometry)
    (eta : ℝ) (he : 0 < eta) (he1 : eta < 1) (hD : 2 ≤ eta*density p) :
    fillingNumber p A eta ≤ p.N ∧
      eta*density p*(A.card : ℝ)/2 ≤ (fillingNumber p A eta : ℝ) ∧
      (fillingNumber p A eta : ℝ) ≤ eta*density p*(A.card : ℝ) := by
  have hc : 1 ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hx : 0 ≤ eta*density p*(A.card : ℝ) := by positivity
  have hdx : 2 ≤ eta*density p*(A.card : ℝ) := by nlinarith
  have hsmall : eta*density p*(A.card : ℝ) ≤ (p.N : ℝ) := by
    calc
      _ ≤ density p*(A.card : ℝ) := by nlinarith [hp.2.2.2.2]
      _ ≤ density p*size p.geometry := mul_le_mul_of_nonneg_left hsize hp.2.2.2.2.le
      _ = _ := by unfold density; field_simp [hp.1.2.ne']
  exact ⟨Nat.floor_le_of_le hsmall,
    by dsimp only [fillingNumber]; linarith [Nat.lt_floor_add_one (eta*density p*(A.card : ℝ))],
    Nat.floor_le hx⟩

theorem filling_cost_absorb (c Cf alpha eta D M k : ℝ)
    (_hc : 0 < c) (hf : 0 < Cf) (ha : 0 ≤ alpha) (_he : 0 < eta)
    (hD : 0 < D) (hM : 0 < M) (hk0 : 0 ≤ k) (hk : k ≤ eta*D*M)
    (hbase : 4*Cf ≤ c*alpha) (hslope : 4*Cf*eta ≤ c) :
    Cf*k*(1+(alpha/D)*k/M) ≤ c/2*alpha*k := by
  have hratio : (alpha/D)*k/M ≤ alpha*eta := by
    apply (div_le_iff₀ hM).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hD).mpr
    nlinarith
  have hscalar : Cf*(1+(alpha/D)*k/M) ≤ c/2*alpha := by
    have h1 := mul_le_mul_of_nonneg_left hratio hf.le
    have h2 := mul_le_mul_of_nonneg_left hslope ha
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hscalar hk0]

theorem shortage_scalar (c eta E alpha D M k Cinc Cm Q n z : ℝ)
    (hc : 0 < c) (_he : 0 < eta) (hE : 0 < E) (ha : 1 ≤ alpha)
    (_hD : 0 < D) (hM : 0 ≤ M) (hk : eta*D*M/2 ≤ k)
    (herror : 8*E ≤ c*eta*D) (hinc : 0 < Cinc) (_hm : 0 < Cm)
    (hn : 0 ≤ n) (hz : 0 ≤ z) (hbudget : n+z ≤ Cm*Q) :
    (c*eta/8)*alpha*D*M - ((Cinc+3)*Cm)*alpha*Q ≤
      c/2*alpha*k - (Cinc*alpha+2)*n-z-E*M := by
  have hgain := mul_le_mul_of_nonneg_left hk (show 0 ≤ c/2*alpha by positivity)
  have hepaid := mul_le_mul_of_nonneg_left herror (show 0 ≤ alpha*M by positivity)
  have healpha : E*M ≤ E*alpha*M := by
    have hh := mul_le_mul_of_nonneg_right ha (mul_nonneg hE.le hM)
    nlinarith only [hh]
  have hnpaid : (Cinc*alpha+2)*n+z ≤ ((Cinc+3)*Cm)*alpha*Q := by
    have hcoef : 1 ≤ (Cinc+3)*alpha := by nlinarith
    have hbudget' := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ (Cinc+3)*alpha by positivity)
    have hn' := mul_nonneg (show 0 ≤ 3*alpha-2 by linarith) hn
    have hz' := mul_nonneg (sub_nonneg.mpr hcoef) hz
    nlinarith only [hbudget', hn', hz']
  nlinarith

end SFLean.Full.W.ACAL35
