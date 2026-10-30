module

public import SFLean.W.WSFK03.PathBounds
public import SFLean.W.OPW035.GaussianLatticeHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology Classical

namespace SFLean.Full.W.WSFK03
open SFLean.Full.Contrib.BHYP
open SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι]

def latticeMajorant (L : Operators.Length) (κ : ι → ℝ) (t : Duration)
    (i : ι) (n : ℤ) : ℝ :=
  Real.rpow (4 * Real.pi * κ i * t.val) (-1 / 2 : ℝ) *
    (Real.exp (L.val ^ 2 / (4 * κ i * t.val)) *
      Real.exp (-(L.val ^ 2 / (2 * (4 * κ i * t.val))) * (n : ℝ) ^ 2))

omit [Fintype ι] in
theorem majorant_nonneg (L : Operators.Length) (κ : ι → ℝ)
    (hκ : ∀ i, 0 < κ i) (t : Duration) (i : ι) (n : ℤ) :
    0 ≤ latticeMajorant L κ t i n := by
  have hi := hκ i
  have ht := t.property
  unfold latticeMajorant
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))

omit [Fintype ι] in
theorem majorant_summable (L : Operators.Length) (κ : ι → ℝ)
    (hκ : ∀ i, 0 < κ i) (t : Duration) (i : ι) :
    Summable (latticeMajorant L κ t i) := by
  have hi := hκ i
  have ht := t.property
  have hL := L.property
  exact ((SFLean.Full.W.OPW035.summable_int_gaussian
    (show 0 < L.val ^ 2 / (2 * (4 * κ i * t.val)) by positivity)).mul_left
      (Real.exp (L.val ^ 2 / (4 * κ i * t.val)))).mul_left
        (Real.rpow (4 * Real.pi * κ i * t.val) (-1 / 2 : ℝ))

theorem scalar_domination (L : Operators.Length) (b d : ℝ) (hb : 0 < b)
    (hd : |d| ≤ L.val) (n : ℤ) :
    Real.exp (-(d + L.val * (n : ℝ)) ^ 2 / b) ≤
      Real.exp (L.val ^ 2 / b) * Real.exp (-(L.val ^ 2 / (2 * b)) * (n : ℝ) ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : d ^ 2 ≤ L.val ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg d) L.property.le).mpr hd
  have hs : L.val ^ 2 * (n : ℝ) ^ 2 / 2 - d ^ 2 ≤
      (d + L.val * (n : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (L.val * (n : ℝ) + 2 * d)]
  calc
    _ ≤ -(L.val ^ 2 * (n : ℝ) ^ 2 / 2 - d ^ 2) / b :=
      (div_le_div_iff_of_pos_right hb).mpr (neg_le_neg hs)
    _ ≤ -(L.val ^ 2 * (n : ℝ) ^ 2 / 2 - L.val ^ 2) / b := by
      apply (div_le_div_iff_of_pos_right hb).mpr
      linarith
    _ = _ := by field_simp; ring

omit [Fintype ι] in
theorem representative_difference (L : Operators.Length) (x y : Periodic ι L) (i : ι) :
    |periodicRepresentative ι L y i - periodicRepresentative ι L x i| ≤ L.val := by
  have hx := (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (x i)).property
  have hy := (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (y i)).property
  change |(AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (y i)).val -
    (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (x i)).val| ≤ L.val
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem gaussian_domination (L : Operators.Length) (κ : ι → ℝ)
    (hκ : ∀ i, 0 < κ i) (t : Duration) (x y : Periodic ι L) (k : ι → ℤ) :
    gaussianDensity ι κ t (WithLp.toLp 2 (periodicRepresentative ι L x))
      (WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val * (k i : ℝ))) ≤
        ∏ i, latticeMajorant L κ t i (k i) := by
  unfold gaussianDensity latticeMajorant
  apply Finset.prod_le_prod₀
  · intro i _
    have hi := hκ i
    have ht := t.property
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)
  · intro i _
    have hi := hκ i
    have ht := t.property
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
    convert scalar_domination L (4 * κ i * t.val)
      (periodicRepresentative ι L y i - periodicRepresentative ι L x i)
      (by positivity) (representative_difference L x y i) (k i) using 1
    congr 2
    dsimp
    ring

def latticeBound (L : Operators.Length) (κ : ι → ℝ) (t : Duration) : ℝ≥0∞ :=
  ∑' k : ι → ℤ, ∏ i, ENNReal.ofReal (latticeMajorant L κ t i (k i))

theorem latticeBound_finite (L : Operators.Length) (κ : ι → ℝ)
    (hκ : ∀ i, 0 < κ i) (t : Duration) : latticeBound L κ t ≠ ⊤ := by
  exact SFLean.Full.W.OPW035.tsum_pi_prod_ne_top _
    (fun i => (majorant_summable L κ hκ t i).tsum_ofReal_ne_top)

end SFLean.Full.W.WSFK03
