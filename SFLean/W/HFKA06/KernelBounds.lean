module

public import SFLean.W.HFKA06.KernelMeasurability

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA06

open Operators Contrib.BHYP Contrib.HFKA HFKA

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

theorem shiftedGaussian_cell_bound (a δ : ℝ) (ha : 0 < a) (hδ : |δ| ≤ L.val) (k : ℤ) :
    Real.exp (-(δ+L.val*(k : ℝ))^2/a) ≤
      Real.exp (2*(L.val^2/a)) * Real.exp (-(L.val^2/a)*|(k : ℝ)|) := by
  let c := L.val^2/a
  let u := δ/L.val
  have hc : 0 < c := div_pos (sq_pos_of_pos L.property) ha
  have hu : -1 ≤ u ∧ u ≤ 1 := by
    rcases abs_le.mp hδ with ⟨hl, hr⟩
    constructor
    · exact (le_div_iff₀ L.property).mpr (by simpa using hl)
    · exact (div_le_iff₀ L.property).mpr (by simpa using hr)
  have hu2 : u^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-u) (by linarith : 0 ≤ 1+u)]
  have hid : -(δ+L.val*(k : ℝ))^2/a = -c*(u+(k : ℝ))^2 := by
    dsimp [c, u]
    field_simp [L.property.ne']
  have he : -(δ+L.val*(k : ℝ))^2/a ≤ 2*c + -c*|(k : ℝ)| := by
    rw [hid]
    nlinarith [mul_le_mul_of_nonpos_left (HFKA.shifted_square_lower u (k : ℝ))
      (neg_nonpos.mpr hc.le)]
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_add _ _)

theorem freeLattice_cell_bound (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Periodic ι L,
      freeLatticeMass ι L κ t (WithLp.toLp 2 (periodicRepresentative ι L x))
        (WithLp.toLp 2 (periodicRepresentative ι L y)) ≤ ENNReal.ofReal C := by
  let a (i : ι) := 4*κ i*t.val
  let c (i : ι) := L.val^2/a i
  let f (i : ι) (k : ℤ) :=
    (4*Real.pi*κ i*t.val)^(-1/2 : ℝ) * Real.exp (2*c i) * Real.exp (-c i*|(k : ℝ)|)
  have ha (i : ι) : 0 < a i := by
    dsimp [a]
    have hi := hκ i
    have ht := t.property
    positivity
  have hc (i : ι) : 0 < c i := div_pos (sq_pos_of_pos L.property) (ha i)
  have hn (i : ι) (k : ℤ) : 0 ≤ f i k := by
    dsimp [f]
    have hi := hκ i
    have ht := t.property
    positivity
  have hs (i : ι) : Summable (f i) :=
    (PATH009.integer_exp_summable (c i) (hc i)).mul_left _
  let C := ∏ i, ∑' k, f i k
  have hC : 0 ≤ C := Finset.prod_nonneg fun i _ => tsum_nonneg (hn i)
  refine ⟨C, hC, ?_⟩
  intro x y
  have hδ (i : ι) : |periodicRepresentative ι L y i - periodicRepresentative ι L x i| ≤ L.val := by
    have hx := (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (x i)).property
    have hy := (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 (y i)).property
    apply abs_le.mpr
    change -L.val ≤ _ ∧ _ ≤ L.val
    dsimp only [periodicRepresentative]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hg (k : ι → ℤ) : gaussianDensity ι κ t
      (WithLp.toLp 2 (periodicRepresentative ι L x))
      (WithLp.toLp 2 (fun i => periodicRepresentative ι L y i + L.val*(k i : ℝ))) ≤
        ∏ i, f i (k i) := by
    unfold gaussianDensity
    apply Finset.prod_le_prod₀
    · intro i _
      have hi := hκ i
      have ht := t.property
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)
    · intro i _
      change (4*Real.pi*κ i*t.val)^(-1/2 : ℝ) *
        Real.exp (-(periodicRepresentative ι L y i + L.val*(k i : ℝ) -
          periodicRepresentative ι L x i)^2/(4*κ i*t.val)) ≤ f i (k i)
      have hh := shiftedGaussian_cell_bound L (a i)
        (periodicRepresentative ι L y i - periodicRepresentative ι L x i) (ha i) (hδ i) (k i)
      have he : periodicRepresentative ι L y i + L.val*(k i : ℝ) - periodicRepresentative ι L x i =
          periodicRepresentative ι L y i - periodicRepresentative ι L x i + L.val*(k i : ℝ) := by ring
      rw [he]
      exact (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by
        have hi := hκ i
        have ht := t.property
        positivity) _)).trans_eq (mul_assoc _ _ _).symm
  calc
    _ ≤ ∑' k : ι → ℤ, ENNReal.ofReal (∏ i, f i (k i)) :=
      ENNReal.tsum_le_tsum (fun k => ENNReal.ofReal_le_ofReal (hg k))
    _ = ∏ i, ∑' k, ENNReal.ofReal (f i k) := by
      simp_rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i _)]
      exact lattice_product_sum_finite ι (fun i k => ENNReal.ofReal (f i k))
    _ = ENNReal.ofReal C := by
      simp_rw [← ENNReal.ofReal_tsum_of_nonneg (hn _) (hs _)]
      exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => tsum_nonneg (hn i))).symm

theorem periodicKernel_zero_uniform_bound (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Defs.Paths.Duration) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (G : Set (Periodic ι L)), IsOpen G → ∀ x y,
        ‖periodicKernel ι L κ G (fun _ => 0) t x y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := freeLattice_cell_bound ι L κ hκ t
  refine ⟨C, hC, fun G hG x y => ?_⟩
  rw [periodicKernel_zero_eq ι L κ hκ G hG t, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hm := periodicMass_le_free ι L κ hκ G hG (fun _ => 0) measurable_const 0
    (by intro _; simp) t x y
  simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm.trans (hb x y))).trans_eq
    (ENNReal.toReal_ofReal hC)

end SFLean.Full.W.HFKA06
