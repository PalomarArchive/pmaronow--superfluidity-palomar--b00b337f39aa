module

public import SFLean.Full.Contrib.HFKA.Nodes
public import SFLean.W.PATH009.GaussianLattice

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA

open SFLean.Full.Contrib.HFKA SFLean.Full.Contrib.BHYP

theorem shifted_square_lower (u x : ℝ) : |x| - (u^2+1) ≤ (u+x)^2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    nlinarith [sq_nonneg (u+x/2), sq_nonneg (x-1)]
  · rw [abs_of_nonpos hx]
    nlinarith [sq_nonneg (u+x/2), sq_nonneg (x+1)]

theorem shiftedGaussian_summable (a L δ : ℝ) (ha : 0 < a) (hL : 0 < L) :
    Summable (fun k : ℤ => Real.exp (-(δ+L*(k : ℝ))^2/a)) := by
  let c := L^2/a
  let u := δ/L
  have hc : 0 < c := div_pos (sq_pos_of_pos hL) ha
  have hid (k : ℤ) : -(δ+L*(k : ℝ))^2/a = -c*(u+(k : ℝ))^2 := by
    dsimp [c, u]
    field_simp
  have he (k : ℤ) : -(δ+L*(k : ℝ))^2/a ≤ c*(u^2+1) + -c*|(k : ℝ)| := by
    rw [hid]
    nlinarith [mul_le_mul_of_nonpos_left (shifted_square_lower u (k : ℝ))
      (neg_nonpos.mpr hc.le)]
  apply Summable.of_nonneg_of_le (fun k => Real.exp_nonneg _)
    (fun k => (Real.exp_le_exp.mpr (he k)).trans_eq (Real.exp_add _ _))
  exact (PATH009.integer_exp_summable c hc).mul_left (Real.exp (c*(u^2+1)))

theorem lattice_product_sum (n : ℕ) (f : Fin n → ℤ → ℝ≥0∞) :
    (∑' k : Fin n → ℤ, ∏ i, f i (k i)) = ∏ i, ∑' k, f i k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ih, ENNReal.tsum_mul_right]

theorem lattice_product_sum_finite (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : ι → ℤ → ℝ≥0∞) :
    (∑' k : ι → ℤ, ∏ i, f i (k i)) = ∏ i, ∑' k, f i k := by
  let e := Fintype.equivFin ι
  let E : (Fin (Fintype.card ι) → ℤ) ≃ (ι → ℤ) :=
    Equiv.arrowCongr e.symm (Equiv.refl ℤ)
  rw [← E.tsum_eq]
  have hp (k : Fin (Fintype.card ι) → ℤ) :
      (∏ i, f i (E k i)) = ∏ j, f (e.symm j) (k j) := by
    exact Fintype.prod_equiv e (fun i => f i (E k i))
      (fun j => f (e.symm j) (k j)) (by intro i; simp [E])
  simp_rw [hp]
  rw [lattice_product_sum]
  exact Fintype.prod_equiv e.symm _ _ (by intro j; rfl)

theorem FreeLatticeFinitenessStatement_holds : FreeLatticeFinitenessStatement := by
  intro ι _ _ L κ hκ t x y
  let f (i : ι) (k : ℤ) : ℝ :=
    (4*Real.pi*κ i*t.val)^(-1/2 : ℝ) *
      Real.exp (-((y i-x i)+L.val*(k : ℝ))^2/(4*κ i*t.val))
  have hs (i : ι) : Summable (f i) :=
    (shiftedGaussian_summable (4*κ i*t.val) L.val (y i-x i)
      (by have hi := hκ i; have ht := t.property; positivity) L.property).mul_left _
  have hn (i : ι) (k : ℤ) : 0 ≤ f i k := by
    dsimp [f]
    have hi := hκ i
    have ht := t.property
    positivity
  have hg (k : ι → ℤ) : gaussianDensity ι κ t x
      (WithLp.toLp 2 (fun i => y i + L.val*(k i : ℝ))) = ∏ i, f i (k i) := by
    unfold gaussianDensity
    apply Finset.prod_congr rfl
    intro i _
    dsimp [f]
    congr 3
    ring
  unfold freeLatticeMass
  simp_rw [hg, ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i _)]
  rw [lattice_product_sum_finite ι (fun i k => ENNReal.ofReal (f i k))]
  apply ENNReal.prod_ne_top
  intro i _
  rw [← ENNReal.ofReal_tsum_of_nonneg (hn i) (hs i)]
  exact ENNReal.ofReal_ne_top

end SFLean.Full.W.HFKA
