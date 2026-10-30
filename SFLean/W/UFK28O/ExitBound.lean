module

public import SFLean.W.UFK28O.ExitKernel

@[expose] public section

/-! Pointwise domination of the exit-killed kernel by free periodic Gaussian kernels with
exponentially small weights, when the terminal point lies in a compact subset. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK28O

open Operators Contrib.BHYP Contrib.HFKA Defs.Paths UFK21S

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

/-- The doubled rate in one coordinate. -/
def doubled (κ : ι → ℝ) (i : ι) : ι → ℝ := Function.update κ i (2 * κ i)

theorem doubled_pos (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (i : ι) : ∀ j, 0 < doubled ι κ i j := by
  intro j
  rw [doubled, Function.update_apply]
  split_ifs
  · linarith [hκ i]
  · exact hκ j

/-- The exponentially small far weights. -/
def farWeight (κ : ι → ℝ) (δ : ℝ) (t : Duration) (i : ι) : ℝ :=
  Real.sqrt 2 * Real.exp (-δ^2 / (32 * κ i * t.val))

theorem farWeight_nonneg (κ : ι → ℝ) (δ : ℝ) (t : Duration) (i : ι) :
    0 ≤ farWeight ι κ δ t i :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)

/-- The dominating kernel. -/
def boundKernel (κ : ι → ℝ) (δ A : ℝ) (t : Duration) (z : Periodic ι L × Periodic ι L) : ℝ :=
  A * freePeriodicDensity ι L κ t z +
    ∑ i, farWeight ι κ δ t i * freePeriodicDensity ι L (doubled ι κ i) t z

theorem exitTerm_bound (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G K : Set (Periodic ι L))
    (hG : IsOpen G) (δ : ℝ) (hδ : 0 < δ) (c M : ℝ) (hM : 0 < M)
    (hnear : ∀ (t : Duration) (x y : Euclidean ι),
      periodicProject ι L (fun i => y i) ∈ K → (∀ i, |x i - y i| ≤ δ / 2) →
      bridgeNoiseLaw ι {noise | ¬∀ s : Time,
        periodicProject ι L (fun i => bridgePoint ι κ t x y noise s i) ∈ G} ≤
          ENNReal.ofReal (M * Real.exp (-c / t.val)))
    (t : Duration) (x y : Periodic ι L) (hy : y ∈ K) (k : ι → ℤ) :
    exitTerm ι L κ G t x y k ≤
      M * Real.exp (-c / t.val) * gaussianDensity ι κ t (startPt ι L x) (endPt ι L y k) +
      ∑ i, farWeight ι κ δ t i *
        gaussianDensity ι (doubled ι κ i) t (startPt ι L x) (endPt ι L y k) := by
  have hp := W.HFKA.gaussianDensity_nonneg ι κ hκ t (startPt ι L x) (endPt ι L y k)
  have hs0 := survProb_nonneg ι L κ G hG t (startPt ι L x) (endPt ι L y k)
  have hs1 := survProb_le_one ι L κ G hG t (startPt ι L x) (endPt ι L y k)
  have hterm (i : ι) : 0 ≤ farWeight ι κ δ t i *
      gaussianDensity ι (doubled ι κ i) t (startPt ι L x) (endPt ι L y k) :=
    mul_nonneg (farWeight_nonneg ι κ δ t i)
      (W.HFKA.gaussianDensity_nonneg ι _ (doubled_pos ι κ hκ i) t _ _)
  have hsum : 0 ≤ ∑ i, farWeight ι κ δ t i *
      gaussianDensity ι (doubled ι κ i) t (startPt ι L x) (endPt ι L y k) :=
    Finset.sum_nonneg fun i _ => hterm i
  by_cases hn : ∀ i, |startPt ι L x i - endPt ι L y k i| ≤ δ / 2
  · have hb := hnear t (startPt ι L x) (endPt ι L y k)
      (by rw [project_endPt]; exact hy) hn
    have hexit : 1 - survProb ι L κ G t (startPt ι L x) (endPt ι L y k) ≤
        M * Real.exp (-c / t.val) := by
      rw [one_sub_survProb ι L κ G hG, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb
    calc
      _ ≤ gaussianDensity ι κ t (startPt ι L x) (endPt ι L y k) * (M * Real.exp (-c / t.val)) :=
        mul_le_mul_of_nonneg_left hexit hp
      _ = M * Real.exp (-c / t.val) * gaussianDensity ι κ t (startPt ι L x) (endPt ι L y k) := by
        ring
      _ ≤ _ := le_add_of_nonneg_right hsum
  · simp only [not_forall, not_le] at hn
    obtain ⟨i, hi⟩ := hn
    have hfar := gaussian_far ι κ hκ t (startPt ι L x) (endPt ι L y k) i δ hδ.le hi.le
    calc
      _ ≤ gaussianDensity ι κ t (startPt ι L x) (endPt ι L y k) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hp
      _ ≤ farWeight ι κ δ t i *
          gaussianDensity ι (doubled ι κ i) t (startPt ι L x) (endPt ι L y k) := by
        rw [mul_one]
        exact hfar
      _ ≤ ∑ i, farWeight ι κ δ t i *
          gaussianDensity ι (doubled ι κ i) t (startPt ι L x) (endPt ι L y k) :=
        Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem freePeriodicMass_ne_top (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Duration)
    (z : Periodic ι L × Periodic ι L) : freePeriodicMass ι L κ t z ≠ ⊤ :=
  W.HFKA.FreeLatticeFinitenessStatement_holds ι L κ hκ t _ _

theorem kernel_diff_bound (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G K : Set (Periodic ι L))
    (hG : IsOpen G) (δ : ℝ) (hδ : 0 < δ) (c M : ℝ) (hM : 0 < M)
    (hnear : ∀ (t : Duration) (x y : Euclidean ι),
      periodicProject ι L (fun i => y i) ∈ K → (∀ i, |x i - y i| ≤ δ / 2) →
      bridgeNoiseLaw ι {noise | ¬∀ s : Time,
        periodicProject ι L (fun i => bridgePoint ι κ t x y noise s i) ∈ G} ≤
          ENNReal.ofReal (M * Real.exp (-c / t.val)))
    (t : Duration) (x y : Periodic ι L) (hy : y ∈ K) :
    ‖periodicKernel ι L κ univ (fun _ => 0) t x y - periodicKernel ι L κ G (fun _ => 0) t x y‖ ≤
      boundKernel ι L κ δ (M * Real.exp (-c / t.val)) t (x, y) := by
  set A := M * Real.exp (-c / t.val) with hA_def
  have hA : 0 ≤ A := by positivity
  rw [kernel_diff_eq ι L κ hκ G hG t x y, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  have hterm (k : ι → ℤ) : ENNReal.ofReal (exitTerm ι L κ G t x y k) ≤
      ENNReal.ofReal A * ENNReal.ofReal (gaussianDensity ι κ t (startPt ι L x) (endPt ι L y k)) +
      ∑ i, ENNReal.ofReal (farWeight ι κ δ t i) * ENNReal.ofReal
        (gaussianDensity ι (doubled ι κ i) t (startPt ι L x) (endPt ι L y k)) := by
    have hp := W.HFKA.gaussianDensity_nonneg ι κ hκ t (startPt ι L x) (endPt ι L y k)
    have hq (i : ι) := W.HFKA.gaussianDensity_nonneg ι _ (doubled_pos ι κ hκ i) t
      (startPt ι L x) (endPt ι L y k)
    calc
      _ ≤ ENNReal.ofReal (A * gaussianDensity ι κ t (startPt ι L x) (endPt ι L y k) +
          ∑ i, farWeight ι κ δ t i *
            gaussianDensity ι (doubled ι κ i) t (startPt ι L x) (endPt ι L y k)) :=
        ENNReal.ofReal_le_ofReal
          (exitTerm_bound ι L κ hκ G K hG δ hδ c M hM hnear t x y hy k)
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg hA hp)
          (Finset.sum_nonneg fun i _ => mul_nonneg (farWeight_nonneg ι κ δ t i) (hq i)),
          ENNReal.ofReal_sum_of_nonneg
            (fun i _ => mul_nonneg (farWeight_nonneg ι κ δ t i) (hq i)),
          ENNReal.ofReal_mul hA]
        congr 1
        exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (farWeight_nonneg ι κ δ t i)
  have hsum : (∑' k, ENNReal.ofReal (exitTerm ι L κ G t x y k)) ≤
      ENNReal.ofReal A * freePeriodicMass ι L κ t (x, y) +
      ∑ i, ENNReal.ofReal (farWeight ι κ δ t i) * freePeriodicMass ι L (doubled ι κ i) t (x, y) := by
    calc
      _ ≤ ∑' k, (ENNReal.ofReal A * ENNReal.ofReal
            (gaussianDensity ι κ t (startPt ι L x) (endPt ι L y k)) +
          ∑ i, ENNReal.ofReal (farWeight ι κ δ t i) * ENNReal.ofReal
            (gaussianDensity ι (doubled ι κ i) t (startPt ι L x) (endPt ι L y k))) :=
        ENNReal.tsum_le_tsum hterm
      _ = _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left,
          Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        simp_rw [ENNReal.tsum_mul_left]
        rfl
  have hfin : ENNReal.ofReal A * freePeriodicMass ι L κ t (x, y) +
      ∑ i, ENNReal.ofReal (farWeight ι κ δ t i) * freePeriodicMass ι L (doubled ι κ i) t (x, y)
        ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (freePeriodicMass_ne_top ι L κ hκ t _), ?_⟩
    exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (freePeriodicMass_ne_top ι L _ (doubled_pos ι κ hκ i) t _)
  refine (ENNReal.toReal_mono hfin hsum).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (freePeriodicMass_ne_top ι L κ hκ t _))
    (ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (freePeriodicMass_ne_top ι L _ (doubled_pos ι κ hκ i) t _)),
    ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (freePeriodicMass_ne_top ι L _ (doubled_pos ι κ hκ i) t _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hA, boundKernel]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (farWeight_nonneg ι κ δ t i)]
  rfl

end SFLean.Full.W.UFK28O
