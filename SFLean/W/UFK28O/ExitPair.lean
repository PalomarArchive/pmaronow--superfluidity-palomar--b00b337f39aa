module

public import SFLean.W.UFK28O.ExitBound
public import SFLean.W.UFK21S.SchurBound
public import SFLean.Full.Contrib.UFK28S.KernelEstimates

@[expose] public section

/-! Proof of UFK28S's exit pairing bound by a Schur test against normalized free kernels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK28O

open Operators Contrib.BHYP Contrib.HFKA Defs.Paths UFK21S

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

theorem freeDensity_integrable_row (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Duration)
    (x : Periodic ι L) :
    Integrable (fun y => freePeriodicDensity ι L κ t (x, y)) (periodicLaw ι L) := by
  have := HFKA06.periodicLaw_finite ι L
  obtain ⟨C, _, hC⟩ := freePeriodicDensity_bounded ι L κ hκ t
  refine Integrable.of_bound (((measurable_freePeriodicDensity ι L κ hκ t).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable) C
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold freePeriodicDensity; exact ENNReal.toReal_nonneg)]
  exact hC _

theorem freeDensity_integrable_col (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Duration)
    (y : Periodic ι L) :
    Integrable (fun x => freePeriodicDensity ι L κ t (x, y)) (periodicLaw ι L) := by
  have := HFKA06.periodicLaw_finite ι L
  obtain ⟨C, _, hC⟩ := freePeriodicDensity_bounded ι L κ hκ t
  refine Integrable.of_bound (((measurable_freePeriodicDensity ι L κ hκ t).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable) C
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold freePeriodicDensity; exact ENNReal.toReal_nonneg)]
  exact hC _

/-- Total weight of the dominating kernel. -/
def boundWeight (κ : ι → ℝ) (δ A : ℝ) (t : Duration) : ℝ := A + ∑ i, farWeight ι κ δ t i

theorem boundKernel_row (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (δ A : ℝ) (t : Duration)
    (x : Periodic ι L) :
    (∫ y, boundKernel ι L κ δ A t (x, y) ∂periodicLaw ι L) = boundWeight ι κ δ A t := by
  unfold boundKernel boundWeight
  rw [integral_add ((freeDensity_integrable_row ι L κ hκ t x).const_mul A)
    (integrable_finsetSum _ fun i _ =>
      (freeDensity_integrable_row ι L _ (doubled_pos ι κ hκ i) t x).const_mul _),
    integral_const_mul, freePeriodicDensity_row ι L κ hκ t x, mul_one,
    integral_finsetSum _ fun i _ =>
      (freeDensity_integrable_row ι L _ (doubled_pos ι κ hκ i) t x).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, freePeriodicDensity_row ι L _ (doubled_pos ι κ hκ i) t x, mul_one]

theorem boundKernel_col (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (δ A : ℝ) (t : Duration)
    (y : Periodic ι L) :
    (∫ x, boundKernel ι L κ δ A t (x, y) ∂periodicLaw ι L) = boundWeight ι κ δ A t := by
  unfold boundKernel boundWeight
  rw [integral_add ((freeDensity_integrable_col ι L κ hκ t y).const_mul A)
    (integrable_finsetSum _ fun i _ =>
      (freeDensity_integrable_col ι L _ (doubled_pos ι κ hκ i) t y).const_mul _),
    integral_const_mul, freePeriodicDensity_col ι L κ hκ t y, mul_one,
    integral_finsetSum _ fun i _ =>
      (freeDensity_integrable_col ι L _ (doubled_pos ι κ hκ i) t y).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, freePeriodicDensity_col ι L _ (doubled_pos ι κ hκ i) t y, mul_one]

theorem boundKernel_nonneg (κ : ι → ℝ) (δ A : ℝ) (hA : 0 ≤ A) (t : Duration)
    (z : Periodic ι L × Periodic ι L) : 0 ≤ boundKernel ι L κ δ A t z := by
  unfold boundKernel freePeriodicDensity
  exact add_nonneg (mul_nonneg hA ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun i _ => mul_nonneg (farWeight_nonneg ι κ δ t i) ENNReal.toReal_nonneg)

theorem boundKernel_measurable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (δ A : ℝ) (t : Duration) :
    Measurable (boundKernel ι L κ δ A t) := by
  unfold boundKernel
  exact ((measurable_freePeriodicDensity ι L κ hκ t).const_mul A).add
    (Finset.measurable_sum _ fun i _ =>
      (measurable_freePeriodicDensity ι L _ (doubled_pos ι κ hκ i) t).const_mul _)

theorem boundKernel_bounded (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (δ A : ℝ) (hA : 0 ≤ A)
    (t : Duration) : ∃ C : ℝ, ∀ z, boundKernel ι L κ δ A t z ≤ C := by
  obtain ⟨C0, _, h0⟩ := freePeriodicDensity_bounded ι L κ hκ t
  choose C _ hC using fun i => freePeriodicDensity_bounded ι L _ (doubled_pos ι κ hκ i) t
  refine ⟨A * C0 + ∑ i, farWeight ι κ δ t i * C i, fun z => ?_⟩
  unfold boundKernel
  exact add_le_add (mul_le_mul_of_nonneg_left (h0 z) hA)
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC i z) (farWeight_nonneg ι κ δ t i))

/-- Schur test for a kernel dominated by the bound kernel on the support of the input. -/
theorem schur_exit (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (δ A : ℝ) (hA : 0 < A) (t : Duration)
    (K : Set (Periodic ι L)) (D : Periodic ι L → Periodic ι L → ℂ)
    (hD : ∀ x y, y ∈ K → ‖D x y‖ ≤ boundKernel ι L κ δ A t (x, y))
    {f : Periodic ι L → ℂ} (hfK : ∀ y, y ∉ K → f y = 0) (hfm : MemLp f 2 (periodicLaw ι L))
    (g : PeriodicL2 ι L)
    (hI : Integrable (kernelPair (periodicLaw ι L) D (hfm.toLp f) g)
      ((periodicLaw ι L).prod (periodicLaw ι L))) :
    ‖∫ z, kernelPair (periodicLaw ι L) D (hfm.toLp f) g z
      ∂((periodicLaw ι L).prod (periodicLaw ι L))‖ ≤
        boundWeight ι κ δ A t * ‖hfm.toLp f‖ * ‖g‖ := by
  classical
  have := HFKA06.periodicLaw_finite ι L
  set b := boundWeight ι κ δ A t with hb_def
  have hb : 0 < b := by
    rw [hb_def, boundWeight]
    exact add_pos_of_pos_of_nonneg hA
      (Finset.sum_nonneg fun i _ => farWeight_nonneg ι κ δ t i)
  let q : Periodic ι L × Periodic ι L → ℝ := fun z => boundKernel ι L κ δ A t z / b
  let D' : Periodic ι L → Periodic ι L → ℂ := fun x y => if y ∈ K then D x y else 0
  have hae : kernelPair (periodicLaw ι L) D (hfm.toLp f) g =ᵐ[(periodicLaw ι L).prod
      (periodicLaw ι L)] kernelPair (periodicLaw ι L) D' (hfm.toLp f) g := by
    filter_upwards [Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      hfm.coeFn_toLp] with z hz
    simp only [kernelPair, D']
    split_ifs with hy
    · rfl
    · rw [hz, hfK _ hy]
      simp
  obtain ⟨Cq, hCq⟩ := boundKernel_bounded ι L κ hκ δ A hA.le t
  have hmain := schur_pairing_bound (periodicLaw ι L) q
    ((boundKernel_measurable ι L κ hκ δ A t).div_const b)
    (fun z => div_nonneg (boundKernel_nonneg ι L κ δ A hA.le t z) hb.le)
    (Cq / b) (fun z => div_le_div_of_nonneg_right (hCq z) hb.le)
    (fun x => by
      simp only [q]
      rw [integral_div, boundKernel_row ι L κ hκ δ A t x, div_self hb.ne'])
    (fun y => by
      simp only [q]
      rw [integral_div, boundKernel_col ι L κ hκ δ A t y, div_self hb.ne'])
    b hb.le D'
    (fun x y => by
      simp only [D', q]
      rw [mul_div_cancel₀ _ hb.ne']
      split_ifs with hy
      · exact hD x y hy
      · rw [norm_zero]
        exact boundKernel_nonneg ι L κ δ A hA.le t _)
    (hfm.toLp f) g (hI.congr hae)
  rw [integral_congr_ae hae]
  exact hmain

theorem exp_neg_div_le (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    Real.exp (-a / t) ≤ 24 / a^4 * t^4 := by
  have h := Real.pow_div_factorial_le_exp (x := a / t) (by positivity) 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h
  have hpos : 0 < (a / t)^4 / 24 := by positivity
  rw [neg_div, Real.exp_neg]
  calc
    (Real.exp (a / t))⁻¹ ≤ ((a / t)^4 / 24)⁻¹ := inv_anti₀ hpos h
    _ = 24 / a^4 * t^4 := by
      field_simp

theorem PeriodicExitPairBoundStatement_holds : Contrib.UFK28S.PeriodicExitPairBoundStatement := by
  intro ι _ _ L κ hκ G hG f hf _ hs hfm
  have hfact : Fact (0 < L.val) := ⟨L.property⟩
  have := HFKA06.periodicLaw_finite ι L
  have hK : IsCompact (tsupport f) := (isClosed_tsupport f).isCompact
  obtain ⟨δ, hδ, hKG⟩ := hK.exists_cthickening_subset_open hG hs
  obtain ⟨c, M, hc, hM, hnear⟩ :=
    UFK28S.near_bridge_exit_bound ι L κ hκ G (tsupport f) δ hδ hKG
  set C0 : ℝ := M * (24 / c^4) + ∑ i, Real.sqrt 2 * (24 / (δ^2 / (32 * κ i))^4) with hC0
  have hC0n : 0 ≤ C0 := by
    rw [hC0]
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by
      have := hκ i
      positivity)
  refine ⟨C0 * ‖hfm.toLp f‖, by positivity, fun g n => ?_⟩
  set t : Duration := ⟨bufferTime n, W.HFKA.bufferTime_pos n⟩ with ht_def
  have htv : t.val = bufferTime n := rfl
  have htp : 0 < t.val := t.property
  have hA : 0 < M * Real.exp (-c / t.val) := by positivity
  have hI : Integrable (kernelPair (periodicLaw ι L)
      (fun x y => periodicKernel ι L κ univ (fun _ => 0) t x y -
        periodicKernel ι L κ G (fun _ => 0) t x y) (hfm.toLp f) g)
      ((periodicLaw ι L).prod (periodicLaw ι L)) := by
    refine ((HFKA06.kernelPair_zero_integrable ι L κ hκ univ isOpen_univ t (hfm.toLp f) g).sub
      (HFKA06.kernelPair_zero_integrable ι L κ hκ G hG t (hfm.toLp f) g)).congr
        (Eventually.of_forall fun z => ?_)
    simp only [kernelPair, Pi.sub_apply]
    ring
  have hS := schur_exit ι L κ hκ δ (M * Real.exp (-c / t.val)) hA t (tsupport f)
    (fun x y => periodicKernel ι L κ univ (fun _ => 0) t x y -
      periodicKernel ι L κ G (fun _ => 0) t x y)
    (fun x y hy => kernel_diff_bound ι L κ hκ G (tsupport f) hG δ hδ c M hM hnear t x y hy)
    (fun y hy => image_eq_zero_of_notMem_tsupport hy) hfm g hI
  have hW : boundWeight ι κ δ (M * Real.exp (-c / t.val)) t ≤ C0 * (bufferTime n)^4 := by
    rw [boundWeight, hC0, add_mul, Finset.sum_mul]
    apply add_le_add
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (htv ▸ exp_neg_div_le c t.val hc htp) hM.le
    · refine Finset.sum_le_sum fun i _ => ?_
      have hκi := hκ i
      rw [farWeight, mul_assoc (Real.sqrt 2)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have he : -δ^2 / (32 * κ i * t.val) = -(δ^2 / (32 * κ i)) / t.val := by
        field_simp
      rw [he, ← htv]
      exact exp_neg_div_le _ _ (by positivity) htp
  calc
    ‖Contrib.UFK28S.exitPair ι L κ G (hfm.toLp f) g n‖
        ≤ boundWeight ι κ δ (M * Real.exp (-c / t.val)) t * ‖hfm.toLp f‖ * ‖g‖ := hS
    _ ≤ C0 * (bufferTime n)^4 * ‖hfm.toLp f‖ * ‖g‖ := by gcongr
    _ = C0 * ‖hfm.toLp f‖ * (bufferTime n)^4 * ‖g‖ := by ring

end SFLean.Full.W.UFK28O
