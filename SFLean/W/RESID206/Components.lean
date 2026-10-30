module

public import SFLean.W.RESID15.ProductVectors

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID206

variable {A B J : Type*} [MeasurableSpace A] [MeasurableSpace B] [Countable J]
    (μ : Measure A) (ν : Measure B) [SigmaFinite μ] [SigmaFinite ν]
    [MeasureTheory.IsSeparable ν]

/-- Coefficients of an L2 slice in the supplied basis of the discarded space. -/
def component (b : HilbertBasis J ℂ (Lp ℂ 2 ν)) (f : A × B → ℂ)
    (hf : StronglyMeasurable f) (hLp : MemLp f 2 (μ.prod ν)) (k : J) : Lp ℂ 2 μ :=
  DEDUP15.basisCoefficient b (DEDUP15.rightSlice ν f)
    (DEDUP15.rightSlice_memLp μ ν hf hLp) k

omit [Countable J] in
theorem component_coe (b : HilbertBasis J ℂ (Lp ℂ 2 ν))
    {f : A × B → ℂ} (hf : StronglyMeasurable f) (hLp : MemLp f 2 (μ.prod ν)) (k : J) :
    component μ ν b f hf hLp k =ᵐ[μ]
      fun X => inner ℂ (b k) (DEDUP15.rightSlice ν f X) :=
  ((DEDUP15.rightSlice_memLp μ ν hf hLp).const_inner (b k)).coeFn_toLp

theorem component_norm (b : HilbertBasis J ℂ (Lp ℂ 2 ν))
    {f : A × B → ℂ} (hf : StronglyMeasurable f) (hLp : MemLp f 2 (μ.prod ν)) :
    HasSum (fun k => ‖component μ ν b f hf hLp k‖ ^ 2) (‖hLp.toLp f‖ ^ 2) := by
  simpa only [component, DEDUP15.rightSlice_norm μ ν hf hLp] using
    DEDUP15.basisCoefficient_norm b (DEDUP15.rightSlice ν f)
      (DEDUP15.rightSlice_memLp μ ν hf hLp)

theorem components_square (b : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : ℕ → A × B → ℂ) (hf : ∀ n, StronglyMeasurable (f n))
    (hLp : ∀ n, MemLp (f n) 2 (μ.prod ν))
    (hs : HasSum (fun n => ‖(hLp n).toLp (f n)‖ ^ 2) 1) :
    HasSum (fun t : ℕ × J => ‖component μ ν b (f t.1) (hf t.1) (hLp t.1) t.2‖ ^ 2) 1 := by
  have hr (n : ℕ) := component_norm μ ν b (hf n) (hLp n)
  have ht : Summable (fun t : ℕ × J =>
      ‖component μ ν b (f t.1) (hf t.1) (hLp t.1) t.2‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    exact ⟨fun n => (hr n).summable, by simpa only [(hr _).tsum_eq] using hs.summable⟩
  apply ht.hasSum_iff.mpr
  rw [ht.tsum_prod]
  simpa only [(hr _).tsum_eq] using hs.tsum_eq

theorem components_kernel (b : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : ℕ → A × B → ℂ) (hf : ∀ n, StronglyMeasurable (f n))
    (hLp : ∀ n, MemLp (f n) 2 (μ.prod ν))
    (hs : HasSum (fun n => ‖(hLp n).toLp (f n)‖ ^ 2) 1) :
    ∀ᵐ X ∂μ, ∀ᵐ Y ∂μ,
      (∑' t : ℕ × J,
        component μ ν b (f t.1) (hf t.1) (hLp t.1) t.2 X *
          star (component μ ν b (f t.1) (hf t.1) (hLp t.1) t.2 Y)) =
        ∫ Z, ∑' n, f n (X,Z) * star (f n (Y,Z)) ∂ν := by
  let v : ℕ → A → Lp ℂ 2 ν := fun n => DEDUP15.rightSlice ν (f n)
  have hv (n : ℕ) : MemLp (v n) 2 μ := DEDUP15.rightSlice_memLp μ ν (hf n) (hLp n)
  have hmass : HasSum (fun n => ‖(hv n).toLp (v n)‖ ^ 2) 1 := by
    convert hs using 1
    funext n
    exact DEDUP15.rightSlice_norm μ ν (hf n) (hLp n)
  have hpoint := (DEDUP15.square_series v hv hmass).2
  have hcoef : ∀ᵐ X ∂μ, ∀ t : ℕ × J,
      component μ ν b (f t.1) (hf t.1) (hLp t.1) t.2 X =
        inner ℂ (b t.2) (v t.1 X) := by
    apply ae_all_iff.mpr
    intro t
    exact ((hv t.1).const_inner (b t.2)).coeFn_toLp
  have hc := ae_all_iff.mpr (fun n => DEDUP15.rightSlice_coe μ ν (hf n) (hLp n))
  filter_upwards [hpoint, hcoef, hc] with X hX hcoefX hcX
  filter_upwards [hpoint, hcoef, hc] with Y hY hcoefY hcY
  have hsq (Z : A) (hZ : Summable (fun n => ‖v n Z‖ ^ 2)) :
      Summable (fun t : ℕ × J =>
        ‖inner ℂ (b t.2) (v t.1 Z)‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun n => (OAI.HardSphere.Density.parseval b (v n Z)).summable, ?_⟩
    simpa only [(OAI.HardSphere.Density.parseval b _).tsum_eq] using hZ
  have hp : Summable (fun t : ℕ × J =>
      inner ℂ (b t.2) (v t.1 X) *
        star (inner ℂ (b t.2) (v t.1 Y))) := by
    apply Summable.of_norm_bounded (((hsq X hX).add (hsq Y hY)).div_const 2)
    intro t
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖inner ℂ (b t.2) (v t.1 X)‖ -
      ‖inner ℂ (b t.2) (v t.1 Y)‖)]
  simp_rw [hcoefX, hcoefY]
  rw [hp.tsum_prod]
  have hparse (n : ℕ) :
      (∑' k, inner ℂ (b k) (v n X) *
        star (inner ℂ (b k) (v n Y))) =
        inner ℂ (DEDUP15.rightSlice ν (f n) Y) (DEDUP15.rightSlice ν (f n) X) := by
    change _ = inner ℂ (v n Y) (v n X)
    convert b.tsum_inner_mul_inner (v n Y) (v n X) using 1
    apply tsum_congr
    intro k
    rw [← inner_conj_symm (v n Y) (b k)]
    simp only [starRingEnd_apply, mul_comm]
  simp_rw [hparse]
  have he (n : ℕ) : (fun Z => f n (X,Z) * star (f n (Y,Z))) =ᵐ[ν]
      fun Z => DEDUP15.rightSlice ν (f n) X Z * star (DEDUP15.rightSlice ν (f n) Y Z) := by
    filter_upwards [(hcX n).2, (hcY n).2] with Z hZX hZY
    rw [hZX, hZY]
  have hi (n : ℕ) : Integrable (fun Z => f n (X,Z) * star (f n (Y,Z))) ν :=
    (L2.integrable_inner (DEDUP15.rightSlice ν (f n) Y)
      (DEDUP15.rightSlice ν (f n) X)).congr (he n).symm
  have hn : Summable (fun n => ∫ Z, ‖f n (X,Z) * star (f n (Y,Z))‖ ∂ν) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (f := fun n => (‖v n X‖ ^ 2 + ‖v n Y‖ ^ 2) / 2) _ ((hX.add hY).div_const 2)
    intro n
    calc
      _ = ∫ Z, ‖DEDUP15.rightSlice ν (f n) X Z *
          star (DEDUP15.rightSlice ν (f n) Y Z)‖ ∂ν :=
        integral_congr_ae ((he n).fun_comp norm)
      _ ≤ _ := by
        simpa only [v] using
          DEDUP15.inner_norm_integral_le ν (DEDUP15.rightSlice ν (f n) X)
            (DEDUP15.rightSlice ν (f n) Y)
  rw [← integral_tsum_of_summable_integral_norm hi hn]
  apply tsum_congr
  intro n
  rw [L2.inner_def]
  exact integral_congr_ae (he n).symm

omit [Countable J] in
theorem component_pair (b : HilbertBasis J ℂ (Lp ℂ 2 ν))
    {f : A × B → ℂ} (hf : StronglyMeasurable f) (hLp : MemLp f 2 (μ.prod ν))
    (u : Lp ℂ 2 μ) (k : J) :
    inner ℂ u (component μ ν b f hf hLp k) =
      inner ℂ (RESID15.productVector μ ν u (b k)) (hLp.toLp f) := by
  rw [L2.inner_def, RESID15.product_inner_integral]
  rw [integral_prod _ (RESID15.product_inner_integrable μ ν u (b k) hLp)]
  apply integral_congr_ae
  filter_upwards [component_coe μ ν b hf hLp k, DEDUP15.rightSlice_coe μ ν hf hLp]
    with X hc hs
  rw [hc]
  simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm]
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hs.2] with Z hZ
  simp only [RCLike.inner_apply, starRingEnd_apply, hZ, star_mul]
  ring

end SFLean.Full.W.RESID206
