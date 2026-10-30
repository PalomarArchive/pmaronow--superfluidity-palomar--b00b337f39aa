module

public import SFLean.W.RESID15.GramPair

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID15
open SFLean.Full.Entropy

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SigmaFinite μ] [SigmaFinite ν]
    [MeasureTheory.IsSeparable ν]

def sliceImage (U : Lp ℂ 2 ν →ₗᵢ[ℂ] Hilbert ℕ) (f : A × B → ℂ) (X : A) : Hilbert ℕ :=
  U (DEDUP15.rightSlice ν f X)

theorem sliceImage_memLp (U : Lp ℂ 2 ν →ₗᵢ[ℂ] Hilbert ℕ)
    {f : A × B → ℂ} (hf : StronglyMeasurable f) (hLp : MemLp f 2 (μ.prod ν)) :
    MemLp (sliceImage ν U f) 2 μ :=
  U.toContinuousLinearMap.comp_memLp' (DEDUP15.rightSlice_memLp μ ν hf hLp)

theorem sliceImage_norm (U : Lp ℂ 2 ν →ₗᵢ[ℂ] Hilbert ℕ)
    {f : A × B → ℂ} (hf : StronglyMeasurable f) (hLp : MemLp f 2 (μ.prod ν)) :
    ‖(sliceImage_memLp μ ν U hf hLp).toLp (sliceImage ν U f)‖ ^ 2 =
      ‖hLp.toLp f‖ ^ 2 := by
  rw [DEDUP15.toLp_norm_square]
  simp only [sliceImage, U.norm_map]
  rw [← DEDUP15.toLp_norm_square (DEDUP15.rightSlice_memLp μ ν hf hLp)]
  exact DEDUP15.rightSlice_norm μ ν hf hLp

def component (U : Lp ℂ 2 ν →ₗᵢ[ℂ] Hilbert ℕ) (f : A × B → ℂ)
    (hf : StronglyMeasurable f) (hLp : MemLp f 2 (μ.prod ν)) (k : ℕ) : Lp ℂ 2 μ :=
  DEDUP15.basisCoefficient (coordinateBasis ℕ) (sliceImage ν U f)
    (sliceImage_memLp μ ν U hf hLp) k

theorem component_coe (U : Lp ℂ 2 ν →ₗᵢ[ℂ] Hilbert ℕ)
    {f : A × B → ℂ} (hf : StronglyMeasurable f) (hLp : MemLp f 2 (μ.prod ν)) (k : ℕ) :
    component μ ν U f hf hLp k =ᵐ[μ]
      fun X => inner ℂ (frame U k) (DEDUP15.rightSlice ν f X) := by
  simpa only [component, DEDUP15.basisCoefficient, sliceImage, frame_inner] using
    ((sliceImage_memLp μ ν U hf hLp).const_inner (coordinateBasis ℕ k)).coeFn_toLp

theorem component_norm (U : Lp ℂ 2 ν →ₗᵢ[ℂ] Hilbert ℕ)
    {f : A × B → ℂ} (hf : StronglyMeasurable f) (hLp : MemLp f 2 (μ.prod ν)) :
    HasSum (fun k => ‖component μ ν U f hf hLp k‖ ^ 2) (‖hLp.toLp f‖ ^ 2) := by
  convert DEDUP15.basisCoefficient_norm (coordinateBasis ℕ) (sliceImage ν U f)
    (sliceImage_memLp μ ν U hf hLp) using 1
  · rfl
  · exact (sliceImage_norm μ ν U hf hLp).symm

theorem components_square (U : Lp ℂ 2 ν →ₗᵢ[ℂ] Hilbert ℕ)
    (f : ℕ → A × B → ℂ) (hf : ∀ n, StronglyMeasurable (f n))
    (hLp : ∀ n, MemLp (f n) 2 (μ.prod ν))
    (hs : HasSum (fun n => ‖(hLp n).toLp (f n)‖ ^ 2) 1) :
    HasSum (fun t : ℕ × ℕ => ‖component μ ν U (f t.1) (hf t.1) (hLp t.1) t.2‖ ^ 2) 1 := by
  have hr (n : ℕ) := component_norm μ ν U (hf n) (hLp n)
  have ht : Summable (fun t : ℕ × ℕ =>
      ‖component μ ν U (f t.1) (hf t.1) (hLp t.1) t.2‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    exact ⟨fun n => (hr n).summable, by simpa only [(hr _).tsum_eq] using hs.summable⟩
  apply ht.hasSum_iff.mpr
  rw [ht.tsum_prod]
  simpa only [(hr _).tsum_eq] using hs.tsum_eq

theorem components_kernel (U : Lp ℂ 2 ν →ₗᵢ[ℂ] Hilbert ℕ)
    (f : ℕ → A × B → ℂ) (hf : ∀ n, StronglyMeasurable (f n))
    (hLp : ∀ n, MemLp (f n) 2 (μ.prod ν))
    (hs : HasSum (fun n => ‖(hLp n).toLp (f n)‖ ^ 2) 1) :
    ∀ᵐ X ∂μ, ∀ᵐ Y ∂μ,
      (∑' t : ℕ × ℕ,
        component μ ν U (f t.1) (hf t.1) (hLp t.1) t.2 X *
          star (component μ ν U (f t.1) (hf t.1) (hLp t.1) t.2 Y)) =
        ∫ Z, ∑' n, f n (X,Z) * star (f n (Y,Z)) ∂ν := by
  let v : ℕ → A → Hilbert ℕ := fun n => sliceImage ν U (f n)
  have hv (n : ℕ) : MemLp (v n) 2 μ := sliceImage_memLp μ ν U (hf n) (hLp n)
  have hmass : HasSum (fun n => ‖(hv n).toLp (v n)‖ ^ 2) 1 := by
    convert hs using 1
    funext n
    exact sliceImage_norm μ ν U (hf n) (hLp n)
  have hpoint := (DEDUP15.square_series v hv hmass).2
  have hcoef : ∀ᵐ X ∂μ, ∀ t : ℕ × ℕ,
      component μ ν U (f t.1) (hf t.1) (hLp t.1) t.2 X =
        inner ℂ (coordinateBasis ℕ t.2) (v t.1 X) := by
    apply ae_all_iff.mpr
    intro t
    exact ((hv t.1).const_inner (coordinateBasis ℕ t.2)).coeFn_toLp
  have hc := ae_all_iff.mpr (fun n => DEDUP15.rightSlice_coe μ ν (hf n) (hLp n))
  filter_upwards [hpoint, hcoef, hc] with X hX hcoefX hcX
  filter_upwards [hpoint, hcoef, hc] with Y hY hcoefY hcY
  have hsq (Z : A) (hZ : Summable (fun n => ‖v n Z‖ ^ 2)) :
      Summable (fun t : ℕ × ℕ =>
        ‖inner ℂ (coordinateBasis ℕ t.2) (v t.1 Z)‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun n => (OAI.HardSphere.Density.parseval (coordinateBasis ℕ) (v n Z)).summable, ?_⟩
    simpa only [(OAI.HardSphere.Density.parseval (coordinateBasis ℕ) _).tsum_eq] using hZ
  have hp : Summable (fun t : ℕ × ℕ =>
      inner ℂ (coordinateBasis ℕ t.2) (v t.1 X) *
        star (inner ℂ (coordinateBasis ℕ t.2) (v t.1 Y))) := by
    apply Summable.of_norm_bounded (((hsq X hX).add (hsq Y hY)).div_const 2)
    intro t
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖inner ℂ (coordinateBasis ℕ t.2) (v t.1 X)‖ -
      ‖inner ℂ (coordinateBasis ℕ t.2) (v t.1 Y)‖)]
  simp_rw [hcoefX, hcoefY]
  rw [hp.tsum_prod]
  have hparse (n : ℕ) :
      (∑' k, inner ℂ (coordinateBasis ℕ k) (v n X) *
        star (inner ℂ (coordinateBasis ℕ k) (v n Y))) =
        inner ℂ (DEDUP15.rightSlice ν (f n) Y) (DEDUP15.rightSlice ν (f n) X) := by
    rw [← U.inner_map_map]
    change _ = inner ℂ (v n Y) (v n X)
    convert (coordinateBasis ℕ).tsum_inner_mul_inner (v n Y) (v n X) using 1
    apply tsum_congr
    intro k
    rw [← inner_conj_symm (v n Y) (coordinateBasis ℕ k)]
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
        simpa only [v, sliceImage, U.norm_map] using
          DEDUP15.inner_norm_integral_le ν (DEDUP15.rightSlice ν (f n) X)
            (DEDUP15.rightSlice ν (f n) Y)
  rw [← integral_tsum_of_summable_integral_norm hi hn]
  apply tsum_congr
  intro n
  rw [L2.inner_def]
  exact integral_congr_ae (he n).symm

end SFLean.Full.W.RESID15
