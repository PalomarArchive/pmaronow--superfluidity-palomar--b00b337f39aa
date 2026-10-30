module

public import SFLean.W.OPW020.RellichScaled
public import SFLean.W.OPW020.Coordinates

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology ENNReal
namespace SFLean.Full.W.OPW020

/-- The two real components of a complex scalar. -/
def complexPart (b : Bool) : ℂ →L[ℝ] ℝ := if b then Complex.reCLM else Complex.imCLM

lemma complexPart_sq_le (b : Bool) (z : ℂ) : (complexPart b z)^2 ≤ ‖z‖^2 := by
  cases b <;> simp only [complexPart, Bool.false_eq_true, ↓reduceIte,
    Complex.reCLM_apply, Complex.imCLM_apply]
  · nlinarith [Complex.sq_norm_sub_sq_im z, sq_nonneg z.re]
  · nlinarith [Complex.sq_norm_sub_sq_re z, sq_nonneg z.im]

lemma complex_norm_sq_parts (z : ℂ) :
    ‖z‖^2 = (complexPart true z)^2 + (complexPart false z)^2 := by
  rw [Complex.sq_norm]
  simp [complexPart, Complex.normSq_apply, pow_two]

/-- The complex coordinate derivative on the real product space. -/
def complexDerivative {d : ℕ} (f : (Fin d → ℝ) → ℂ) (i : Fin d) (x : Fin d → ℝ) : ℂ :=
  fderiv ℝ f x (Pi.single i 1)

lemma complexPart_derivative {d : ℕ} (f : (Fin d → ℝ) → ℂ)
    (hf : ContDiff ℝ ∞ f) (b : Bool) (x : Fin d → ℝ) (i : Fin d) :
    coordPartial (fun y => complexPart b (f y)) x i =
      complexPart b (complexDerivative f i x) := by
  have h := ((complexPart b).hasFDerivAt.comp x
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun T : (Fin d → ℝ) →L[ℝ] ℝ => T (Pi.single i 1)) h

lemma complexDerivative_continuous {d : ℕ} (f : (Fin d → ℝ) → ℂ)
    (hf : ContDiff ℝ ∞ f) (i : Fin d) : Continuous (complexDerivative f i) :=
  ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous

lemma part_integral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) (b : Bool) (s : Set X) :
    (∫ x in s, (complexPart b (f x))^2 ∂μ) ≤ ∫ x, ‖f x‖^2 ∂μ := by
  have hi : Integrable (fun x => ‖f x‖^2) μ := hf.integrable_norm_pow (by decide)
  have hp : Integrable (fun x => (complexPart b (f x))^2) μ := by
    apply hi.mono' (((complexPart b).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable).pow 2)
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact complexPart_sq_le b (f x))
  exact (setIntegral_le_integral hp (Eventually.of_forall (fun _ => sq_nonneg _))).trans
    (integral_mono hp hi (fun x => complexPart_sq_le b (f x)))

/-- Compactness of complex smooth functions with a common compact cube support and bounded energy. -/
theorem complex_cube_subsequence {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r)
    (f : ℕ → (Fin d → ℝ) → ℂ) (hfd : ∀ j, ContDiff ℝ ∞ (f j))
    (hfs : ∀ j, support (f j) ⊆ realScaledCube d 0 r)
    (hf : ∀ j, MemLp (f j) 2 (standardLaw _))
    (hg : ∀ j i, MemLp (complexDerivative (f j) i) 2 (standardLaw _))
    {C : ℝ} (hC : 0 < C)
    (hb : ∀ j, (∫ x, ‖f j x‖^2 ∂standardLaw _) +
      (∑ i, ∫ x, ‖complexDerivative (f j) i x‖^2 ∂standardLaw _) ≤ C) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ CauchySeq (fun j => (hf (ν j)).toLp (f (ν j))) := by
  let W : Bool → ℕ → (Fin d → ℝ) → ℝ := fun b j x => complexPart b (f j x)
  have hW (b : Bool) (j : ℕ) : ContDiff ℝ ∞ (W b j) :=
    (complexPart b).contDiff.comp (hfd j)
  have hbound (b : Bool) (j : ℕ) :
      (∫ x in realScaledCube d 0 r, (W b j x)^2 ∂standardLaw _) +
      (∫ x in realScaledCube d 0 r, ∑ i, (coordPartial (W b j) x i)^2
        ∂standardLaw _) ≤ C := by
    have hv := part_integral_bound (hf j) b (realScaledCube d 0 r)
    have hd : (∫ x in realScaledCube d 0 r, ∑ i, (coordPartial (W b j) x i)^2
        ∂standardLaw _) ≤ ∑ i, ∫ x, ‖complexDerivative (f j) i x‖^2 ∂standardLaw _ := by
      rw [integral_finsetSum]
      · apply Finset.sum_le_sum
        intro i _
        simp only [W, complexPart_derivative _ (hfd j)]
        exact part_integral_bound (hg j i) b (realScaledCube d 0 r)
      · intro i _
        exact ((real_coordPartial_smooth (W b j) (hW b j) i).continuous.pow 2).continuousOn.integrableOn_compact
          (realScaledCube_isCompact d 0 r)
    exact (add_le_add hv hd).trans (hb j)
  obtain ⟨ν, hν, hνc⟩ := real_scaledCube_energy_subsequence 0 hr W hW hC hbound
  refine ⟨ν, hν, Metric.cauchySeq_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hνc true (ε^2/2) (by positivity)
  obtain ⟨M₂, hM₂⟩ := hνc false (ε^2/2) (by positivity)
  refine ⟨max M₁ M₂, fun i hi j hj => ?_⟩
  have h1 := hM₁ i (le_of_max_le_left hi) j (le_of_max_le_left hj)
  have h2 := hM₂ i (le_of_max_le_right hi) j (le_of_max_le_right hj)
  have heq : ‖(hf (ν i)).toLp (f (ν i)) - (hf (ν j)).toLp (f (ν j))‖^2 =
      (∫ x in realScaledCube d 0 r, (W true (ν i) x - W true (ν j) x)^2 ∂standardLaw _) +
      (∫ x in realScaledCube d 0 r, (W false (ν i) x - W false (ν j) x)^2 ∂standardLaw _) := by
    rw [← MemLp.toLp_sub, norm_sq_toLp]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := realScaledCube d 0 r) (fun x hx => ?_)]
    · simp only [Pi.sub_apply, complex_norm_sq_parts, map_sub]
      exact integral_add
        ((((hW true (ν i)).continuous.sub (hW true (ν j)).continuous).pow 2).continuousOn.integrableOn_compact
          (realScaledCube_isCompact d 0 r))
        ((((hW false (ν i)).continuous.sub (hW false (ν j)).continuous).pow 2).continuousOn.integrableOn_compact
          (realScaledCube_isCompact d 0 r))
    · have hfi : f (ν i) x = 0 := notMem_support.mp (fun hx' => hx (hfs (ν i) hx'))
      have hfj : f (ν j) x = 0 := notMem_support.mp (fun hx' => hx (hfs (ν j) hx'))
      simp [hfi, hfj]
  rw [dist_eq_norm]
  have hh : ‖(hf (ν i)).toLp (f (ν i)) - (hf (ν j)).toLp (f (ν j))‖^2 < ε^2 := by
    rw [heq]
    linarith
  nlinarith [norm_nonneg ((hf (ν i)).toLp (f (ν i)) - (hf (ν j)).toLp (f (ν j)))]

end SFLean.Full.W.OPW020
