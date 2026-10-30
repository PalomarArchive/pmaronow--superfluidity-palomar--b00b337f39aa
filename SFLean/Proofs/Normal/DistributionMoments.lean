module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

/-!
# Distributional transport of first and second moments

Source: Aronow–Lopatto, edaf382, Corollary 1.4 (`cor:main-winding-scaling`),
`09-proof-stiffness.tex:235–240`. First moments are mixed second moments of
the continuous map `x ↦ (x_i, 1, 0)`. The only analytical input is N12a.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Normal.DistributionMoments

/-- N12a transported from coordinate laws to arbitrary probability carriers. -/
theorem coordinate_products (h12 : NodeN12Statement)
    {Ω : Type} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ k, IsProbabilityMeasure (μ k)] (X : ℕ → Ω → CoordinateLaw.R3)
    {Ω' : Type} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (Y : Ω' → CoordinateLaw.R3) (h : TendstoInDistribution X atTop Y μ ν)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ k, ∫⁻ ω, ENNReal.ofReal (CoordinateLaw.S (X k ω) ^ 2) ∂(μ k) ≤
      ENNReal.ofReal M) (i j : Fin 3) :
    Integrable (fun ω => Y ω i * Y ω j) ν ∧
      (∀ k, Integrable (fun ω => X k ω i * X k ω j) (μ k)) ∧
      Tendsto (fun k => ∫ ω, X k ω i * X k ω j ∂(μ k)) atTop
        (𝓝 (∫ ω, Y ω i * Y ω j ∂ν)) := by
  let laws : ℕ → ProbabilityMeasure CoordinateLaw.R3 :=
    fun k => ⟨(μ k).map (X k), inferInstance⟩
  let law : ProbabilityMeasure CoordinateLaw.R3 := ⟨ν.map Y, inferInstance⟩
  have hcont : Continuous (fun x : CoordinateLaw.R3 => CoordinateLaw.S x ^ 2) := by
    unfold CoordinateLaw.S
    fun_prop
  have hbound : ∀ k, ∫⁻ x, ENNReal.ofReal (CoordinateLaw.S x ^ 2)
      ∂(laws k : Measure CoordinateLaw.R3) ≤ ENNReal.ofReal M := by
    intro k
    change ∫⁻ x, ENNReal.ofReal (CoordinateLaw.S x ^ 2) ∂(μ k).map (X k) ≤ _
    rw [lintegral_map' hcont.measurable.ennreal_ofReal.aemeasurable
      (h.forall_aemeasurable k)]
    exact hM k
  obtain ⟨hY, hX, ht⟩ := (h12 laws law h.tendsto M hM0 hbound).2 i j
  refine ⟨hY.comp_aemeasurable h.aemeasurable_limit,
    fun k => (hX k).comp_aemeasurable (h.forall_aemeasurable k), ?_⟩
  have eX (k : ℕ) :
      ∫ x, x i * x j ∂(laws k : Measure CoordinateLaw.R3) =
        ∫ ω, X k ω i * X k ω j ∂(μ k) :=
    integral_map (h.forall_aemeasurable k) (hX k).aestronglyMeasurable
  have eY : ∫ x, x i * x j ∂(law : Measure CoordinateLaw.R3) =
      ∫ ω, Y ω i * Y ω j ∂ν :=
    integral_map h.aemeasurable_limit hY.aestronglyMeasurable
  simpa only [eX, eY] using ht

/-- Coordinates of a Euclidean vector, with their product topology. -/
def coordinates (x : R3) : CoordinateLaw.R3 := fun i => x i

theorem continuous_coordinates : Continuous coordinates := by
  exact continuous_pi fun i => PiLp.continuous_apply 2 _ i

/-- The coordinate sum of squares agrees with the Euclidean squared norm. -/
theorem coordinates_fourth (x : R3) : CoordinateLaw.S (coordinates x) ^ 2 = ‖x‖ ^ 4 := by
  have hs : CoordinateLaw.S (coordinates x) = ‖x‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq x).symm
  rw [hs]
  ring

/-- Adjoin a constant coordinate to express a first moment as a mixed second moment. -/
def first_lift (i : Fin 3) (x : CoordinateLaw.R3) : CoordinateLaw.R3 := ![x i, 1, 0]

theorem continuous_first_lift (i : Fin 3) : Continuous (first_lift i) := by
  apply continuous_pi
  intro j
  fin_cases j <;> dsimp [first_lift] <;> fun_prop

/-- The lift preserves bounded fourth moments, with an explicit new bound. -/
theorem first_lift_fourth (i : Fin 3) (x : CoordinateLaw.R3) :
    CoordinateLaw.S (first_lift i x) ^ 2 ≤ 2 * (CoordinateLaw.S x ^ 2 + 1) := by
  have hi : x i ^ 2 ≤ CoordinateLaw.S x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hsq : (x i ^ 2) ^ 2 ≤ CoordinateLaw.S x ^ 2 := by
    exact pow_le_pow_left₀ (sq_nonneg _) hi 2
  have hl : CoordinateLaw.S (first_lift i x) = x i ^ 2 + 1 := by
    simp [CoordinateLaw.S, first_lift, Fin.sum_univ_succ]
  rw [hl]
  nlinarith [sq_nonneg (x i ^ 2 - 1)]

theorem first_lift_bound {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → CoordinateLaw.R3)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∫⁻ ω, ENNReal.ofReal (CoordinateLaw.S (X ω) ^ 2) ∂μ ≤ ENNReal.ofReal M)
    (i : Fin 3) :
    ∫⁻ ω, ENNReal.ofReal (CoordinateLaw.S (first_lift i (X ω)) ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * (M + 1)) := by
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * (CoordinateLaw.S (X ω) ^ 2 + 1)) ∂μ :=
      lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (first_lift_fourth i (X ω))
    _ = ENNReal.ofReal 2 *
        ((∫⁻ ω, ENNReal.ofReal (CoordinateLaw.S (X ω) ^ 2) ∂μ) + ENNReal.ofReal 1) := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_add (sq_nonneg _) zero_le_one]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right _ measurable_const]
      simp
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal M + ENNReal.ofReal 1) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_add hM0 zero_le_one]

end SFLean.Normal.DistributionMoments

namespace SFLean.Normal

/-- Corollary 1.4: N12a gives first and second moments on arbitrary carriers. -/
theorem node_n12b : NodeN12bStatement := by
  intro h12 Ω _ μ _ X Ω' _ ν _ Y h M hM0 hM
  have hc := h.continuous_comp DistributionMoments.continuous_coordinates
  have hMc : ∀ k, ∫⁻ ω,
      ENNReal.ofReal (CoordinateLaw.S (DistributionMoments.coordinates (X k ω)) ^ 2)
      ∂(μ k) ≤ ENNReal.ofReal M := by
    simpa only [DistributionMoments.coordinates_fourth] using hM
  constructor
  · intro i
    have hl := hc.continuous_comp (DistributionMoments.continuous_first_lift i)
    have hb := fun k => DistributionMoments.first_lift_bound (μ k)
      (fun ω => DistributionMoments.coordinates (X k ω)) M hM0 (hMc k) i
    have hp := DistributionMoments.coordinate_products h12 μ _ ν _ hl
      (2 * (M + 1)) (by positivity) hb 0 1
    simpa [Function.comp_def, DistributionMoments.first_lift,
      DistributionMoments.coordinates] using hp
  · intro i j
    exact DistributionMoments.coordinate_products h12 μ _ ν _ hc M hM0 hMc i j

end SFLean.Normal
