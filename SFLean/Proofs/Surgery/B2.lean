module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

/-!
# Definition 7.1: the conditional matching law

Source: `06-surgery.tex`, Definition 7.1 and equations (7.1)–(7.3).
All results concern one fixed exposed datum and the explicitly named law.
-/

noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical

namespace SFLean.Surgery

variable {I J P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [MeasurableSpace P]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Inserting a fixed matching into the state space is measurable. -/
theorem measurable_state_mk (τ : I ≃ J) :
    Measurable (fun ω : I → P => State.mk τ ω) := by
  let : MeasurableSpace (I ≃ J) := ⊤
  exact measurable_comap_iff.mpr (measurable_const.prodMk measurable_id)

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Measurability on each matching slice gives measurability on states. -/
theorem measurable_state_test {A : Type*} [MeasurableSpace A]
    (f : (I ≃ J) → (I → P) → A) (hf : ∀ τ, Measurable (f τ)) :
    Measurable (fun x : State I J P => f x.matching x.paths) := by
  let : MeasurableSpace (I ≃ J) := ⊤
  have h : Measurable (fun y : (I ≃ J) × (I → P) => f y.1 y.2) :=
    measurable_from_prod_countable_right hf
  exact h.comp (comap_measurable (fun x : State I J P => (x.matching, x.paths)))

namespace Fiber

variable (F : Fiber I J P)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Every check indicator is bounded by one. -/
theorem check_le_one (S : Finset I) (ω : I → P) : F.Φ S ω ≤ 1 := by
  exact Set.indicator_le_self' (fun _ _ => zero_le_one) ω

omit [Fintype I] [Fintype J] [DecidableEq J] in
/-- Finite row measures give finite conditional normalizers for all outside paths. -/
theorem ZS_ne_top_of_laws (hF : FiberLaws F) (τ : I ≃ J)
    (S : Finset I) (ω : I → P) : F.ZS τ S ω ≠ ⊤ := by
  let (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  apply ne_top_of_le_ne_top (measure_ne_top
    (Measure.pi fun i : S => F.K i (τ i)) Set.univ)
  change (∫⁻ y : S → P, F.Φ S (updateFinset ω S y)
    ∂Measure.pi fun i : S => F.K i (τ i)) ≤ _
  simpa using lintegral_mono (fun y : S → P => F.check_le_one S (updateFinset ω S y))

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Each matching partition function is finite. -/
theorem Z_ne_top_of_laws (hF : FiberLaws F) (τ : I ≃ J) : F.Z τ ≠ ⊤ := by
  let (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  apply ne_top_of_le_ne_top
    (measure_ne_top (Measure.pi fun i => F.K i (τ i)) Set.univ)
  simpa [Z, pathMeasure] using lintegral_mono (F.check_le_one univ)

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The interacting measure has total mass equal to its partition function. -/
theorem M_univ_eq_Z (τ : I ≃ J) : F.M τ Set.univ = F.Z τ := by
  simp [M, Z, withDensity_apply]

/-- Total mass of the explicitly constructed matching law. -/
theorem μE_univ_eq_one (hF : FiberBase F) : F.μE Set.univ = 1 := by
  have hmass : F.μE Set.univ = F.Ξ⁻¹ * F.Ξ := by
    simp only [μE, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    congr 1
    apply sum_congr rfl
    intro τ _
    rw [Measure.map_apply (measurable_state_mk τ) MeasurableSet.univ,
      Set.preimage_univ, F.M_univ_eq_Z]
  rw [hmass, ENNReal.inv_mul_cancel hF.2.1.ne' hF.2.2]

/-- Nonnegative expectations are the normalized finite sum of path integrals. -/
theorem mean_eq_sum (hΦ : Measurable (F.Φ univ))
    (f : (I ≃ J) → (I → P) → ℝ≥0∞) (hf : ∀ τ, Measurable (f τ)) :
    F.mean f = F.Ξ⁻¹ * ∑ τ : I ≃ J,
      ∫⁻ ω, F.Φ univ ω * f τ ω ∂F.pathMeasure τ := by
  rw [mean, μE, lintegral_smul_measure, lintegral_finsetSum_measure]
  change F.Ξ⁻¹ * _ = F.Ξ⁻¹ * _
  congr 1
  apply sum_congr rfl
  intro τ _
  rw [lintegral_map (measurable_state_test f hf) (measurable_state_mk τ)]
  exact lintegral_withDensity_eq_lintegral_mul (F.pathMeasure τ) hΦ (hf τ)

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Permitted paths form a measurable event in the state space. -/
theorem measurableSet_state_permitted (hF : FiberLaws F) :
    MeasurableSet {x : State I J P | F.PermittedOn x.matching univ x.paths} := by
  let : MeasurableSpace (I ≃ J) := ⊤
  have hτ (τ : I ≃ J) : MeasurableSet {ω : I → P | F.PermittedOn τ univ ω} := by
    simp only [PermittedOn, mem_univ, true_implies, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (hF.2.1 i (τ i))
  have h := MeasurableSet.iUnion fun τ : I ≃ J =>
    (measurableSet_singleton τ).prod (hτ τ)
  convert h.preimage (comap_measurable
    (fun x : State I J P => (x.matching, x.paths))) using 1
  ext x
  simp

/-- The conditional matching law is supported on individually permitted paths. -/
theorem ae_permitted_μE (hF : FiberLaws F) :
    ∀ᵐ x ∂F.μE, F.PermittedOn x.matching univ x.paths := by
  rw [μE]
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro τ _
  rw [ae_map_iff (measurable_state_mk τ).aemeasurable (F.measurableSet_state_permitted hF)]
  apply (withDensity_absolutelyContinuous (F.pathMeasure τ) (F.Φ univ)).ae_le
  let (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  change ∀ᵐ ω ∂Measure.pi (fun i => F.K i (τ i)), F.PermittedOn τ univ ω
  simp only [PermittedOn, mem_univ, true_implies, ae_all_iff]
  intro i
  have hmem : ∀ᵐ p ∂F.K i (τ i), p ∈ F.permitted i (τ i) :=
    mem_ae_iff.mpr (hF.2.2.1 i (τ i))
  exact (Measure.tendsto_eval_ae_ae (μ := fun k => F.K k (τ k)) (i := i)).eventually
    hmem

/-- All real functions of the finite matching index are integrable. -/
theorem integrable_matching (hF : FiberBase F) (f : (I ≃ J) → ℝ) :
    Integrable (fun x : State I J P => f x.matching) F.μE := by
  have hm : Measurable (fun x : State I J P => f x.matching) :=
    measurable_state_test (fun τ _ => f τ) (fun _ => measurable_const)
  rw [μE]
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr hF.2.1.ne')
  apply integrable_finsetSum_measure.mpr
  intro τ _
  rw [integrable_map_measure hm.aestronglyMeasurable (measurable_state_mk τ).aemeasurable]
  let : IsFiniteMeasure (F.M τ) :=
    isFiniteMeasure_withDensity (F.Z_ne_top_of_laws hF.1 τ)
  exact integrable_const (f τ)

/-- The real matching expectation uses the weights `Z / Ξ`. -/
theorem integral_matching_eq (hF : FiberBase F) (f : (I ≃ J) → ℝ) :
    (∫ x, f x.matching ∂F.μE) = F.matchingMean f := by
  have hm : Measurable (fun x : State I J P => f x.matching) :=
    measurable_state_test (fun τ _ => f τ) (fun _ => measurable_const)
  have hi (τ : I ≃ J) :
      Integrable (fun x : State I J P => f x.matching)
        ((F.M τ).map (fun ω => State.mk τ ω)) := by
    rw [integrable_map_measure hm.aestronglyMeasurable (measurable_state_mk τ).aemeasurable]
    let : IsFiniteMeasure (F.M τ) :=
      isFiniteMeasure_withDensity (F.Z_ne_top_of_laws hF.1 τ)
    exact integrable_const (f τ)
  rw [μE, integral_smul_measure, integral_finsetSum_measure (fun τ _ => hi τ)]
  simp only [smul_eq_mul, matchingMean, mul_sum]
  apply sum_congr rfl
  intro τ _
  rw [integral_map (measurable_state_mk τ).aemeasurable hm.aestronglyMeasurable]
  change F.Ξ⁻¹.toReal * (∫ _ : I → P, f τ ∂F.M τ) = _
  rw [integral_const, smul_eq_mul, Measure.real, F.M_univ_eq_Z,
    ENNReal.toReal_div, ENNReal.toReal_inv]
  ring

end Fiber

/-- The complete frozen node, with exactly its three node dependencies. -/
theorem node_b2 (F : Fiber I J P) : NodeB2Statement F := by
  intro _ _ hSplit hF
  exact ⟨⟨F.μE_univ_eq_one hF⟩, F.ZS_ne_top_of_laws hF.1,
    F.mean_eq_sum ((hSplit hF.1).1 univ), F.ae_permitted_μE hF.1,
    fun f => ⟨F.integrable_matching hF f, F.integral_matching_eq hF f⟩⟩

end SFLean.Surgery
