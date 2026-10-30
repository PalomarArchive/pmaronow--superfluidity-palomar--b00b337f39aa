module

public import SFLean.Full.Contrib.FRONT07S.Representatives
public import SFLean.W.FRONT07S.Approximation

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace SFLean.Full.W.FRONT07S

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.FRONT07S

theorem telescopingKernel_measurable
    {g : Geometry} {j : ℕ} (u : ℕ → Config j → Scalar g j)
    (hu : ∀ n, StronglyMeasurable (u n) ∧ (Set.range (u n)).Countable) :
    Measurable (telescopingKernel u) := by
  let : MeasurableSpace (Scalar g j) := borel _
  let : BorelSpace (Scalar g j) := ⟨rfl⟩
  have hm (n : ℕ) : Measurable (fun p : Config j × Config j => u n p.1 p.2) :=
    SFLean.Full.W.RESID408.selectedEvaluation_measurable_of_countable_range
      (u n) (hu n).1.measurable (hu n).2
  exact (hm 0).add (Measurable.tsum fun n => (hm (n + 1)).sub (hm n))

theorem fast_increments_bound
    {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) (v : E)
    (hu : ∀ n, dist (u n) v < (1 / 2 : ℝ) ^ n) (n : ℕ) :
    ‖u (n + 1) - u n‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
  calc
    ‖u (n + 1) - u n‖ ≤ dist (u (n + 1)) v + dist (u n) v := by
      simpa only [dist_eq_norm] using dist_triangle_right (u (n + 1)) (u n) v
    _ ≤ (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ n := add_le_add (hu _).le (hu _).le
    _ ≤ 2 * (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

theorem telescopingKernel_fibre_ae
    {g : Geometry} {j : ℕ} (u : ℕ → Config j → Scalar g j)
    (f : Config j → Scalar g j)
    (hu : ∀ n Z, dist (u n Z) (f Z) < (1 / 2 : ℝ) ^ n) (Z : Config j) :
    f Z =ᵐ[configLaw g j] fun X => telescopingKernel u (Z, X) := by
  have hs := summable_norm_increments (fun n => u n Z) (f Z) (fun n => hu n Z)
  have hfin : (∑' n, ‖u (n + 1) Z - u n Z‖ₑ) ≠ ⊤ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr hs
  have heq := tsum_increments (fun n => u n Z) (f Z) (fun n => hu n Z)
  filter_upwards [Lp.coeFn_tsum hfin,
    ae_all_iff.2 (fun n => Lp.coeFn_sub (u (n + 1) Z) (u n Z)),
    Lp.coeFn_sub (f Z) (u 0 Z)] with X hX hterms hsub
  rw [heq, hsub] at hX
  have h := hX.trans (tsum_congr hterms)
  dsimp [telescopingKernel]
  exact (sub_eq_iff_eq_add.1 h).trans (add_comm _ _)

/-- Each strongly measurable L2 family has a jointly measurable representative. -/
theorem stronglyMeasurable_joint_representative
    {g : Geometry} {j : ℕ} (f : Config j → Scalar g j) (hf : StronglyMeasurable f) :
    ∃ K : Config j × Config j → ℂ, Measurable K ∧
      ∀ Z, f Z =ᵐ[configLaw g j] fun X => K (Z, X) := by
  obtain ⟨u, hum, hu⟩ := exists_fast_countable_approx hf
  exact ⟨telescopingKernel u, telescopingKernel_measurable u hum,
    telescopingKernel_fibre_ae u f hu⟩

theorem SelectedEvaluationStatementV3_holds : SelectedEvaluationStatementV3 := by
  intro g j f hf
  obtain ⟨K, hK, he⟩ :=
    stronglyMeasurable_joint_representative (hf.mk f) hf.stronglyMeasurable_mk
  refine ⟨K, hK, ?_⟩
  filter_upwards [hf.ae_eq_mk] with Z hZ
  rw [hZ]
  exact he Z

end SFLean.Full.W.FRONT07S
