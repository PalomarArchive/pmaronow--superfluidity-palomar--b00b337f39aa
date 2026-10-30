module

public import SFLean.W.THW046.NearCount

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW046

open SFLean.Full.Thermal.Energy

def nearLaw {j : ℕ} (g : Geometry) (I : Finset (Fin j)) (s : ℝ) : Measure (Config j) :=
  (configLaw g j).withDensity (fun X => (nearCount g I s X : ℝ≥0∞))

theorem nearLaw_le {j : ℕ} (g : Geometry) (I : Finset (Fin j)) (s : ℝ) :
    nearLaw g I s ≤ (I.card : ℝ≥0∞) • configLaw g j := by
  unfold nearLaw
  rw [← withDensity_const]
  apply withDensity_mono
  exact Eventually.of_forall (fun X => by
    change (nearCount g I s X : ℝ≥0∞) ≤ (I.card : ℝ≥0∞)
    exact_mod_cast nearCount_le_card g I s X)

def nearScalar {j : ℕ} (g : Geometry) (I : Finset (Fin j)) (s : ℝ) :
    Scalar g j →L[ℝ] Lp ℂ 2 (nearLaw g I s) :=
  Lp.LpToLpOfMeasureLeSMul (by simp : (I.card : ℝ≥0∞) ≠ ⊤) (nearLaw_le g I s)

theorem nearScalar_norm_sq {g : Geometry} {j : ℕ}
    (I : Finset (Fin j)) (s : ℝ) (u : Jet g j) :
    ‖nearScalar g I s u.1‖^2 = vectorExpect u (fun X => nearCount g I s X) := by
  have hnonneg : 0 ≤ vectorExpect u (fun X => nearCount g I s X) :=
    integral_nonneg (fun X => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  suffices he : ENNReal.ofReal (‖nearScalar g I s u.1‖^2) =
      ENNReal.ofReal (vectorExpect u (fun X => nearCount g I s X)) by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hnonneg] using
      congrArg ENNReal.toReal he
  have hn := OAI.HardSphere.smooth_norm_lintegral (Lp.memLp (nearScalar g I s u.1))
  rw [Lp.toLp_coeFn] at hn
  rw [hn, vectorExpect, ofReal_integral_eq_lintegral_ofReal (nearCount_integrable I s u)
    (Eventually.of_forall (fun X => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))]
  trans ∫⁻ X, (nearCount g I s X : ℝ≥0∞) *
    ENNReal.ofReal (‖nearScalar g I s u.1 X‖^2) ∂configLaw g j
  · exact lintegral_withDensity_eq_lintegral_mul (configLaw g j)
      (show Measurable (fun X => (nearCount g I s X : ℝ≥0∞)) from
        (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
          (measurable_nearCount g I s))
      ((Lp.stronglyMeasurable (nearScalar g I s u.1)).measurable.norm.pow_const 2).ennreal_ofReal
  have he := Lp.coeFn_LpToLpOfMeasureLeSMul (by simp : (I.card : ℝ≥0∞) ≠ ⊤)
    (nearLaw_le g I s) u.1
  have hw : ∀ᵐ X ∂configLaw g j,
      nearCount g I s X ≠ 0 → nearScalar g I s u.1 X = u.1 X := by
    have hh := (ae_withDensity_iff
      ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
        (measurable_nearCount g I s))).mp he
    filter_upwards [hh] with X hX hcount
    apply hX
    change (nearCount g I s X : ℝ≥0∞) ≠ 0
    exact_mod_cast hcount
  apply lintegral_congr_ae
  filter_upwards [hw] with X hX
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  by_cases h : nearCount g I s X = 0
  · simp only [h, Nat.cast_zero, zero_mul]
  · rw [hX h]

theorem continuous_nearExpect {j : ℕ} (g : Geometry) (I : Finset (Fin j)) (s : ℝ) :
    Continuous (fun u : Jet g j => vectorExpect u (fun X => nearCount g I s X)) := by
  simp_rw [← nearScalar_norm_sq I s]
  exact ((nearScalar g I s).continuous.comp continuous_fst).norm.pow 2

theorem nearEnergy_of_smoothCore {j : ℕ} {g : Geometry} {r s : ℝ}
    (I : Finset (Fin j))
    (hcore : ∀ u ∈ smoothCore g r j univ false,
      nearConstant*r/s^3 * vectorExpect u (fun X => nearCount g I s X) ≤ selectedKinetic I u)
    (u : Jet g j) (hu : u ∈ formDomain g r j univ false) :
    Integrable (fun X => (nearCount g I s X : ℝ) * ‖u.1 X‖^2) (configLaw g j) ∧
      nearConstant*r/s^3 * vectorExpect u (fun X => nearCount g I s X) ≤ selectedKinetic I u := by
  refine ⟨nearCount_integrable I s u, ?_⟩
  have hc : IsClosed {u : Jet g j |
      nearConstant*r/s^3 * vectorExpect u (fun X => nearCount g I s X) ≤ selectedKinetic I u} := by
    apply isClosed_le
    · exact continuous_const.mul (continuous_nearExpect g I s)
    · exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _
        (fun c _ => ((continuous_apply (i,c)).comp continuous_snd).norm.pow 2))
  exact hc.closure_subset_iff.mpr hcore hu

end SFLean.Full.W.THW046
