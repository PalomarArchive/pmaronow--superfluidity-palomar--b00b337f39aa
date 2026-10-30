module

public import SFLean.W.PATH002.Energy

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH002
open SFLean.Full.Defs.Paths

def vertexEdge (m : ℕ) (q : Fin (2^m+1) → R3) (k : Fin (2^m)) : R3 :=
  q ⟨k.val+1, Nat.succ_lt_succ k.isLt⟩ - q ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩

def vertexEnergy (m : ℕ) (q : Fin (2^m+1) → R3) : ℝ :=
  ∑ k, ‖vertexEdge m q k‖ ^ 2

def incrementFromData (m : ℕ)
    (p : (Fin (2^m+1) → R3) × (Fin (2^m) → R3)) : R3 :=
  (1/2 : ℝ) • ∑ k, cross3 (p.2 k) (vertexEdge m p.1 k)

lemma continuous_vertexEnergy (m : ℕ) : Continuous (vertexEnergy m) := by
  unfold vertexEnergy vertexEdge
  fun_prop

lemma continuous_incrementFromData (m : ℕ) : Continuous (incrementFromData m) := by
  unfold incrementFromData vertexEdge cross3
  simp only [cross_apply]
  fun_prop

lemma incrementFromData_bound (β : Duration) (m : ℕ) (q : Fin (2^m+1) → R3) :
    (∫⁻ η, ENNReal.ofReal (‖incrementFromData m (q, η)‖ ^ 2) ∂midpointNoiseLaw β m) ≤
      ENNReal.ofReal ((3/4 : ℝ) * (β.val / (2 * (2 : ℝ)^m)) * vertexEnergy m q) := by
  have hσ : 0 ≤ β.val / (2 * (2 : ℝ)^m) := div_nonneg β.property.le (by positivity)
  simpa only [vectorGaussian, midpointNoiseLaw, incrementFromData, vertexEnergy,
    Real.coe_toNNReal _ hσ] using
    gaussian_cross_sum_bound (Real.toNNReal (β.val / (2 * (2 : ℝ)^m))) (vertexEdge m q)

lemma areaIncrement_energy_bound (hmid : AreaMidpointStatement)
    (hinc : AreaIncrementIdentityStatement) (β : Duration) (x y x₀ : R3) (m : ℕ) :
    (∫⁻ z, ENNReal.ofReal (‖singleLeftSum (m+1) x₀ z - singleLeftSum m x₀ z‖ ^ 2)
      ∂singleBridge β x y) ≤
      ENNReal.ofReal ((3/4 : ℝ) * (β.val / (2 * (2 : ℝ)^m)) * (‖y-x‖ ^ 2 + 6 * β.val)) := by
  let := singleBridge_probability β x y
  let := midpointNoise_probability β m
  let a : ℝ := (3/4 : ℝ) * (β.val / (2 * (2 : ℝ)^m))
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (div_nonneg β.property.le (by positivity))
  have hF : Measurable (fun p => ENNReal.ofReal (‖incrementFromData m p‖ ^ 2)) :=
    (continuous_incrementFromData m).norm.pow 2 |>.measurable.ennreal_ofReal
  calc
    _ = ∫⁻ p, ENNReal.ofReal (‖incrementFromData m p‖ ^ 2)
        ∂(singleBridge β x y).map (fun z => (dyadicVertices m z, midpointResidual m z)) := by
      rw [lintegral_map hF
        ((continuous_dyadicVertices m).prodMk (continuous_midpointResidual m)).measurable]
      apply lintegral_congr
      intro z
      rw [hinc m x₀ z]
      rfl
    _ = ∫⁻ q, ∫⁻ η, ENNReal.ofReal (‖incrementFromData m (q, η)‖ ^ 2)
        ∂midpointNoiseLaw β m ∂(singleBridge β x y).map (dyadicVertices m) := by
      rw [hmid β x y m, lintegral_prod _ hF.aemeasurable]
    _ ≤ ∫⁻ q, ENNReal.ofReal (a * vertexEnergy m q)
        ∂(singleBridge β x y).map (dyadicVertices m) :=
      lintegral_mono (fun q => incrementFromData_bound β m q)
    _ = ENNReal.ofReal a * (∫⁻ z, ENNReal.ofReal (dyadicEnergy m z) ∂singleBridge β x y) := by
      simp_rw [ENNReal.ofReal_mul ha]
      rw [lintegral_const_mul _ (continuous_vertexEnergy m).measurable.ennreal_ofReal,
        lintegral_map (continuous_vertexEnergy m).measurable.ennreal_ofReal
          (continuous_dyadicVertices m).measurable]
      rfl
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal (‖y-x‖ ^ 2 + 6 * β.val) :=
      mul_le_mul' le_rfl (dyadicEnergy_bound hmid β x y m)
    _ = _ := (ENNReal.ofReal_mul ha).symm

theorem AreaIncrementBoundStatement_holds : SFLean.Full.Defs.Paths.AreaIncrementBoundStatement := by
  intro hmid hinc β R hR
  have hβ := β.property
  refine ⟨(3/8 : ℝ) * β.val * (4 * R ^ 2 + 6 * β.val), by positivity, ?_⟩
  intro x y x₀ hx hy _hx₀ m
  apply (areaIncrement_energy_bound hmid hinc β x y x₀ m).trans
  apply ENNReal.ofReal_le_ofReal
  have hd : ‖y-x‖ ≤ 2 * R := (norm_sub_le y x).trans (by linarith)
  have hd2 : ‖y-x‖ ^ 2 ≤ 4 * R ^ 2 := by
    calc
      _ ≤ (2 * R) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hd
      _ = _ := by ring
  calc
    _ ≤ (3/4 : ℝ) * (β.val / (2 * (2 : ℝ)^m)) * (4 * R ^ 2 + 6 * β.val) :=
      mul_le_mul_of_nonneg_left (add_le_add hd2 le_rfl)
        (mul_nonneg (by norm_num) (div_nonneg hβ.le (by positivity)))
    _ = _ := by
      rw [div_pow, one_pow]
      field_simp
      ring

end SFLean.Full.W.PATH002
