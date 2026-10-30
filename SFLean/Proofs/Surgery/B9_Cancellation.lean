module

public import SFLean.Proofs.Surgery.B9_Positive

@[expose] public section

/-! Finite positive cancellation for the four normalizers. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery

/-- Expand the charged scalar product into ratios of three finite products. -/
theorem b9_scalar_product_identity {I : Type*} [DecidableEq I]
    (C S T : Finset I) (z z₁ z₂ z₁₂ : I → ℝ≥0∞)
    (hz : ∀ i ∈ C, z i ≠ ⊤ ∧ z₁₂ i ≠ ⊤) :
    (∏ i ∈ C, z i / z₁₂ i * (if i ∈ S then z₁ i / z i else 1) *
      (if i ∈ T then z₂ i / z i else 1)) =
    ((∏ i ∈ C, z i) / (∏ i ∈ C, z₁₂ i)) *
      ((∏ i ∈ C ∩ S, z₁ i) / (∏ i ∈ C ∩ S, z i)) *
      ((∏ i ∈ C ∩ T, z₂ i) / (∏ i ∈ C ∩ T, z i)) := by
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  rw [ENNReal.prod_div_distrib_of_ne_top (fun i hi => (hz i hi).2)]
  have hs : (∏ i ∈ C, if i ∈ S then z₁ i / z i else 1) =
      (∏ i ∈ C ∩ S, z₁ i) / (∏ i ∈ C ∩ S, z i) := by
    rw [Finset.prod_ite,Finset.filter_mem_eq_inter]
    simp only [Finset.prod_const_one,mul_one]
    exact ENNReal.prod_div_distrib_of_ne_top fun i hi => (hz i (mem_inter.mp hi).1).1
  have ht : (∏ i ∈ C, if i ∈ T then z₂ i / z i else 1) =
      (∏ i ∈ C ∩ T, z₂ i) / (∏ i ∈ C ∩ T, z i) := by
    rw [Finset.prod_ite,Finset.filter_mem_eq_inter]
    simp only [Finset.prod_const_one,mul_one]
    exact ENNReal.prod_div_distrib_of_ne_top fun i hi => (hz i (mem_inter.mp hi).1).1
  rw [hs,ht]

/-- Exact cancellation of all far and composed mass factors. -/
theorem b9_cancellation_identity
    (g A₁ A₂ B D b₁ b₂ d₁ d₂ f₁ f₂ : ℝ≥0∞) (n₁ n₂ n : ℕ)
    (hv : ∀ x ∈ ({g,A₁,A₂,B,D,b₁,b₂,d₁,d₂,f₁,f₂} : Finset ℝ≥0∞), x ≠ 0 ∧ x ≠ ⊤) :
    ((A₁*f₁)/(g^n₁*b₁*d₁) * ((A₂*f₂)/(g^n₂*b₂*d₂))) * (B*d₁*d₂) =
      (g^(n₁+n₂+n))⁻¹ * (B/D*(A₁/b₁)*(A₂/b₂)) * (g^n*D*f₁*f₂) := by
  obtain ⟨hg0,hgt⟩ := hv g (by simp)
  obtain ⟨ha10,ha1t⟩ := hv A₁ (by simp)
  obtain ⟨ha20,ha2t⟩ := hv A₂ (by simp)
  obtain ⟨hB0,hBt⟩ := hv B (by simp)
  obtain ⟨hD0,hDt⟩ := hv D (by simp)
  obtain ⟨hb10,hb1t⟩ := hv b₁ (by simp)
  obtain ⟨hb20,hb2t⟩ := hv b₂ (by simp)
  obtain ⟨hd10,hd1t⟩ := hv d₁ (by simp)
  obtain ⟨hd20,hd2t⟩ := hv d₂ (by simp)
  obtain ⟨hf10,hf1t⟩ := hv f₁ (by simp)
  obtain ⟨hf20,hf2t⟩ := hv f₂ (by simp)
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_inv]
  have hg : g.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hg0,hgt⟩
  have hD : D.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hD0,hDt⟩
  have hb1 : b₁.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hb10,hb1t⟩
  have hb2 : b₂.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hb20,hb2t⟩
  have hd1 : d₁.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hd10,hd1t⟩
  have hd2 : d₂.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hd20,hd2t⟩
  simp only [pow_add]
  field_simp [hg,hD,hb1,hb2,hd1,hd2]

/-- Combine the union bounds with the scalar product estimate after cancellation. -/
theorem b9_normalizer_combine
    (g A₁ A₂ B D b₁ b₂ d₁ d₂ f₁ f₂ I Z₀ Z₁₂ q : ℝ≥0∞) (n₁ n₂ n : ℕ)
    (hv : ∀ x ∈ ({g,A₁,A₂,B,D,b₁,b₂,d₁,d₂,f₁,f₂} : Finset ℝ≥0∞), x ≠ 0 ∧ x ≠ ⊤)
    (hI : I ≤ ((A₁*f₁)/(g^n₁*b₁*d₁) * ((A₂*f₂)/(g^n₂*b₂*d₂))) * Z₀)
    (hZ₀ : Z₀ ≤ B*d₁*d₂) (hZ₁₂ : g^n*D*f₁*f₂ ≤ Z₁₂)
    (hq : B/D*(A₁/b₁)*(A₂/b₂) ≤ q) :
    I ≤ (g^(n₁+n₂+n))⁻¹ * q * Z₁₂ := by
  calc
    _ ≤ ((A₁*f₁)/(g^n₁*b₁*d₁) * ((A₂*f₂)/(g^n₂*b₂*d₂))) * (B*d₁*d₂) :=
      hI.trans (mul_le_mul' le_rfl hZ₀)
    _ = _ := b9_cancellation_identity g A₁ A₂ B D b₁ b₂ d₁ d₂ f₁ f₂ n₁ n₂ n hv
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hq) hZ₁₂

end SFLean.Surgery
