module

public import SFLean.Full.Winding.ScalingEasy

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.PATH037

open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem ScaledLaplaceLawStatement_holds :
    SFLean.Full.Winding.ScaledLaplaceLawStatement := by
  intro hmain N L a β lam hstd _hlam hbound k
  have hmaink := hmain (N k) (L k) a (β k) (hstd k)
  have hreg := hmaink.1
  let := hreg.2.2.1
  refine ⟨?_, ?_⟩
  · change IsProbabilityMeasure
      ((bose (N k) (L k) a (β k)).map
        (scaledWinding (N k) (L k) (Real.sqrt (L k).val)⁻¹))
    infer_instance
  · intro t
    rw [laplace_scaledLaw _ _ _ _ _ hreg.2.2.2.1]
    change laplace (bose (N k) (L k) a (β k))
      (fun s => (Real.sqrt (L k).val)⁻¹ • winding (N k) (L k) s) t ≤ _
    rw [laplace_smul]
    apply ((hmaink.2.2.1 ((Real.sqrt (L k).val)⁻¹ • t)).2.2.1).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have he : (β k).val * N k * ‖(Real.sqrt (L k).val)⁻¹ • t‖ ^ 2 /
        (L k).val ^ 2 = ((β k).val * N k / (L k).val ^ 3) * ‖t‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        Real.sq_sqrt (L k).property.le]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (hbound k) (sq_nonneg ‖t‖)

theorem CompactScalingStatement_holds :
    SFLean.Full.Winding.CompactScalingStatement := by
  intro hmain htransport hlaplace hmoment htight hweak hsymm N L a β lam hstd hlam hbound
  have hsg := hlaplace hmain N L a β lam hstd hlam hbound
  let C : ℝ := (3 : ℝ) ^ (2 : ℝ) * 2 * (4 * lam) ^ ((2 : ℝ) / 2) *
    Real.Gamma ((2 : ℝ) / 2)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity)
      (Real.Gamma_pos_of_pos (by norm_num : 0 < (2 : ℝ) / 2)).le
  have hm (k : ℕ) : radialMoment
      (scaledLaw (N k) (L k) a (β k) (Real.sqrt (L k).val)⁻¹) id 2 ≤
        ENNReal.ofReal C :=
    hmoment _ lam hlam (hsg k) 2 (by norm_num)
  refine ⟨htight _ (fun k => (hsg k).1) C hC hm, ?_⟩
  intro φ _hφ νInf hprob hconv
  refine ⟨?_, hweak _ νInf lam hlam (fun k => hsg (φ k)) hprob hconv⟩
  apply hsymm _ νInf (fun k => (hsg (φ k)).1) hprob _ hconv
  intro k
  exact (htransport hmain (N (φ k)) (L (φ k)) a (β (φ k))
    (Real.sqrt (L (φ k)).val)⁻¹ (hstd (φ k))).2.1

theorem sigmaSq_le_scaled (N : ℕ) (L : Length) (β : Duration) (lam : ℝ)
    (hbound : β.val * N / L.val ^ 3 ≤ lam) :
    sigmaSq N L β ≤ 2 * lam * L.val := by
  have hb := (div_le_iff₀ (pow_pos L.property 3)).mp hbound
  rw [sigmaSq, div_le_iff₀ (pow_pos L.property 2)]
  nlinarith

theorem ScaledLowerTailStatement_holds :
    SFLean.Full.Winding.ScaledLowerTailStatement := by
  intro htails N L a β lam c hstd hlam hc hbound hvar k u hu
  have hN : (0 : ℝ) < N k := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hstd k).1)
  have hs : 0 < sigmaSq (N k) (L k) (β k) := by
    unfold sigmaSq
    exact div_pos (mul_pos (mul_pos (by norm_num) (β k).property) hN)
      (pow_pos (L k).property 2)
  have hsb := sigmaSq_le_scaled (N k) (L k) (β k) lam (hbound k)
  have hsq : sigmaSq (N k) (L k) (β k) ^ 2 ≤ (2 * lam * (L k).val) ^ 2 := by
    gcongr
  have hden : 64 * sigmaSq (N k) (L k) (β k) ^ 2 ≤
      256 * lam ^ 2 * (L k).val ^ 2 := by
    nlinarith [hsq]
  have hratio : c ^ 2 / (256 * lam ^ 2) ≤
      (c * (L k).val) ^ 2 / (64 * sigmaSq (N k) (L k) (β k) ^ 2) := by
    calc
      c ^ 2 / (256 * lam ^ 2) =
          (c * (L k).val) ^ 2 / (256 * lam ^ 2 * (L k).val ^ 2) := by
        field_simp [(L k).property.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
  exact (ENNReal.ofReal_le_ofReal hratio).trans
    ((htails (N k) (L k) a (β k) (hstd k) u hu).2.2.2
      (c * (L k).val) (mul_pos hc (L k).property) (hvar k))

end SFLean.Full.W.PATH037
