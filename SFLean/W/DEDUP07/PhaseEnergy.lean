module

public import SFLean.W.DEDUP07.PhaseDomain
public import SFLean.W.DEDUP07.Measures
public import SFLean.Full.Contrib.DEDUP07.Current

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP07
open SFLean.Full.Thermal.Energy

theorem norm_add_imaginary_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (a b : E) (t : ℝ) (h : (inner ℂ a b).im = 0) :
    ‖a+(Complex.I*(t : ℂ)) • b‖^2 = ‖a‖^2+t^2*‖b‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, mul_pow]
  simp [h, sq_abs]

theorem kinetic_phaseJet {g : Geometry} {n : ℕ} (k : Point) (v : Jet g (n+1))
    (h : ∀ c : Fin 3, (inner ℂ (v.2 (0,c)) v.1).im = 0) :
    kinetic (phaseJet g k v) = kinetic v + (∑ c, (k c)^2)*‖v.1‖^2 := by
  classical
  unfold kinetic
  simp_rw [phaseJet_gradient, phaseMap_norm]
  simp only [Fintype.sum_prod_type]
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => lhs; rw [Fin.sum_univ_succ]
  simp only [phaseSlope, ite_true, Fin.succ_ne_zero, ite_false, zero_smul, add_zero]
  simp_rw [norm_add_imaginary_smul _ _ _ (h _)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

theorem fieldEnergy_phaseJet_le {g : Geometry} {n : ℕ} (k : Point)
    {u : Jet g n} {v : Jet g (n+1)} {W : Point → ℝ} (hW : boundedField W)
    (hcurrent : ∀ c : Fin 3, (inner ℂ (v.2 (0,c)) v.1).im = 0)
    (hmarg : ∀ᵐ X ∂configLaw g n,
      Integrable (fun y => ‖v.1 (Fin.cons y X)‖^2) (pointLaw g) ∧
      (∫ y, ‖v.1 (Fin.cons y X)‖^2 ∂pointLaw g) = ‖u.1 X‖^2) :
    fieldEnergy W (phaseJet g k v) ≤
      kinetic v - potential W u + (∑ c, (k c)^2)*‖v.1‖^2 := by
  have hpot := potential_mono_of_marginal hW hmarg
  have hphase := potential_congr (phaseJet_norm_ae g k v) W
  rw [fieldEnergy, kinetic_phaseJet k v hcurrent, hphase]
  linarith

end SFLean.Full.W.DEDUP07
