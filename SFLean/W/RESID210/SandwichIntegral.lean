module

public import SFLean.W.RESID210.Composition
public import SFLean.Full.Contrib.ACAL39.SandwichIntegral
public import SFLean.W.ACAL39.Reduction

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.RESID210

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem halfKernel_star {g : Geometry} {j : ℕ} (ρ : State g j) (x y : Config j) :
    star (halfKernel ρ x y) = halfKernel ρ y x := by
  rw [halfKernel, tsum_star, halfKernel]
  apply tsum_congr
  intro k
  simp only [star_mul, star_star,
    show ∀ a : ℝ, star (a : ℂ) = (a : ℂ) from fun a => Complex.conj_ofReal a]
  ring

theorem expOnScalar_pair {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) (u v : Scalar g j) :
    Integrable (fun z => star (u z) * (Real.exp (2 * G z) : ℂ) * v z)
      (configLaw g j) ∧
    (∫ z, star (u z) * (Real.exp (2 * G z) : ℂ) * v z ∂configLaw g j) =
      inner ℂ (THW076.expOnScalar hG u) (THW076.expOnScalar hG v) := by
  have he : (fun z => star (u z) * (Real.exp (2 * G z) : ℂ) * v z)
      =ᵐ[configLaw g j] (fun z => inner ℂ (THW076.expOnScalar hG u z)
        (THW076.expOnScalar hG v z)) := by
    filter_upwards [THW076.expOnScalar_coe hG u, THW076.expOnScalar_coe hG v] with z hu hv
    rw [hu, hv]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_mul]
    rw [show 2 * G z = G z + G z by ring, Real.exp_add, Complex.ofReal_mul]
    rw [Complex.star_def, Complex.conj_ofReal]
    ring
  refine ⟨(L2.integrable_inner _ _).congr he.symm, ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae he

theorem SandwichIntegralStatement_holds :
    SFLean.Full.Contrib.ACAL39.SandwichIntegralStatement := by
  intro p d hρ B _hB _hBB hp G hG
  have := THX002.configLaw_sigmaFinite p.geometry p.N
  let K : Config p.N × Config p.N → ℂ :=
    fun Q => halfKernel (gibbs p d p.N (fun _ => 0)) Q.1 Q.2
  let w : Config p.N → ℂ := fun z => (Real.exp (2 * G z) : ℂ)
  have hK : Measurable K := ACAL39.halfKernel_measurable _
  have hK2 : MemLp K 2 ((configLaw p.geometry p.N).prod
      (configLaw p.geometry p.N)) := RESID02.halfKernel_memLp hρ
  obtain ⟨L, hL⟩ := hG.2.2.1
  obtain ⟨M, hM⟩ := hG.2.2.2
  have hw : Measurable w := (hL.continuous.measurable.const_mul 2).exp.complex_ofReal
  have hbound (z : Config p.N) : ‖w z‖ ≤ Real.exp (2 * M) := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [(le_abs_self (G z)).trans (hM z)])
  have hwtop : MemLp w ∞ (configLaw p.geometry p.N) :=
    memLp_top_of_bound hw.aestronglyMeasurable (Real.exp (2 * M))
      (Filter.Eventually.of_forall hbound)
  refine ⟨composition_sections_integrable hK2 hwtop, ?_⟩
  intro u v
  refine ⟨composition_pair_integrable hK hK2 hw (Real.exp (2 * M)) hbound u v, ?_⟩
  exact (RESID02.kernel_sandwich_pair hK hK2 (halfKernel_star _) B hp hw
    (Real.exp (2 * M)) hbound u v).trans (expOnScalar_pair hG (B u) (B v)).2

theorem CompanionPairingStatement_holds :
    SFLean.Full.Contrib.ACAL39.CompanionPairingStatement :=
  ACAL39.CompanionPairingStatement_of_sandwichIntegral SandwichIntegralStatement_holds

theorem SquareRootSpectrumStatement_holds :
    SFLean.Full.Contrib.ACAL.SquareRootSpectrumStatement :=
  ACAL39.SquareRootSpectrumStatement_of_sandwichIntegral SandwichIntegralStatement_holds

end SFLean.Full.W.RESID210
