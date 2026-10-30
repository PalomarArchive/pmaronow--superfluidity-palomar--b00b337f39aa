module

public import SFLean.W.AMM49.Normalization

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.AMM49
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem eta_nonneg (k : KernelConstants) (q : Parameters) (E : Event) (lam : ℝ)
    (hk : kernelConstantsValid k) (ht : 0 < q.t) (hlam : 0 ≤ lam) (n : ℕ) :
    0 ≤ eta k q E lam n := by
  have hC := hk.1
  have he : 0 ≤ epsilon k q E := by
    cases E with
    | all => exact zero_le_one
    | diameter => exact mul_nonneg hC.le (Real.exp_pos _).le
    | irregular =>
      exact mul_nonneg (hk.2.2.2 q.t ht).le
        (Real.rpow_nonneg (SFLean.Full.Fix2.THM2.density_nonneg q) _)
  unfold eta ell markFactor rareFactor
  positivity

theorem normalization_period (k : KernelConstants) (q : Parameters) (E : Event)
    (lam : ℝ) (A : Finset Site) (nstar : ℕ) (L : Length) (hg : q.geometry = .torus L)
    (x : R3) (v : Site) :
    colorNormalization k q E lam A nstar (x+L.val • integerVector v) =
      colorNormalization k q E lam A nstar x := by
  simp only [colorNormalization, hg, cutoff_period]

theorem field_period (k : KernelConstants) (q : Parameters) (E : Event)
    (lam : ℝ) (A : Finset Site) (nstar : ℕ) (L : Length) (hg : q.geometry = .torus L)
    (x : R3) (v : Site) :
    colorField k q E lam A nstar (x+L.val • integerVector v) =
      colorField k q E lam A nstar x := by
  have hp := normalization_period k q E lam A nstar L hg
  have he : (fun y => colorNormalization k q E lam A nstar (y+L.val • integerVector v)) =
      colorNormalization k q E lam A nstar := funext (fun y => hp y v)
  have hd := fderiv_comp_add_right (𝕜 := ℝ)
    (f := colorNormalization k q E lam A nstar) (x := x) (L.val • integerVector v)
  rw [he] at hd
  simp only [colorField, hp x v, ← hd]

theorem colorField_bounded (k : KernelConstants) (hk : kernelConstantsValid k)
    (C0 : ℝ) (hC0 : 8 ≤ C0) (q : Parameters) (E : Event) (lam : ℝ)
    (A : Finset Site) (nstar : ℕ) (hq : basicRanges q) (hA : A.Nonempty)
    (hlam : 0 < lam) (hs : smallness k q E lam C0) :
    boundedField q.geometry (colorField k q E lam A nstar) := by
  have ht : 0 < q.t := hq.2.2.2.2.2.2.1
  have ht1 : q.t ≤ 1 := hq.2.2.2.2.2.2.2.1
  have hd : 0 < delta q := by unfold delta; linarith
  have hd2 : delta q ≤ 2 := by unfold delta; linarith
  have hw := eta_nonneg k q E lam hk ht hlam.le
  let e : ℝ := ∑ n ∈ Finset.range (nstar+1), eta k q E lam n
  have he0 : 0 ≤ e := Finset.sum_nonneg (fun n _ => hw n)
  have he_le : e ≤ ∑' n, eta k q E lam n := hs.1.sum_le_tsum _ (fun n _ => hw n)
  have hs' : C0*(∑' n, eta k q E lam n) ≤ delta q := by
    have hh : (C0*(∑' n, eta k q E lam n))/delta q ≤ 1 := by
      simpa only [div_mul_eq_mul_div] using hs.2.2
    simpa only [one_mul] using (div_le_iff₀ hd).mp hh
  have he8 : 8*e ≤ delta q := by
    calc
      8*e ≤ C0*e := mul_le_mul_of_nonneg_right hC0 he0
      _ ≤ C0*(∑' n, eta k q E lam n) :=
        mul_le_mul_of_nonneg_left he_le (by linarith)
      _ ≤ _ := hs'
  have he4 : e ≤ 1/4 := by linarith
  have hed : e/delta q ≤ 1/8 := (div_le_iff₀ hd).mpr (by linarith)
  have ha := normalization_estimates q.geometry A hA (eta k q E lam) hw (Finset.range (nstar+1))
  change (∀ x, 0 ≤ colorNormalization k q E lam A nstar x ∧
      2*colorNormalization k q E lam A nstar x ≤ e) ∧
    LipschitzWith ⟨e, he0⟩ (colorNormalization k q E lam A nstar) at ha
  refine ⟨?_, ?_, ?_⟩
  · unfold colorField
    exact ((measurable_const.mul ha.2.continuous.measurable).div_const _).add
      (measurable_const.mul ((measurable_fderiv ℝ _).norm.pow_const 2))
  · intro x
    have han := ha.1 x
    have hgrad : ‖fderiv ℝ (colorNormalization k q E lam A nstar) x‖ ≤ e :=
      norm_fderiv_le_of_lipschitz ℝ ha.2
    have hgrad2 : ‖fderiv ℝ (colorNormalization k q E lam A nstar) x‖^2 ≤ e^2 :=
      (sq_le_sq₀ (norm_nonneg _) he0).mpr hgrad
    have he_sq : e^2 ≤ (1/4:ℝ)^2 := (sq_le_sq₀ he0 (by norm_num)).mpr he4
    have ha_div : 2*colorNormalization k q E lam A nstar x/delta q ≤ e/delta q :=
      div_le_div_of_nonneg_right han.2 hd.le
    constructor
    · exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) han.1) hd.le)
        (mul_nonneg (by norm_num) (sq_nonneg _))
    · change 2*colorNormalization k q E lam A nstar x/delta q +
        3*‖fderiv ℝ (colorNormalization k q E lam A nstar) x‖^2 ≤ 1
      nlinarith
  · cases hg : q.geometry with
    | container U => trivial
    | torus L => exact field_period k q E lam A nstar L hg

theorem ColorFieldBoundStatementV2_holds :
    SFLean.Full.Fix2.THM2.ColorFieldBoundStatementV2 := by
  refine ⟨8, by norm_num, ?_⟩
  intro s k hk C0 hC0 q E lam A nstar hq hA hlam hs
  exact colorField_bounded k hk C0 hC0 q E lam A nstar hq hA hlam hs

end SFLean.Full.W.AMM49
