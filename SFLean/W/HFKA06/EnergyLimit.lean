module

public import SFLean.W.HFKA06.EnergyOperator

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter ContinuousLinearMap
open scoped Topology BigOperators

namespace SFLean.Full.W.HFKA06

open OAI.HardSphere

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem denseRange_adjoint_of_injective (A : E →L[ℂ] F) (hi : Function.Injective A) :
    DenseRange A.adjoint := by
  change Dense (A.adjoint.range : Set E)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ContinuousLinearMap.orthogonal_range,
    ContinuousLinearMap.adjoint_adjoint]
  have hk : A.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  rw [hk, Submodule.bot_orthogonal_eq_top]

variable [Nontrivial F]

theorem heat_deficit_bound (A : E →L[ℂ] F) (hA : ‖A‖ ≤ 1) (u : E)
    {t : ℝ} (ht : 0 < t) :
    ‖A u‖^2 - (inner ℂ (A u) (regularHeat (A.comp A.adjoint) t (A u))).re ≤ ‖u‖^2*t := by
  have hb : (inner ℂ u (energyOperator A t u)).re ≤ ‖u‖^2 := by
    calc
      _ ≤ ‖u‖ * ‖energyOperator A t u‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_left
        ((le_opNorm _ _).trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (energyOperator_norm_le A hA ht) (norm_nonneg u))) (norm_nonneg u)
      _ = _ := (sq _).symm
  rw [energyOperator_pair] at hb
  calc
    _ = t * (t⁻¹ * (‖A u‖^2 -
        (inner ℂ (A u) (regularHeat (A.comp A.adjoint) t (A u))).re)) := by field_simp
    _ ≤ t * ‖u‖^2 := mul_le_mul_of_nonneg_left hb ht.le
    _ = _ := mul_comm _ _

theorem regularHeat_energy_criterion (A : E →L[ℂ] F) (hA : ‖A‖ ≤ 1)
    (hd : DenseRange A) (g : F) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖g‖^2 - (inner ℂ g (regularHeat (A.comp A.adjoint) t g)).re ≤ C*t) ↔
      ∃ u : E, A u = g := by
  constructor
  · rintro ⟨C, _, hb⟩
    obtain ⟨u, hu, _⟩ := range_of_regularHeat_bound A hA hd g C hb
    exact ⟨u, hu⟩
  · rintro ⟨u, rfl⟩
    exact ⟨‖u‖^2, sq_nonneg _, fun t ht _ => heat_deficit_bound A hA u ht⟩

omit [Nontrivial F] in
theorem energyOperator_adjoint (A : E →L[ℂ] F) {t : ℝ} (ht : 0 < t) (f : F) :
    energyOperator A t (A.adjoint f) = A.adjoint (generatorOperator (A.comp A.adjoint) t f) := by
  have hp : (A.comp A.adjoint).IsPositive := isPositive_self_comp_adjoint A
  rw [energyOperator_apply, generatorOperator_eq hp, smul_apply, map_smul_of_tower,
    mul_apply_eq_comp, sub_apply, one_apply_eq_self, ← regularHeat_pos _ ht]
  rfl

theorem regularHeat_energy_limit (A : E →L[ℂ] F) (hA : ‖A‖ ≤ 1)
    (hd : DenseRange A) (hi : Function.Injective A) (u : E) :
    Tendsto (fun t : ℝ => t⁻¹ * (‖A u‖^2 -
      (inner ℂ (A u) (regularHeat (A.comp A.adjoint) t (A u))).re))
      (𝓝[>] 0) (𝓝 (‖u‖^2 - ‖A u‖^2)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hu : u = 0 := Subsingleton.elim _ _
    simp only [hu, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), inner_zero_left,
      Complex.zero_re, sub_self, mul_zero]
    exact tendsto_const_nhds
  let R := A.comp A.adjoint
  let S := A.adjoint.comp A
  have hpR : R.IsPositive := isPositive_self_comp_adjoint A
  have hnR : ‖R‖ ≤ 1 := self_comp_adjoint_norm_le A hA
  have hdR : DenseRange R := denseRange_self_comp_adjoint A hd
  have hpS : S.IsPositive := isPositive_adjoint_comp_self A
  have hnS : ‖S‖ ≤ 1 := by
    rw [norm_adjoint_comp_self]
    nlinarith [norm_nonneg A]
  let d : ℝ → ℝ := fun t => if 0 < t then t else 1
  have hdpos (t : ℝ) : 0 < d t := by
    dsimp only [d]
    split <;> positivity
  have hdeq : d =ᶠ[𝓝[>] 0] (fun t : ℝ => t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ite_eq_left ht
  have hdlim : Tendsto d (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' hdeq.symm
  have hr (f : F) : Tendsto (fun t => energyOperator A (d t) (A.adjoint f))
      (𝓝[>] 0) (𝓝 ((1 - S) (A.adjoint f))) := by
    have hh := A.adjoint.continuous.tendsto ((1 - R) f) |>.comp
      (generatorOperator_tendsto hdpos hdlim hpR hnR hdR f)
    convert hh using 1
    · funext t
      exact energyOperator_adjoint A (hdpos t) f
    · simp only [sub_apply, one_apply_eq_self, map_sub, R, S, comp_apply]
  have hC (t : ℝ) (v : E) : ‖energyOperator A (d t) v‖ ≤ ‖v‖ :=
    (le_opNorm _ _).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (energyOperator_norm_le A hA (hdpos t)) (norm_nonneg v))
  have hB (v : E) : ‖(1 - S) v‖ ≤ ‖v‖ :=
    (le_opNorm _ _).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_sub_positive_contraction_norm_le hpS hnS) (norm_nonneg v))
  have hlim := strong_contraction_limit_of_dense (fun t => energyOperator A (d t))
    (1 - S) hC hB A.adjoint (denseRange_adjoint_of_injective A hi) hr u
  have hc : Continuous (fun v : E => (inner ℂ u v).re) := by fun_prop
  have hpair := hc.tendsto ((1 - S) u) |>.comp hlim
  have he : (inner ℂ u ((1 - S) u)).re = ‖u‖^2 - ‖A u‖^2 := by
    change (inner ℂ u (u - A.adjoint (A u))).re = _
    rw [inner_sub_right, Complex.sub_re, A.adjoint_inner_right]
    exact congrArg₂ (fun a b : ℝ => a - b)
      (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
      (norm_sq_eq_re_inner (𝕜 := ℂ) (A u)).symm
  rw [he] at hpair
  apply hpair.congr'
  filter_upwards [hdeq] with t ht
  dsimp only [Function.comp_def]
  rw [ht, energyOperator_pair]

omit [Nontrivial F] in
theorem regularHeat_energy_criterion_all (A : E →L[ℂ] F) (hA : ‖A‖ ≤ 1)
    (hd : DenseRange A) (g : F) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖g‖^2 - (inner ℂ g (regularHeat (A.comp A.adjoint) t g)).re ≤ C*t) ↔
      ∃ u : E, A u = g := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · have hg : g = 0 := Subsingleton.elim _ _
    constructor
    · intro _
      exact ⟨0, (map_zero A).trans hg.symm⟩
    · intro _
      refine ⟨0, le_rfl, ?_⟩
      intro t _ _
      simp [hg]
  · exact regularHeat_energy_criterion A hA hd g

omit [Nontrivial F] in
theorem regularHeat_energy_limit_all (A : E →L[ℂ] F) (hA : ‖A‖ ≤ 1)
    (hd : DenseRange A) (hi : Function.Injective A) (u : E) :
    Tendsto (fun t : ℝ => t⁻¹ * (‖A u‖^2 -
      (inner ℂ (A u) (regularHeat (A.comp A.adjoint) t (A u))).re))
      (𝓝[>] 0) (𝓝 (‖u‖^2 - ‖A u‖^2)) := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · have hu : u = 0 := hi ((Subsingleton.elim _ _ : A u = A 0))
    simp only [hu, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), inner_zero_left,
      Complex.zero_re, sub_self, mul_zero]
    exact tendsto_const_nhds
  · exact regularHeat_energy_limit A hA hd hi u

end SFLean.Full.W.HFKA06
