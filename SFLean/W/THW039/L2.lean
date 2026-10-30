module

public import SFLean.W.THW039.Algebra
public import OAI.Analysis.HardSphere.Orbitals.FieldApply
public import Mathlib.MeasureTheory.Function.UnifTight

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW039

section General

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E]

theorem dominated_toLp_tendsto
    {f : ℕ → α → ℂ} {g : α → ℂ} {b : α → E}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ) (hb : MemLp b 2 μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖b x‖)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have ht : UnifTight f 2 μ := by
    intro ε hε
    obtain ⟨s, hsm, hs, hsb⟩ := UnifTight.exists_measurableSet_indicator
      (unifTight_const (ι := ℕ) (by norm_num) hb) hε.ne'
    refine ⟨s, hs.ne, fun n => le_trans ?_ (hsb n)⟩
    apply eLpNorm_mono_ae
    · exact (hf n).aestronglyMeasurable.indicator hsm.compl
    · filter_upwards [hbound n] with x hx
      by_cases hxs : x ∈ sᶜ <;> simp [hxs, hx]
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr
  exact tendsto_Lp_of_tendsto_ae (by norm_num) (by norm_num)
    (fun n => (hf n).aestronglyMeasurable) hg
    (OAI.L2Contraction.unifIntegrable_of_domination (by norm_num) (by norm_num) hb
      (fun n => (hf n).aestronglyMeasurable) hbound) ht hl

variable [NormedSpace ℝ E]

theorem fieldApply_fixed_tendsto
    (A : E → E →L[ℝ] ℂ) (hA : Continuous A) (hb : ∀ z, ‖A z‖ ≤ 1)
    (u : ℕ → Lp E 2 μ) (u₀ : Lp E 2 μ)
    (hu : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (u₀ x))) (v : Lp E 2 μ) :
    Tendsto (fun n => OAI.L2Contraction.fieldApply (fun x => A (u n x))
      (OAI.L2Contraction.coeff_meas A hA (u n))
      (Eventually.of_forall (fun x => hb (u n x))) v) atTop
      (𝓝 (OAI.L2Contraction.fieldApply (fun x => A (u₀ x))
        (OAI.L2Contraction.coeff_meas A hA u₀)
        (Eventually.of_forall (fun x => hb (u₀ x))) v)) := by
  apply dominated_toLp_tendsto _ _ (Lp.memLp v)
  · intro n
    exact Eventually.of_forall fun x => (A (u n x)).le_opNorm (v x) |>.trans
      (by nlinarith [norm_nonneg (v x), hb (u n x)])
  · filter_upwards [hu] with x hx
    exact ((ContinuousLinearMap.apply ℝ ℂ (v x)).continuous.tendsto _).comp
      (hA.continuousAt.tendsto.comp hx)

theorem fieldApply_tendsto
    (A : E → E →L[ℝ] ℂ) (hA : Continuous A) (hb : ∀ z, ‖A z‖ ≤ 1)
    (u : ℕ → Lp E 2 μ) (u₀ : Lp E 2 μ)
    (hu : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (u₀ x)))
    (v : ℕ → Lp E 2 μ) (v₀ : Lp E 2 μ) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => OAI.L2Contraction.fieldApply (fun x => A (u n x))
      (OAI.L2Contraction.coeff_meas A hA (u n))
      (Eventually.of_forall (fun x => hb (u n x))) (v n)) atTop
      (𝓝 (OAI.L2Contraction.fieldApply (fun x => A (u₀ x))
        (OAI.L2Contraction.coeff_meas A hA u₀)
        (Eventually.of_forall (fun x => hb (u₀ x))) v₀)) := by
  have hd : Tendsto (fun n =>
      OAI.L2Contraction.fieldApply (fun x => A (u n x))
        (OAI.L2Contraction.coeff_meas A hA (u n))
        (Eventually.of_forall (fun x => hb (u n x))) (v n) -
      OAI.L2Contraction.fieldApply (fun x => A (u n x))
        (OAI.L2Contraction.coeff_meas A hA (u n))
        (Eventually.of_forall (fun x => hb (u n x))) v₀) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => OAI.L2Contraction.norm_fieldApply_sub_le _ _ _ (v n) v₀)
    simpa using (hv.sub_const v₀).norm
  simpa only [sub_add_cancel, zero_add] using
    hd.add (fieldApply_fixed_tendsto A hA hb u u₀ hu v₀)

end General

def singleVectorCLM {I : Type*} [Fintype I] (i : I) : ℂ →L[ℂ] EuclideanSpace ℂ I :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : I => ℂ) i)

def vectorLpCLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (I : Type*) [Fintype I] : (I → Lp ℂ 2 μ) →L[ℂ] Lp (EuclideanSpace ℂ I) 2 μ :=
  ∑ i : I, ((singleVectorCLM i).compLpL 2 μ).comp (ContinuousLinearMap.proj i)

theorem coe_vectorLpCLM {α I : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype I]
    (u : I → Lp ℂ 2 μ) :
    vectorLpCLM μ I u =ᵐ[μ] fun x => WithLp.toLp 2 (fun i => u i x) := by
  have hi : ∀ᵐ x ∂μ, ∀ i : I,
      (singleVectorCLM i).compLpL 2 μ (u i) x = singleVectorCLM i (u i x) :=
    ae_all_iff.mpr (fun i => (singleVectorCLM i).coeFn_compLpL (u i))
  have hs := Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : I => (singleVectorCLM i).compLpL 2 μ (u i))
  filter_upwards [hi, hs] with x hx hsx
  simp only [vectorLpCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [hsx]
  simp_rw [hx]
  ext i
  simp [singleVectorCLM, ContinuousLinearMap.single_apply]

theorem norm_sq_toLp_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re]
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq]
  · exact L2.integrable_inner _ _

theorem norm_vectorLpCLM_sq {α I : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype I]
    (u : I → Lp ℂ 2 μ) : ‖vectorLpCLM μ I u‖ ^ 2 = ∑ i : I, ‖u i‖ ^ 2 := by
  have hm : MemLp (fun x => WithLp.toLp 2 (fun i => u i x)) 2 μ :=
    memLp_piLp_iff.mpr (fun i => Lp.memLp (u i))
  have he : vectorLpCLM μ I u = hm.toLp _ :=
    Lp.ext ((coe_vectorLpCLM u).trans hm.coeFn_toLp.symm)
  rw [he, norm_sq_toLp_integral]
  simp only [EuclideanSpace.norm_sq_eq]
  rw [integral_finsetSum (f := fun i x => ‖u i x‖ ^ 2) Finset.univ
    (fun i _ => (Lp.memLp (u i)).integrable_norm_pow (by norm_num))]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Lp.toLp_coeFn] using (OAI.HardSphere.norm_sq_toLp_eq_integral (Lp.memLp (u i))).symm

open SFLean.Full.Thermal.Energy

def permutationScalarCLM (g : Geometry) {j : ℕ} (π : Equiv.Perm (Fin j)) :
    Scalar g j →L[ℂ] Scalar g j :=
  (Lp.compMeasurePreservingₗᵢ ℂ (permuteConfig π)
    (measurePreserving_permuteConfig g π)).toContinuousLinearMap

def valueBundleCLM (g : Geometry) (j : ℕ) :
    Scalar g j →L[ℂ] Lp (EuclideanSpace ℂ (Equiv.Perm (Fin j))) 2 (configLaw g j) :=
  (vectorLpCLM (configLaw g j) (Equiv.Perm (Fin j))).comp
    (ContinuousLinearMap.pi (fun π => permutationScalarCLM g π))

def gradientBundleCLM (g : Geometry) (j : ℕ) (p : Direction j) :
    Jet g j →L[ℂ] Lp (EuclideanSpace ℂ (Equiv.Perm (Fin j))) 2 (configLaw g j) :=
  (vectorLpCLM (configLaw g j) (Equiv.Perm (Fin j))).comp
    (ContinuousLinearMap.pi (fun π => (permutationScalarCLM g π).comp
      ((ContinuousLinearMap.proj (π.symm p.1, p.2)).comp
        (ContinuousLinearMap.snd ℂ (Scalar g j) (Direction j → Scalar g j)))))

theorem coe_valueBundleCLM {g : Geometry} {j : ℕ} (u : Scalar g j) :
    valueBundleCLM g j u =ᵐ[configLaw g j] permutationVector u := by
  have hp : ∀ᵐ X ∂configLaw g j, ∀ π : Equiv.Perm (Fin j),
      permutationScalarCLM g π u X = u (permuteConfig π X) :=
    ae_all_iff.mpr (fun π => Lp.coeFn_compMeasurePreserving u
      (measurePreserving_permuteConfig g π))
  filter_upwards [hp, coe_vectorLpCLM (fun π => permutationScalarCLM g π u)] with X hX hY
  change vectorLpCLM (configLaw g j) (Equiv.Perm (Fin j))
    (fun π => permutationScalarCLM g π u) X = _
  rw [hY]
  ext π
  exact hX π

theorem coe_gradientBundleCLM {g : Geometry} {j : ℕ} (u : Jet g j) (p : Direction j) :
    gradientBundleCLM g j p u =ᵐ[configLaw g j]
      fun X => WithLp.toLp 2 (fun π : Equiv.Perm (Fin j) =>
        u.2 (π.symm p.1, p.2) (permuteConfig π X)) := by
  have hp : ∀ᵐ X ∂configLaw g j, ∀ π : Equiv.Perm (Fin j),
      permutationScalarCLM g π (u.2 (π.symm p.1, p.2)) X =
        u.2 (π.symm p.1, p.2) (permuteConfig π X) :=
    ae_all_iff.mpr (fun π => Lp.coeFn_compMeasurePreserving _
      (measurePreserving_permuteConfig g π))
  filter_upwards [hp, coe_vectorLpCLM
    (fun π => permutationScalarCLM g π (u.2 (π.symm p.1, p.2)))] with X hX hY
  change vectorLpCLM (configLaw g j) (Equiv.Perm (Fin j))
    (fun π => permutationScalarCLM g π (u.2 (π.symm p.1, p.2))) X = _
  rw [hY]
  ext π
  exact hX π

theorem norm_valueBundleCLM_sq {g : Geometry} {j : ℕ} (u : Scalar g j) :
    ‖valueBundleCLM g j u‖ ^ 2 = (Nat.factorial j : ℝ) * ‖u‖ ^ 2 := by
  change ‖vectorLpCLM (configLaw g j) (Equiv.Perm (Fin j))
    (fun π => permutationScalarCLM g π u)‖ ^ 2 = _
  rw [norm_vectorLpCLM_sq]
  have he (π : Equiv.Perm (Fin j)) : ‖permutationScalarCLM g π u‖ = ‖u‖ :=
    Lp.norm_compMeasurePreserving _ _
  simp [he, Fintype.card_perm, Fintype.card_fin]

theorem sum_norm_gradientBundleCLM_sq {g : Geometry} {j : ℕ} (u : Jet g j) :
    (∑ p : Direction j, ‖gradientBundleCLM g j p u‖ ^ 2) =
      (Nat.factorial j : ℝ) * kinetic u := by
  have he (p : Direction j) : ‖gradientBundleCLM g j p u‖ ^ 2 =
      ∑ π : Equiv.Perm (Fin j), ‖u.2 (π.symm p.1, p.2)‖ ^ 2 := by
    change ‖vectorLpCLM (configLaw g j) (Equiv.Perm (Fin j))
      (fun π => permutationScalarCLM g π (u.2 (π.symm p.1, p.2)))‖ ^ 2 = _
    rw [norm_vectorLpCLM_sq]
    apply Finset.sum_congr rfl
    intro π _
    rw [show ‖permutationScalarCLM g π (u.2 (π.symm p.1, p.2))‖ =
      ‖u.2 (π.symm p.1, p.2)‖ from Lp.norm_compMeasurePreserving _ _]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hs (π : Equiv.Perm (Fin j)) :
      (∑ p : Direction j, ‖u.2 (π.symm p.1, p.2)‖ ^ 2) = kinetic u :=
    Equiv.sum_comp (π.symm.prodCongr (Equiv.refl (Fin 3))) (fun p => ‖u.2 p‖ ^ 2)
  simp [hs, Fintype.card_perm, Fintype.card_fin]

end SFLean.Full.W.THW039
