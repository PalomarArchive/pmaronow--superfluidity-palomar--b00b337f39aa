module

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the dimension-generic cube Rellich donor of SlowEquilibration,
-- derived from openai/math fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.
-- Changes: explicit named measures, local namespace, and specific imports.
public import SFLean.W.OPW020.RellichCalculus

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology
namespace SFLean.Full.W.OPW020

theorem real_interval_cube_variance_le (n : ℕ)
    (F : ℝ × (Fin n → ℝ) → ℝ) (hF : Continuous F) :
    (∫ t in Icc (-1:ℝ) 1, ∫ z in realFinCube n,
      (F (t,z)-(∫ s in Icc (-1:ℝ) 1, ∫ y in realFinCube n, F (s,y) ∂standardLaw _ ∂standardLaw _)/(2*2^n))^2 ∂standardLaw _ ∂standardLaw _) ≤
    (∫ t in Icc (-1:ℝ) 1, ∫ z in realFinCube n,
      (F (t,z)-(∫ y in realFinCube n, F (t,y) ∂standardLaw _)/2^n)^2 ∂standardLaw _ ∂standardLaw _) +
    (∫ z in realFinCube n, ∫ t in Icc (-1:ℝ) 1,
      (F (t,z)-(∫ s in Icc (-1:ℝ) 1, F (s,z) ∂standardLaw _)/2)^2 ∂standardLaw _ ∂standardLaw _) := by
  let m : ℝ := 2^n
  have hm : 0 < m := pow_pos (by norm_num) n
  let : IsFiniteMeasure ((standardLaw _).restrict (realFinCube n)) :=
    isFiniteMeasure_restrict.mpr (realFinCube_isCompact n).measure_ne_top
  let R : ℝ → ℝ := fun t ↦ (∫ z in realFinCube n, F (t,z) ∂standardLaw _)/m
  let C : (Fin n → ℝ) → ℝ := fun z ↦ (∫ t in Icc (-1:ℝ) 1, F (t,z) ∂standardLaw _)/2
  let M : ℝ := (∫ t in Icc (-1:ℝ) 1, ∫ z in realFinCube n, F (t,z) ∂standardLaw _ ∂standardLaw _)/(2*m)
  have hR : Continuous R := (real_interval_cube_integral_continuous n F hF).div_const m
  have hC : Continuous C := (real_cube_interval_integral_continuous n F hF).div_const 2
  have hmean : (∫ z in realFinCube n, C z ∂standardLaw _)/m = M := by
    dsimp [C,M]
    rw [integral_div,← real_interval_cube_integral_swap n F hF]
    ring
  have hFC : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ (F p-C p.2)^2) :=
    (hF.sub (hC.comp continuous_snd)).pow 2
  have hFR : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ (F p-R p.1)^2) :=
    (hF.sub (hR.comp continuous_fst)).pow 2
  have hFM : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ (F p-M)^2) :=
    (hF.sub continuous_const).pow 2
  have hpt (t : ℝ) : m*(R t-M)^2 ≤ ∫ z in realFinCube n, (F (t,z)-C z)^2 ∂standardLaw _ := by
    have hc : Continuous (fun z ↦ F (t,z)-C z) :=
      (hF.comp (continuous_const.prodMk continuous_id)).sub hC
    have h := real_mean_square_contraction ((standardLaw _).restrict (realFinCube n))
      (by rw [realFinCube_mass]; exact hm) _
      (realFinCube_integrable n _ hc) (realFinCube_integrable n _ (hc.pow 2))
    have hi : IntegrableOn (fun z ↦ F (t,z)) (realFinCube n) (standardLaw _) :=
      realFinCube_integrable n _ (hF.comp (continuous_const.prodMk continuous_id))
    rw [realFinCube_mass,integral_sub hi
      (realFinCube_integrable n _ hC),sub_div,hmean] at h
    exact h
  have hbound := setIntegral_mono_on (μ := (standardLaw _)) (s := Icc (-1:ℝ) 1)
    (((continuous_const : Continuous (fun _ : ℝ ↦ m)).mul
      ((hR.sub (continuous_const : Continuous (fun _ : ℝ ↦ M))).pow 2)).continuousOn.integrableOn_Icc)
    ((real_interval_cube_integral_continuous n _ hFC).continuousOn.integrableOn_Icc)
    measurableSet_Icc (fun t _ ↦ hpt t)
  have hdecomp (t : ℝ) : (∫ z in realFinCube n, (F (t,z)-M)^2 ∂standardLaw _) =
      (∫ z in realFinCube n, (F (t,z)-R t)^2 ∂standardLaw _)+m*(R t-M)^2 := by
    have hc : Continuous (fun z : Fin n → ℝ ↦ F (t,z)) :=
      hF.comp (continuous_const.prodMk continuous_id)
    have h := real_mean_square_decomposition ((standardLaw _).restrict (realFinCube n))
      (by rw [realFinCube_mass]; exact hm) _
      (realFinCube_integrable n _ hc) (realFinCube_integrable n _ (hc.pow 2)) M
    simpa only [realFinCube_mass] using h
  change (∫ t in Icc (-1:ℝ) 1, ∫ z in realFinCube n, (F (t,z)-M)^2 ∂standardLaw _ ∂standardLaw _) ≤
    (∫ t in Icc (-1:ℝ) 1, ∫ z in realFinCube n, (F (t,z)-R t)^2 ∂standardLaw _ ∂standardLaw _)+
      (∫ z in realFinCube n, ∫ t in Icc (-1:ℝ) 1, (F (t,z)-C z)^2 ∂standardLaw _ ∂standardLaw _)
  simp_rw [hdecomp]
  have hiR : IntegrableOn (fun t ↦ ∫ z in realFinCube n, (F (t,z)-R t)^2 ∂standardLaw _)
      (Icc (-1:ℝ) 1) (standardLaw _) :=
    (real_interval_cube_integral_continuous n _ hFR).continuousOn.integrableOn_Icc
  have hiM : IntegrableOn (fun t ↦ m*(R t-M)^2) (Icc (-1:ℝ) 1) (standardLaw _) :=
    (continuous_const.mul ((hR.sub continuous_const).pow 2)).continuousOn.integrableOn_Icc
  rw [integral_add hiR hiM]
  exact add_le_add le_rfl (hbound.trans_eq (real_interval_cube_integral_swap n _ hFC))

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealFinCubePoincare.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
theorem real_finCube_poincare (n : ℕ) (W : (Fin n → ℝ) → ℝ)
    (hW : ContDiff ℝ ∞ W) :
    (∫ x in realFinCube n, (W x-(∫ y in realFinCube n, W y ∂standardLaw _)/2^n)^2 ∂standardLaw _) ≤
      4*(∫ x in realFinCube n, ∑ i, (coordPartial W x i)^2 ∂standardLaw _) := by
  induction n with
  | zero => simp [realFinCube_integral_zero]
  | succ n ih =>
    let F : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ W (Fin.cons p.1 p.2)
    have hF : Continuous F := hW.continuous.comp (real_finCons_smooth n).continuous
    let R : ℝ → ℝ := fun t ↦ (∫ z in realFinCube n, F (t,z) ∂standardLaw _)/2^n
    let C : (Fin n → ℝ) → ℝ := fun z ↦ (∫ t in Icc (-1:ℝ) 1, F (t,z) ∂standardLaw _)/2
    have hR : Continuous R := (real_interval_cube_integral_continuous n F hF).div_const _
    have hC : Continuous C := (real_cube_interval_integral_continuous n F hF).div_const _
    have hVR : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ (F p-R p.1)^2) :=
      (hF.sub (hR.comp continuous_fst)).pow 2
    have hVC : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ (F p-C p.2)^2) :=
      (hF.sub (hC.comp continuous_snd)).pow 2
    let E0 : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ (coordPartial W (Fin.cons p.1 p.2) 0)^2
    let ET : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ ∑ i : Fin n,
      (coordPartial W (Fin.cons p.1 p.2) i.succ)^2
    have hE0 : Continuous E0 :=
      ((real_coordPartial_smooth W hW 0).continuous.comp (real_finCons_smooth n).continuous).pow 2
    have hET : Continuous ET := continuous_finsetSum _ (fun i _ ↦
      ((real_coordPartial_smooth W hW i.succ).continuous.comp (real_finCons_smooth n).continuous).pow 2)
    have htail (t : ℝ) : (∫ z in realFinCube n, (F (t,z)-R t)^2 ∂standardLaw _) ≤
        4*(∫ z in realFinCube n, ET (t,z) ∂standardLaw _) := by
      have h := ih (fun z ↦ W (Fin.cons t z)) (real_finCube_slice_smooth n W hW t)
      simpa only [real_finCube_slice_partial n W hW] using h
    have hhead (z : Fin n → ℝ) : (∫ t in Icc (-1:ℝ) 1, (F (t,z)-C z)^2 ∂standardLaw _) ≤
        4*(∫ t in Icc (-1:ℝ) 1, E0 (t,z) ∂standardLaw _) := by
      have h := real_interval_poincare (fun t ↦ W (Fin.cons t z))
        (real_finCube_line_smooth n W hW z) (by norm_num : (-1:ℝ)<1)
      simp only [real_finCube_line_deriv n W hW] at h
      norm_num at h
      exact h
    have ht := setIntegral_mono_on (μ := (standardLaw _)) (s := Icc (-1:ℝ) 1)
      ((real_interval_cube_integral_continuous n _ hVR).continuousOn.integrableOn_Icc)
      (((real_interval_cube_integral_continuous n ET hET).const_mul 4).continuousOn.integrableOn_Icc)
      measurableSet_Icc (fun t _ ↦ htail t)
    have hh := setIntegral_mono_on (μ := (standardLaw _))
      (realFinCube_integrable n _ (real_cube_interval_integral_continuous n _ hVC))
      (realFinCube_integrable n _ ((real_cube_interval_integral_continuous n E0 hE0).const_mul 4))
      (realFinCube_isCompact n).measurableSet (fun z _ ↦ hhead z)
    rw [integral_const_mul] at ht hh
    have hvar := (real_interval_cube_variance_le n F hF).trans (add_le_add ht hh)
    rw [← real_interval_cube_integral_swap n E0 hE0] at hvar
    have he (t : ℝ) : (∫ z in realFinCube n, ∑ i : Fin (n+1),
        (coordPartial W (Fin.cons t z) i)^2 ∂standardLaw _) =
        (∫ z in realFinCube n, E0 (t,z) ∂standardLaw _)+(∫ z in realFinCube n, ET (t,z) ∂standardLaw _) := by
      simp_rw [Fin.sum_univ_succ]
      exact integral_add
        (realFinCube_integrable n _ (hE0.comp (continuous_const.prodMk continuous_id)))
        (realFinCube_integrable n _ (hET.comp (continuous_const.prodMk continuous_id)))
    have hWC : Continuous (fun x ↦ (W x-(∫ y in realFinCube (n+1), W y ∂standardLaw _)/2^(n+1))^2) :=
      (hW.continuous.sub continuous_const).pow 2
    have hWE : Continuous (fun x ↦ ∑ i, (coordPartial W x i)^2) :=
      continuous_finsetSum _ (fun i _ ↦ (real_coordPartial_smooth W hW i).continuous.pow 2)
    rw [realFinCube_integral_succ n _ hWC,
      realFinCube_integral_succ n W hW.continuous,
      realFinCube_integral_succ n _ hWE]
    simp_rw [he]
    rw [integral_add
      ((real_interval_cube_integral_continuous n E0 hE0).continuousOn.integrableOn_Icc)
      ((real_interval_cube_integral_continuous n ET hET).continuousOn.integrableOn_Icc)]
    rw [show (2:ℝ)^(n+1)=2*2^n by rw [pow_succ]; ring]
    calc
      _ ≤ 4*(∫ t in Icc (-1:ℝ) 1, ∫ z in realFinCube n, ET (t,z) ∂standardLaw _ ∂standardLaw _)+
          4*(∫ t in Icc (-1:ℝ) 1, ∫ z in realFinCube n, E0 (t,z) ∂standardLaw _ ∂standardLaw _) := hvar
      _ = _ := by ring

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealScaledCubeIntegration.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
def realScaledCube (n : ℕ) (c : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  (fun x ↦ c+r • x) '' realFinCube n

lemma realScaledCube_isCompact (n : ℕ) (c : Fin n → ℝ) (r : ℝ) :
    IsCompact (realScaledCube n c r) :=
  (realFinCube_isCompact n).image (continuous_const.add (continuous_id.const_smul r))

lemma realScaledCube_integral (n : ℕ) (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (F : (Fin n → ℝ) → ℝ) :
    (∫ y in realScaledCube n c r, F y ∂standardLaw _) = r^n*(∫ x in realFinCube n, F (c+r • x) ∂standardLaw _) := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := r • ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hd (x : Fin n → ℝ) : HasFDerivAt (fun y ↦ c+r • y) L x :=
    L.hasFDerivAt.const_add c
  have hi : Injective (fun x : Fin n → ℝ ↦ c+r • x) := by
    intro x y h
    exact (smul_right_injective (Fin n → ℝ) hr.ne') (add_left_cancel h)
  have h := integral_image_eq_integral_abs_det_fderiv_smul (standardLaw _)
    (realFinCube_isCompact n).measurableSet (fun x _ ↦ (hd x).hasFDerivWithinAt) hi.injOn F
  have hdet : |L.det|=r^n := by
    simp [L,ContinuousLinearMap.det,LinearMap.det_smul,abs_of_pos hr]
  simpa only [realScaledCube,hdet,smul_eq_mul,integral_const_mul] using h

lemma realScaledCube_eq_closedBall (n : ℕ) (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    realScaledCube n c r = closedBall c r := by
  have hunit : realFinCube n = closedBall (0 : Fin n → ℝ) 1 := by
    rw [closedBall_pi _ (by norm_num : (0:ℝ) ≤ 1)]
    simp [realFinCube,Real.closedBall_eq_Icc]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [hunit,mem_closedBall,dist_zero_right] at hx
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hr]
    nlinarith
  · intro hy
    refine ⟨r⁻¹ • (y-c),?_,?_⟩
    · rw [hunit,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      have h : ‖y-c‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hy
      exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)).trans_eq
        (inv_mul_cancel₀ hr.ne')
    · dsimp
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]

lemma realScaledCube_mass (n : ℕ) (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    ((standardLaw _).restrict (realScaledCube n c r)).real univ = (2*r)^n := by
  have h := realScaledCube_integral n c hr (fun _ ↦ (1:ℝ))
  simpa only [integral_const,smul_eq_mul,mul_one,one_mul,realFinCube_mass,mul_pow,mul_comm] using h

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealScaledCubePoincare.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
lemma real_affine_coordPartial (n : ℕ) (W : (Fin n → ℝ) → ℝ)
    (hW : ContDiff ℝ ∞ W) (c : Fin n → ℝ) (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    coordPartial (fun y ↦ W (c+r • y)) x i = r*coordPartial W (c+r • x) i := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := r • ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hd : HasFDerivAt (fun y ↦ c+r • y) L x := L.hasFDerivAt.const_add c
  have h := ((hW.differentiable (by simp) (c+r • x)).hasFDerivAt.comp x hd).fderiv
  simp only [Function.comp_def] at h
  simp [coordPartial,h,L]

theorem real_scaledCube_poincare (n : ℕ) (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (W : (Fin n → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) :
    (∫ x in realScaledCube n c r,
      (W x-(∫ y in realScaledCube n c r, W y ∂standardLaw _)/(2*r)^n)^2 ∂standardLaw _) ≤
      4*r^2*(∫ x in realScaledCube n c r, ∑ i, (coordPartial W x i)^2 ∂standardLaw _) := by
  have hm : (∫ y in realScaledCube n c r, W y ∂standardLaw _)/(2*r)^n =
      (∫ y in realFinCube n, W (c+r • y) ∂standardLaw _)/2^n := by
    rw [realScaledCube_integral n c hr,mul_pow]
    field_simp
  have h := real_finCube_poincare n (fun x ↦ W (c+r • x))
    (hW.comp (contDiff_const.add (contDiff_id.const_smul r)))
  simp_rw [real_affine_coordPartial n W hW,mul_pow,← Finset.mul_sum] at h
  rw [integral_const_mul] at h
  rw [hm,realScaledCube_integral n c hr,realScaledCube_integral n c hr]
  calc
    _ ≤ r^n*(4*(r^2*(∫ x in realFinCube n, ∑ i, (coordPartial W (c+r • x) i)^2 ∂standardLaw _))) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg hr.le n)
    _ = _ := by ring

theorem real_scaledCube_poincare_integrable (n : ℕ) (c : Fin n → ℝ) (r : ℝ)
    (W : (Fin n → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) :
    IntegrableOn (fun x ↦ (W x-(∫ y in realScaledCube n c r, W y ∂standardLaw _)/(2*r)^n)^2)
      (realScaledCube n c r) (standardLaw _) ∧
    IntegrableOn (fun x ↦ ∑ i, (coordPartial W x i)^2) (realScaledCube n c r) (standardLaw _) := by
  constructor
  · exact ((hW.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact
      (realScaledCube_isCompact n c r)
  · apply ContinuousOn.integrableOn_compact (realScaledCube_isCompact n c r)
    exact (continuous_finsetSum _ (fun i _ ↦ (real_coordPartial_smooth W hW i).continuous.pow 2)).continuousOn

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealCountableScalarCompactness.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
theorem real_countable_bounded_subsequence {localIndex : Type*} [Countable localIndex]
    (a : ℕ → localIndex → ℝ) (B : localIndex → ℝ) (hb : ∀ j i, |a j i| ≤ B i) :
    ∃ f : localIndex → ℝ, ∃ nu : ℕ → ℕ, StrictMono nu ∧
      ∀ i, Tendsto (fun j ↦ a (nu j) i) atTop (𝓝 (f i)) := by
  have hc : IsCompact (univ.pi (fun i ↦ Icc (-B i) (B i))) :=
    isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hmem (j : ℕ) : a j ∈ univ.pi (fun i ↦ Icc (-B i) (B i)) := by
    intro i _
    exact abs_le.mp (hb j i)
  obtain ⟨f,_,nu,hnu,ht⟩ := hc.tendsto_subseq hmem
  exact ⟨f,nu,hnu,fun i ↦ ((continuous_apply i).tendsto f).comp ht⟩

/- Adapted from lean/OAI/Geometry/NodalSets/Elliptic/RealFiniteWeightedCauchy.lean at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb. -/
theorem real_finite_weighted_cauchy {localIndex : Type*} [Fintype localIndex]
    (a : ℕ → localIndex → ℝ) (f w : localIndex → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, Tendsto (fun j ↦ a j i) atTop (𝓝 (f i))) :
    ∀ eps > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      (∑ k, w k*(a i k-a j k)^2) < eps := by
  classical
  let S : ℕ → ℝ := fun j ↦ ∑ k, w k*(a j k-f k)^2
  have ht : Tendsto S atTop (𝓝 0) := by
    have h : Tendsto S atTop (𝓝 (∑ k, w k*(f k-f k)^2)) :=
      tendsto_finsetSum (Finset.univ : Finset localIndex) (fun k _ ↦
      tendsto_const_nhds.mul (((ha k).sub tendsto_const_nhds).pow 2))
    simpa only [sub_self,zero_pow (by decide : 2≠0),mul_zero,Finset.sum_const_zero] using h
  intro eps heps
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const (show 0 < eps/4 by linarith))
  refine ⟨N,fun i hi j hj ↦ ?_⟩
  have hb : (∑ k, w k*(a i k-a j k)^2) ≤ 2*(S i+S j) := by
    dsimp [S]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hsq : (a i k-a j k)^2 ≤ 2*((a i k-f k)^2+(a j k-f k)^2) := by
      nlinarith [sq_nonneg (a i k+a j k-2*f k)]
    calc
      _ ≤ w k*(2*((a i k-f k)^2+(a j k-f k)^2)) := mul_le_mul_of_nonneg_left hsq (hw k)
      _ = _ := by ring
  exact hb.trans_lt (by linarith [hN i hi,hN j hj])


end SFLean.Full.W.OPW020
