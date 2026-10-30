module

-- SPDX-License-Identifier: Apache-2.0
-- Induction and scaling adapted from SFLean/W/THW002/Poincare.lean.
-- Its cube proof derives from openai/math at
-- fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.
public import SFLean.W.THX010.Interval

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.THX010

open SFLean.Full.W.THW002

theorem finCube_centered_bound (n : ℕ) (W : (Fin n → ℝ) → ℝ)
    (hW : ContDiff ℝ ∞ W) :
    (∫ x in realFinCube n, (W x-(∫ y in realFinCube n, W y ∂(flatLaw n))/2^n)^2 ∂(flatLaw n)) ≤
      (1/2:ℝ)*(∫ x in realFinCube n, ∑ i, (coordPartial W x i)^2 ∂(flatLaw n)) := by
  induction n with
  | zero => simp [realFinCube_integral_zero]
  | succ n ih =>
    let F : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ W (Fin.cons p.1 p.2)
    have hF : Continuous F := hW.continuous.comp (real_finCons_smooth n).continuous
    let R : ℝ → ℝ := fun t ↦ (∫ z in realFinCube n, F (t,z) ∂(flatLaw n))/2^n
    let C : (Fin n → ℝ) → ℝ := fun z ↦ (∫ t in Icc (-1:ℝ) 1, F (t,z) ∂lineLaw)/2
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
    have htail (t : ℝ) : (∫ z in realFinCube n, (F (t,z)-R t)^2 ∂(flatLaw n)) ≤
        (1/2:ℝ)*(∫ z in realFinCube n, ET (t,z) ∂(flatLaw n)) := by
      have h := ih (fun z ↦ W (Fin.cons t z)) (real_finCube_slice_smooth n W hW t)
      simpa only [real_finCube_slice_partial n W hW] using h
    have hhead (z : Fin n → ℝ) : (∫ t in Icc (-1:ℝ) 1, (F (t,z)-C z)^2 ∂lineLaw) ≤
        (1/2:ℝ)*(∫ t in Icc (-1:ℝ) 1, E0 (t,z) ∂lineLaw) := by
      have h := unit_interval_poincare (fun t ↦ W (Fin.cons t z))
        (real_finCube_line_smooth n W hW z)
      simp only [real_finCube_line_deriv n W hW] at h
      norm_num at h
      exact h
    have ht := setIntegral_mono_on (μ := lineLaw) (s := Icc (-1:ℝ) 1)
      ((real_interval_cube_integral_continuous n _ hVR).continuousOn.integrableOn_Icc)
      (((real_interval_cube_integral_continuous n ET hET).const_mul (1/2:ℝ)).continuousOn.integrableOn_Icc)
      measurableSet_Icc (fun t _ ↦ htail t)
    have hh := setIntegral_mono_on (μ := flatLaw n)
      (realFinCube_integrable n _ (real_cube_interval_integral_continuous n _ hVC))
      (realFinCube_integrable n _ ((real_cube_interval_integral_continuous n E0 hE0).const_mul (1/2:ℝ)))
      (realFinCube_isCompact n).measurableSet (fun z _ ↦ hhead z)
    rw [integral_const_mul] at ht hh
    have hvar := (real_interval_cube_variance_le n F hF).trans (add_le_add ht hh)
    rw [← real_interval_cube_integral_swap n E0 hE0] at hvar
    have he (t : ℝ) : (∫ z in realFinCube n, ∑ i : Fin (n+1),
        (coordPartial W (Fin.cons t z) i)^2 ∂(flatLaw n)) =
        (∫ z in realFinCube n, E0 (t,z) ∂(flatLaw n))+(∫ z in realFinCube n, ET (t,z) ∂(flatLaw n)) := by
      simp_rw [Fin.sum_univ_succ]
      exact integral_add
        (realFinCube_integrable n _ (hE0.comp (continuous_const.prodMk continuous_id)))
        (realFinCube_integrable n _ (hET.comp (continuous_const.prodMk continuous_id)))
    have hWC : Continuous (fun x ↦ (W x-(∫ y in realFinCube (n+1), W y ∂(flatLaw (n+1)))/2^(n+1))^2) :=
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
      _ ≤ (1/2:ℝ)*(∫ t in Icc (-1:ℝ) 1, ∫ z in realFinCube n, ET (t,z) ∂(flatLaw n) ∂lineLaw)+
          (1/2:ℝ)*(∫ t in Icc (-1:ℝ) 1, ∫ z in realFinCube n, E0 (t,z) ∂(flatLaw n) ∂lineLaw) := hvar
      _ = _ := by ring

theorem scaledCube_centered_bound (n : ℕ) (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (W : (Fin n → ℝ) → ℝ) (hW : ContDiff ℝ ∞ W) :
    (∫ x in realScaledCube n c r,
      (W x-(∫ y in realScaledCube n c r, W y ∂(flatLaw n))/(2*r)^n)^2 ∂(flatLaw n)) ≤
      (1/2:ℝ)*r^2*(∫ x in realScaledCube n c r, ∑ i, (coordPartial W x i)^2 ∂(flatLaw n)) := by
  have hm : (∫ y in realScaledCube n c r, W y ∂(flatLaw n))/(2*r)^n =
      (∫ y in realFinCube n, W (c+r • y) ∂(flatLaw n))/2^n := by
    rw [realScaledCube_integral n c hr,mul_pow]
    field_simp
  have h := finCube_centered_bound n (fun x ↦ W (c+r • x))
    (hW.comp (contDiff_const.add (contDiff_id.const_smul r)))
  simp_rw [real_affine_coordPartial n W hW,mul_pow,← Finset.mul_sum] at h
  rw [integral_const_mul] at h
  rw [hm,realScaledCube_integral n c hr,realScaledCube_integral n c hr]
  calc
    _ ≤ r^n*((1/2:ℝ)*(r^2*(∫ x in realFinCube n, ∑ i, (coordPartial W (c+r • x) i)^2 ∂(flatLaw n)))) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg hr.le n)
    _ = _ := by ring

end SFLean.Full.W.THX010
