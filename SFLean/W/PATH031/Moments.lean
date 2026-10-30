module

public import SFLean.W.PATH031.Signed
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.PATH031

open SFLean.Full.Defs.Paths SFLean.Full.Winding

lemma integral_signed {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → R3) (hW : Measurable W)
    (hSym : ∀ S : SignedPermutation, (μ.map W).map (signedAction S) = μ.map W)
    (S : SignedPermutation) (f : R3 → ℝ) (hf : Measurable f)
    (_hfInt : Integrable (fun s => f (W s)) μ) :
    (∫ s, f (signedAction S (W s)) ∂μ) = ∫ s, f (W s) ∂μ := by
  have hA := (signedAction_continuous S).measurable
  calc
    (∫ s, f (signedAction S (W s)) ∂μ) =
        ∫ x, f (signedAction S x) ∂μ.map W :=
      (integral_map_of_stronglyMeasurable hW (hf.comp hA).stronglyMeasurable).symm
    _ = ∫ x, f x ∂(μ.map W).map (signedAction S) :=
      (integral_map_of_stronglyMeasurable hA hf.stronglyMeasurable).symm
    _ = ∫ x, f x ∂μ.map W := by rw [hSym S]
    _ = ∫ s, f (W s) ∂μ := integral_map_of_stronglyMeasurable hW hf.stronglyMeasurable

lemma integral_coordinate_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → R3) (hW : Measurable W)
    (hSym : ∀ S : SignedPermutation, (μ.map W).map (signedAction S) = μ.map W)
    (i : Fin 3) (hi : Integrable (fun s => W s i) μ) : (∫ s, W s i ∂μ) = 0 := by
  have h := integral_signed μ W hW hSym (Equiv.refl _, fun _ => true)
    (fun w => w i) (by fun_prop) hi
  simp [signedAction, integral_neg] at h
  linarith

lemma integral_cross_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → R3) (hW : Measurable W)
    (hSym : ∀ S : SignedPermutation, (μ.map W).map (signedAction S) = μ.map W)
    (i j : Fin 3) (hij : i ≠ j) (hInt : Integrable (fun s => W s i * W s j) μ) :
    (∫ s, W s i * W s j ∂μ) = 0 := by
  have h := integral_signed μ W hW hSym
    (Equiv.refl _, fun k => decide (k = i))
    (fun w => w i * w j) (by fun_prop) hInt
  simp [signedAction, hij.symm, integral_neg] at h
  linarith

lemma integral_sq_coordinate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → R3) (hW : Measurable W)
    (hSym : ∀ S : SignedPermutation, (μ.map W).map (signedAction S) = μ.map W)
    (i : Fin 3) (hi : Integrable (fun s => W s i ^ 2) μ) :
    (∫ s, W s i ^ 2 ∂μ) = ∫ s, W s 0 ^ 2 ∂μ := by
  have h := integral_signed μ W hW hSym (Equiv.swap i 0, fun _ => false)
    (fun w => w i ^ 2) (by fun_prop) hi
  simpa [signedAction] using h.symm

theorem SymmetryMomentsStatement_holds : SFLean.Full.Winding.SymmetryMomentsStatement := by
  intro N L a β hp hW hLp hSym
  let := hp
  have hcoord (i : Fin 3) : MemLp (fun s => winding N L s i) 2 (bose N L a β) :=
    hLp.eval_piLp i
  have hmean (i : Fin 3) : (∫ s, winding N L s i ∂bose N L a β) = 0 :=
    integral_coordinate_zero (bose N L a β) (winding N L) hW hSym i
      ((hcoord i).integrable (by norm_num))
  have hvar : variance (bose N L a β) (fun s => winding N L s 0) =
      ∫ s, winding N L s 0 ^ 2 ∂bose N L a β := by
    unfold variance
    rw [ProbabilityTheory.variance_eq_sub (hcoord 0), hmean 0]
    simp
  have hprod (i j : Fin 3) :
      (∫ s, winding N L s i * winding N L s j ∂bose N L a β) =
        if i = j then variance (bose N L a β) (fun s => winding N L s 0) else 0 := by
    split_ifs with hij
    · subst j
      simp_rw [← pow_two]
      exact (integral_sq_coordinate (bose N L a β) (winding N L) hW hSym i
        (hcoord i).integrable_sq).trans hvar.symm
    · exact integral_cross_zero (bose N L a β) (winding N L) hW hSym i j hij
        ((hcoord i).integrable_mul (hcoord j))
  refine ⟨hSym, ?_, ?_⟩
  · ext i
    rw [eval_integral_piLp (fun j => (hcoord j).integrable (by norm_num)), hmean i]
    rfl
  · intro i j
    change ProbabilityTheory.covariance (fun s => winding N L s i)
      (fun s => winding N L s j) (bose N L a β) = _
    rw [ProbabilityTheory.covariance_eq_sub (hcoord i) (hcoord j), hmean i, hmean j]
    simpa only [Pi.mul_apply, zero_mul, sub_zero] using hprod i j

end SFLean.Full.W.PATH031
