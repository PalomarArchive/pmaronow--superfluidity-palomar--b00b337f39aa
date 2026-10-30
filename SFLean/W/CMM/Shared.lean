module

public import SFLean.Full.Contrib.CMM.TraceLeaves
public import SFLean.W.AMM.Easy
public import SFLean.W.AMM.Field
public import SFLean.W.AMM.Truncation
public import SFLean.W.AMM.Operators

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CMM
open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Slab

theorem temperature_pos (a : Application) (ha : a.Valid) : 0 < a.q.T :=
  ha.2.1.2.2.2.2.2.1

theorem time_pos (a : Application) (ha : a.Valid) : 0 < a.q.t :=
  ha.2.1.2.2.2.2.2.2.1

theorem TimePotentialBoundStatement_of_torus
    (h : SFLean.Full.Contrib.AMM.TimePotentialBoundStatement) :
    SFLean.Full.Contrib.CMM.TimePotentialBoundStatement := h

theorem GapSummabilityStatement_of_torus
    (h : SFLean.Full.Contrib.AMM.GapSummabilityStatement) :
    SFLean.Full.Contrib.CMM.GapSummabilityStatement := h

theorem MomentTruncationStatement_of_torus
    (h : SFLean.Full.Contrib.AMM.MomentTruncationStatement) :
    SFLean.Full.Contrib.CMM.MomentTruncationStatement := h

theorem TimePotentialBoundStatement_holds :
    SFLean.Full.Contrib.CMM.TimePotentialBoundStatement :=
  SFLean.Full.W.AMM.TimePotentialBoundStatement_holds

theorem GapSummabilityStatement_holds :
    SFLean.Full.Contrib.CMM.GapSummabilityStatement :=
  SFLean.Full.W.AMM.GapSummabilityStatement_holds

theorem MomentTruncationStatement_holds :
    SFLean.Full.Contrib.CMM.MomentTruncationStatement :=
  SFLean.Full.W.AMM.MomentTruncationStatement_holds

theorem NativeProductTraceStatement_holds :
    SFLean.Full.Contrib.CMM.NativeProductTraceStatement := by
  intro a _
  exact SFLean.Full.W.SDX025.KernelProductTraceStatement_holds a.law

theorem CanonicalPaymentStatement_holds : SFLean.Full.Contrib.CMM.CanonicalPaymentStatement := by
  intro h a ha Ci _hCi A n J W hW hgap
  let q := a.q
  have hb : 0 < beta q := inv_pos.mpr (temperature_pos a ha)
  let B := (J.factorial : ℝ≥0∞)⁻¹ * ∫⁻ X, ∑ π : Equiv.Perm (Fin J),
    ∏ i : Fin J, auxiliaryFieldKernel q.geometry A n (beta q) (fun _ => 0) (X i) (X (π i))
    ∂positionLaw q.geometry J
  have hi : (∫⁻ X, ∑ π : Equiv.Perm (Fin J),
      ∏ i : Fin J, auxiliaryFieldKernel q.geometry A n (beta q) W (X i) (X (π i))
        ∂positionLaw q.geometry J) ≤ ENNReal.ofReal (Real.exp (beta q*J))*
      (∫⁻ X, ∑ π : Equiv.Perm (Fin J),
        ∏ i : Fin J, auxiliaryFieldKernel q.geometry A n (beta q) (fun _ => 0) (X i) (X (π i))
          ∂positionLaw q.geometry J) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro X
    calc
      _ ≤ ∑ π : Equiv.Perm (Fin J), ∏ i : Fin J,
          (ENNReal.ofReal (Real.exp (beta q))*auxiliaryFieldKernel q.geometry A n (beta q)
            (fun _ => 0) (X i) (X (π i))) := by
        apply Finset.sum_le_sum
        intro π _
        exact Finset.prod_le_prod fun i _ => SFLean.Full.W.AMM.auxiliary_field_bound h q.geometry A n (beta q) hb W hW _ _
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (J:ℝ),
          Finset.mul_sum]
  have hpre : ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*J)) *
      ENNReal.ofReal (Real.exp (-beta q*gap a.constants q n*J)) *
      ENNReal.ofReal (Real.exp (beta q*J)) ≤
      ENNReal.ofReal (Real.exp (-beta q*(gap a.constants q n/2)*J)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hgap n).1 (mul_nonneg hb.le (Nat.cast_nonneg J))
    nlinarith
  calc
    _ ≤ ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*J)) *
        (ENNReal.ofReal (Real.exp (-beta q*gap a.constants q n*J))*
          ENNReal.ofReal (Real.exp (beta q*J))*B) := by
      unfold idealCanonical
      dsimp only [B]
      convert mul_le_mul_right hi
        (ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*J))*
          ENNReal.ofReal (Real.exp (-beta q*gap a.constants q n*J))*(J.factorial : ℝ≥0∞)⁻¹) using 1 <;>
        (dsimp only [q]; ac_rfl)
    _ = (ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*J))*
        ENNReal.ofReal (Real.exp (-beta q*gap a.constants q n*J))*
          ENNReal.ofReal (Real.exp (beta q*J)))*B := by ac_rfl
    _ ≤ ENNReal.ofReal (Real.exp (-beta q*(gap a.constants q n/2)*J))*B := mul_le_mul_left hpre B
    _ = _ := by unfold idealCanonical; dsimp only [B, q]; ac_rfl

end SFLean.Full.W.CMM
