module

public import SFLean.W.DEDUP11.FiniteFrame
public import SFLean.W.ARM11.Domain
public import SFLean.W.ARM24.Basic

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.DEDUP11
open SFLean.Full.Thermal.Energy

theorem finite_insertion_trace (p : Parameters) (hT : 0 < p.T) (n : ℕ)
    (W : Point → ℝ) (hW : boundedField W)
    (f : FrameData p.geometry (n+1)) (Cins Cframe : ℝ) (hC : 0 ≤ Cframe)
    (hbound : FrameBoundStatement p (n+1) f Cframe)
    (henergy : FrameEnergyStatement p (n+1) f Cins)
    {I : Type*} [Fintype I] (u : I → Jet p.geometry n)
    (hmem : ∀ i, u i ∈ formDomain p.geometry (radius p) n univ true)
    (hon : Orthonormal ℂ (fun i => (u i).1)) :
    ENNReal.ofReal (f.frequencies.card : ℝ) *
      ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T)) *
        (∑ i, ENNReal.ofReal (Real.exp (-fieldEnergy W (u i)/p.T))) ≤
      ENNReal.ofReal Cframe * distinguishedPartition p (n+1) W := by
  have hex (a : f.frequencies × I) := henergy W hW (u a.2) (hmem a.2) a.1 a.1.property
  choose v hv hscalar hsym hnorm hcost using hex
  let Q := SFLean.Full.W.ARM11.distinguishedSubmodule p.geometry (radius p) n
  let z : f.frequencies × I → Q := fun a =>
    ⟨v a, SFLean.Full.W.ARM24.distinguished_mem (hv a) (hsym a)⟩
  have hzunit (a : f.frequencies × I) : ‖(z a : Jet p.geometry (n+1)).1‖ = 1 :=
    (hnorm a).trans (hon.norm_eq_one a.2)
  have hzframe (x : Scalar p.geometry (n+1)) :
      (∑ a : f.frequencies × I, ‖inner ℂ x (z a : Jet p.geometry (n+1)).1‖ ^ 2) ≤
        Cframe * ‖x‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, z, hscalar]
    calc
      _ ≤ ∑ k : f.frequencies, ‖(f.insertion k).adjoint x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        simp_rw [← (f.insertion k).adjoint_inner_left, norm_inner_symm]
        exact hon.sum_inner_products_le _
      _ ≤ _ := by
        exact le_of_eq_of_le (Finset.sum_coe_sort f.frequencies
          (fun k : Point => ‖(f.insertion k).adjoint x‖ ^ 2)) (hbound x)
  have htrace := finite_bessel_heat_le Q
    (SFLean.Full.W.ARM11.distinguished_scalar_injective _ _ _) W hW z hzunit
    Cframe hC hzframe p.T hT
  have hpoint (a : f.frequencies × I) :
      ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T)) *
        ENNReal.ofReal (Real.exp (-fieldEnergy W (u a.2)/p.T)) ≤
      ENNReal.ofReal (Real.exp (-fieldEnergy W (z a : Jet p.geometry (n+1))/p.T)) := by
    have hcost' : fieldEnergy W (v a) ≤ fieldEnergy W (u a.2) + (Cins*p.alpha+1) := by
      simpa only [hon.norm_eq_one a.2, one_pow, mul_one] using hcost a
    calc
      _ = ENNReal.ofReal (Real.exp (-(fieldEnergy W (u a.2) + (Cins*p.alpha+1))/p.T)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg hcost') hT.le))
  calc
    _ = ∑ a : f.frequencies × I,
        ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T)) *
          ENNReal.ofReal (Real.exp (-fieldEnergy W (u a.2)/p.T)) := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, mul_assoc]
      simp [mul_left_comm]
    _ ≤ ∑ a : f.frequencies × I,
        ENNReal.ofReal (Real.exp (-fieldEnergy W (z a : Jet p.geometry (n+1))/p.T)) :=
      Finset.sum_le_sum (fun a _ => hpoint a)
    _ ≤ _ := by
      have hQ : (Q : Set (Jet p.geometry (n+1))) =
          distinguishedDomain p.geometry (radius p) n := rfl
      rw [hQ] at htrace
      simpa [distinguishedPartition] using htrace

theorem insertion_trace_family (p : Parameters) (hT : 0 < p.T) (n : ℕ)
    (W : Point → ℝ) (hW : boundedField W)
    (f : FrameData p.geometry (n+1)) (Cins Cframe : ℝ) (hC : 0 ≤ Cframe)
    (hbound : FrameBoundStatement p (n+1) f Cframe)
    (henergy : FrameEnergyStatement p (n+1) f Cins)
    {I : Type*} (u : I → Jet p.geometry n)
    (hmem : ∀ i, u i ∈ formDomain p.geometry (radius p) n univ true)
    (hon : Orthonormal ℂ (fun i => (u i).1)) :
    ENNReal.ofReal (f.frequencies.card : ℝ) *
      ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T)) *
        (∑' i, ENNReal.ofReal (Real.exp (-fieldEnergy W (u i)/p.T))) ≤
      ENNReal.ofReal Cframe * distinguishedPartition p (n+1) W := by
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_of_sum_le' zero_le
  intro F
  have h := finite_insertion_trace p hT n W hW f Cins Cframe hC hbound henergy
    (fun i : F => u i.val) (fun i => hmem i.val)
    (hon.comp Subtype.val Subtype.val_injective)
  rw [Finset.sum_coe_sort F (fun i =>
    ENNReal.ofReal (Real.exp (-fieldEnergy W (u i)/p.T))), Finset.mul_sum] at h
  exact h

end SFLean.Full.W.DEDUP11
