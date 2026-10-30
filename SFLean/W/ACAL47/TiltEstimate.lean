module

public import SFLean.W.ACAL47.Calculus

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL47

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem shortage_tilt_gradient (p : Parameters) (A : Finset Site)
    (phi : Point → ℝ) (C lambda : ℝ)
    (hprofile : ShortageProfileStatement p A phi C) (hC : 0 ≤ C)
    (hlambda : lambda ∈ Icc (0 : ℝ) 1) (sigma : State p.geometry p.N)
    (hi : Integrable (particleSum phi) (positionLaw sigma))
    (hg : Integrable (gradientSq (fun X => -lambda*particleSum phi X))
      (positionLaw sigma)) :
    expect sigma (gradientSq (fun X => -lambda*particleSum phi X)) ≤
      C*expect sigma (particleSum phi) ∧
    expect sigma (fun X => -lambda*particleSum phi X) ≤ 0 := by
  have hnonneg (X : Config p.N) : 0 ≤ particleSum phi X :=
    Finset.sum_nonneg (fun i _ => (hprofile.2.1 (X i)).1)
  have hbase : ∀ᵐ X ∂positionLaw sigma,
      gradientSq (particleSum phi) X ≤ C*particleSum phi X :=
    (withDensity_absolutelyContinuous _ _).ae_le hprofile.2.2.2
  have hsquare : (-lambda)^2 ≤ 1 := by
    nlinarith [hlambda.1, hlambda.2]
  have hgrad : ∀ᵐ X ∂positionLaw sigma,
      gradientSq (fun Y => -lambda*particleSum phi Y) X ≤ C*particleSum phi X := by
    filter_upwards [hbase] with X hX
    rw [gradientSq_const_mul]
    calc
      (-lambda)^2*gradientSq (particleSum phi) X ≤
          (-lambda)^2*(C*particleSum phi X) :=
        mul_le_mul_of_nonneg_left hX (sq_nonneg _)
      _ ≤ C*particleSum phi X := by
        nlinarith [mul_nonneg hC (hnonneg X)]
  constructor
  · simpa only [expect, integral_const_mul] using integral_mono_ae hg (hi.const_mul C) hgrad
  · apply integral_nonpos
    intro X
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlambda.1) (hnonneg X)

theorem shortage_scalar_barrier (alpha T D n apenalty B a C m L : ℝ)
    (halpha : 0 < alpha) (hT : 0 ≤ T) (hD : 0 ≤ D) (hn : 0 ≤ n)
    (hB : 0 < B) (hC : 0 < C)
    (hbudget : a*(B*alpha+C+T) ≤ apenalty*alpha)
    (hguard : L ≤ a*D*n)
    (hpenalty : apenalty*alpha*D*n-B*alpha*m ≤ C*m+T*L) :
    a*D*n ≤ m := by
  have hcoeff : 0 < B*alpha+C := by positivity
  have hbudget' := mul_le_mul_of_nonneg_right hbudget (mul_nonneg hD hn)
  have hguard' := mul_le_mul_of_nonneg_left hguard hT
  apply (mul_le_mul_iff_right₀ hcoeff).mp
  nlinarith only [hbudget', hguard', hpenalty]

end SFLean.Full.W.ACAL47
