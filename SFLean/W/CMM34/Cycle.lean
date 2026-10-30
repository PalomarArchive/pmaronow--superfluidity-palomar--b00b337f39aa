module

public import SFLean.W.CMM34.Composition
public import SFLean.W.AMM34.Connected
public import SFLean.Full.Contrib.CMM.TraceLeaves

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Equiv.Perm
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM34
open SFLean.Full.Defs.Paths (R3 Duration)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib
open SFLean.Full.W.AMM34

attribute [local irreducible] SFLean.Full.Defs.Paths.euclideanBridge auxiliaryKernel

theorem permutation_auxiliary_integral (q : Parameters) (hq : 0 < beta q)
    (A : Finset Site) (n J : ℕ) (π : Equiv.Perm (Fin J)) :
    (∫⁻ X, ∏ i, auxiliaryKernel q.geometry A n (3*beta q) (X i) (X (π i))
      ∂positionLaw q.geometry J) = AMM.cycleProduct q A n J π := by
  let μ := AMM34.singlePosition q.geometry
  have : SigmaFinite μ := singlePosition_sigmaFinite q.geometry
  let u : Duration := ⟨beta q, hq⟩
  let K : Duration → R3 × R3 → ℝ≥0∞ := fun d p =>
    auxiliaryKernel q.geometry A n (3*d.val) p.1 p.2
  have hK (d : Duration) : Measurable (K d) :=
    measurable_auxiliaryKernel q.geometry A n (3*d.val)
  have hcomp (d e : Duration) (x y : R3) :
      (∫⁻ z, K d (x, z) * K e (z, y) ∂μ) =
        K (SFLean.Full.Defs.Paths.addDuration d e) (x, y) := by
    have h := auxiliary_composition q.geometry A n
      ⟨3*d.val, mul_pos (by norm_num) d.property⟩
      ⟨3*e.val, mul_pos (by norm_num) e.property⟩ x y
    dsimp only [K, μ, SFLean.Full.Defs.Paths.addDuration]
    simpa only [mul_add] using h
  have hc (c : π.cycleFactorsFinset) :
      (∫⁻ w, supportProduct c.val (fun x y => K u (x, y)) w
        ∂Measure.pi (fun _ => μ)) = AMM.auxiliaryTrace q A n (c.val.support.card*beta q) := by
    rw [auxiliaryTrace_diagonal]
    exact support_cycle_integral μ K hK hcomp c.val
      (mem_cycleFactorsFinset_iff.mp c.property).1 u
  rw [positionLaw_pi]
  change (∫⁻ X, ∏ i, K u (X i, X (π i)) ∂Measure.pi (fun _ : Fin J => μ)) = _
  rw [permutation_integral_cycles μ π (fun x y => K u (x, y)) (hK u)]
  change (∫⁻ x, auxiliaryKernel q.geometry A n (3*beta q) x x ∂μ) ^
    (Fintype.card (Fin J)-π.support.card) * _ = _
  rw [← auxiliaryTrace_diagonal q A n (beta q)]
  simp only [AMM.cycleProduct, Fintype.card_fin]
  congr 1
  simp_rw [hc]
  convert! (Finset.prod_coe_sort π.cycleFactorsFinset
    (fun c : Equiv.Perm (Fin J) => AMM.auxiliaryTrace q A n (c.support.card*beta q))) using 1

theorem CanonicalCycleStatement_holds : SFLean.Full.Contrib.CMM.CanonicalCycleStatement := by
  intro a ha n J
  have hT : 0 < a.q.T := ha.2.1.2.2.2.2.2.1
  have hbeta : 0 < beta a.q := inv_pos.mpr hT
  unfold idealCanonical
  simp_rw [auxiliaryFieldKernel_zero]
  rw [show -beta a.q*(gap a.constants a.q n/2)*(J:ℝ) =
    -beta a.q*gap a.constants a.q n/2*(J:ℝ) by ring]
  congr 1
  rw [lintegral_finsetSum]
  · exact Finset.sum_congr rfl
      (fun π _ => permutation_auxiliary_integral a.q hbeta a.sites n J π)
  · intro π _
    apply Finset.measurable_prod
    intro i _
    exact (measurable_auxiliaryKernel a.q.geometry a.sites n (3*beta a.q)).comp
      (f := fun X : SFLean.Full.Defs.Paths.Start J => (X i, X (π i)))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply (π i)))

end SFLean.Full.W.CMM34
