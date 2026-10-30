module

public import SFLean.W.AMM34.Composition
public import SFLean.W.AMM34.Connected

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Equiv.Perm
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM34
open SFLean.Full.Defs.Paths (R3 Duration)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib

attribute [local irreducible] SFLean.Full.Defs.Paths.euclideanBridge auxiliaryKernel

theorem permutation_auxiliary_integral (h : AMM34.AuxiliarySemigroupStatement)
    (a : AMM.Application) (ha : a.Valid) (n J : ℕ) (π : Equiv.Perm (Fin J)) :
    (∫⁻ X, ∏ i, auxiliaryKernel (SUPT.native a.q).geometry (AMM.sites a.q a.A) n
      (3*beta (SUPT.native a.q)) (X i) (X (π i))
        ∂positionLaw (SUPT.native a.q).geometry J) =
      AMM.cycleProduct (SUPT.native a.q) (AMM.sites a.q a.A) n J π := by
  let q := SUPT.native a.q
  let A := AMM.sites a.q a.A
  let μ := AMM34.singlePosition q.geometry
  have : SigmaFinite μ := singlePosition_sigmaFinite q.geometry
  let u : Duration := ⟨beta q, inv_pos.mpr a.q.T.property⟩
  let K : Duration → R3 × R3 → ℝ≥0∞ := fun d p =>
    auxiliaryKernel q.geometry A n (3*d.val) p.1 p.2
  have hK (d : Duration) : Measurable (K d) :=
    measurable_auxiliaryKernel q.geometry A n (3*d.val)
  have hcomp (d e : Duration) (x y : R3) :
      (∫⁻ z, K d (x, z) * K e (z, y) ∂μ) =
        K (SFLean.Full.Defs.Paths.addDuration d e) (x, y) :=
    h a ha n d.val e.val d.property e.property x y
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

theorem CanonicalCycleStatement_of_semigroup (h : AMM34.AuxiliarySemigroupStatement) :
    AMM.CanonicalCycleStatement := by
  intro a ha n J
  unfold idealCanonical
  simp_rw [auxiliaryFieldKernel_zero]
  rw [show -beta (SUPT.native a.q)*(gap a.k (SUPT.native a.q) n/2)*(J:ℝ) =
    -beta (SUPT.native a.q)*gap a.k (SUPT.native a.q) n/2*(J:ℝ) by ring]
  congr 1
  rw [lintegral_finsetSum]
  · exact Finset.sum_congr rfl (fun π _ => permutation_auxiliary_integral h a ha n J π)
  · intro π _
    apply Finset.measurable_prod
    intro i _
    exact (measurable_auxiliaryKernel (SUPT.native a.q).geometry (AMM.sites a.q a.A) n
      (3*beta (SUPT.native a.q))).comp (f := fun X : SFLean.Full.Defs.Paths.Start J =>
        (X i, X (π i)))
        ((measurable_pi_apply i).prodMk (measurable_pi_apply (π i)))

theorem CanonicalCycleStatement_holds : SFLean.Full.Contrib.AMM.CanonicalCycleStatement :=
  CanonicalCycleStatement_of_semigroup AuxiliarySemigroupStatement_holds

end SFLean.Full.W.AMM34
