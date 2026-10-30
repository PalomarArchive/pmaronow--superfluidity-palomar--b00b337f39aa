module

public import SFLean.W.LTX085.SlabHelpers
public import SFLean.Full.Torus.UpstreamContracts

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX085
open SFLean.Full.Defs.Paths SFLean.Full.Torus

attribute [local irreducible] torusBridge

theorem graph_rawSlab (p : SlabParams) (c : Cuts p) :
    (SFLean.Full.Slabs.rawSlab (SFLean.Full.Slabs.torusGas p.N (side p) (r p))
      (slabDuration p) c).map (Prod.mk c) =
        (p.N.factorial : ℝ≥0∞)⁻¹ • Measure.sum (fun π => labelledFiber p π c) := by
  rw [SFLean.Full.Slabs.rawSlab, Measure.map_smul _ measurable_prodMk_left.aemeasurable,
    Measure.map_sum measurable_prodMk_left.aemeasurable]
  congr 1
  apply congrArg Measure.sum
  funext π
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem complement_eq_rest (p : SlabParams) (ht : 2*p.t.val < p.β.val) :
    SFLean.Full.Slabs.complementDuration p.β (slabDuration p) = restDuration p := by
  simp only [SFLean.Full.Slabs.complementDuration, slabDuration, restDuration,
    ht, sub_pos.mpr ht, dite_true]

theorem SlabsLawAgreementStatement_holds : SFLean.Full.Torus.SlabsLawAgreementStatement := by
  intro p hs
  have ht : 2*p.t.val < p.β.val := hs.2.2.2.2.2.2.1
  have : SFinite (torusLebesgue p.N (side p)) := by
    unfold torusLebesgue startLaw configurationLebesgue euclideanLebesgue
    infer_instance
  have hsum : Measurable (fun c : Cuts p => Measure.sum (fun π => weightedFiber p π c)) :=
    SLW012.measurable_measure_sum _ (measurable_weightedFiber p)
  have hcut :
      (SFLean.Full.Slabs.cutMeasure (SFLean.Full.Slabs.torusGas p.N (side p) (r p))).prod
        (SFLean.Full.Slabs.cutMeasure (SFLean.Full.Slabs.torusGas p.N (side p) (r p))) =
      ((torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p))).restrict
        (allowed p.N (side p) (r p) ×ˢ allowed p.N (side p) (r p)) := by
    change ((torusLebesgue p.N (side p)).restrict (allowed p.N (side p) (r p))).prod
      ((torusLebesgue p.N (side p)).restrict (allowed p.N (side p) (r p))) = _
    exact Measure.prod_restrict _ _
  have hf (c : Cuts p) :
      SFLean.Full.Slabs.kernelMass (SFLean.Full.Slabs.torusGas p.N (side p) (r p))
        (SFLean.Full.Slabs.complementDuration p.β (slabDuration p)) (c.2,c.1) •
        (SFLean.Full.Slabs.rawSlab (SFLean.Full.Slabs.torusGas p.N (side p) (r p))
          (slabDuration p) c).map (Prod.mk c) =
      (p.N.factorial : ℝ≥0∞)⁻¹ • Measure.sum (fun π => weightedFiber p π c) := by
    rw [SLW041.torus_kernelMass_eq, complement_eq_rest p ht, graph_rawSlab, smul_comm]
    congr 1
    ext E hE
    simp only [weightedFiber, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hE,
      ENNReal.tsum_mul_left]
  unfold SFLean.Full.Slabs.oneSlabLaw
  simp_rw [hf]
  rw [← SLW012.smul_bind _ _ hsum, hcut]
  have hrestrict :
      (((torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p))).restrict
        (allowed p.N (side p) (r p) ×ˢ allowed p.N (side p) (r p))).bind
          (fun c => Measure.sum (fun π => weightedFiber p π c)) =
      ((torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p))).bind
          (fun c => Measure.sum (fun π => weightedFiber p π c)) := by
    symm
    apply SLW012.bind_restrict_input _ hsum
      ((SLW012.isOpen_allowed _ _ _).measurableSet.prod (SLW012.isOpen_allowed _ _ _).measurableSet)
    intro c hc
    simp only [weightedFiber_zero p _ c hc, Measure.sum_zero]
  rw [hrestrict, ← SLW012.sum_bind _ _ (measurable_weightedFiber p), smul_smul]
  change ((partition p.N (side p) (r p) p.β)⁻¹ * (p.N.factorial : ℝ≥0∞)⁻¹) •
    SFLean.Full.Torus.rawSlab p = ordinarySlab p
  have hfac : (p.N.factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero p.N
  rw [ordinarySlab, ENNReal.mul_inv (Or.inl hfac) (Or.inl (by simp)), mul_comm]

end SFLean.Full.W.LTX085
