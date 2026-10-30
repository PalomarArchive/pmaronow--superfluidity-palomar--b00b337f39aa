module

public import SFLean.W.RESID407S.Smooth
public import SFLean.Full.Contrib.RESID407.Tensor
public import SFLean.W.DEDUP02.Comparison

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID407S
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID407

theorem ZeroLocalTensorCoreStatement_holds : ZeroLocalTensorCoreStatement := by
  intro g hg O hO hz n u hu
  obtain ⟨f, hf, hp, hc, hs, hb, hLp, hd, rfl⟩ := hu
  have hc : compactGuard g f := by cases g <;> exact hc
  let := THW079.configLaw_sigmaFinite g n
  let := THW079.configLaw_sigmaFinite g 1
  have hslice (X : Config n) : (rightJet f hf hp hc X).1 = 0 := by
    have hm : rightJet f hf hp hc X ∈ formDomain g 0 1 O true := by
      rw [← DEDUP02.oneParticle_formDomain_eq g (-1) O false]
      exact subset_closure (rightJet_mem f hf hp hc hs X)
    exact congrArg Prod.fst (hz _ hm)
  have hzero : ∀ᵐ Z ∂(configLaw g n).prod (configLaw g 1),
      f (Fin.append Z.1 Z.2) = 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hf.continuous.comp (Fin.continuous_append n 1)).measurable measurable_const)).mpr
    apply Filter.Eventually.of_forall
    intro X
    have he := (smooth_memLp
      (hf.comp (RESID323.contDiff_append_right n 1 X))
      (periodic_append_right hp X) (compact_append_right hc X)).coeFn_toLp
    change (rightJet f hf hp hc X).1 =ᵐ[configLaw g 1]
      (fun Y => f (Fin.append X Y)) at he
    rw [hslice] at he
    exact he.symm.trans (Lp.coeFn_zero ℂ 2 (configLaw g 1))
  apply Lp.ext
  have hz' := (THW079.splitConfig_preserving g n 1).quasiMeasurePreserving.ae hzero
  have heq : ∀ X : Config (n+1),
      Fin.append (THW079.splitConfig n 1 X).1 (THW079.splitConfig n 1 X).2 = X :=
    fun X => (Fin.appendHomeomorph (X := Point) n 1).apply_symm_apply X
  filter_upwards [hLp.coeFn_toLp, hz', Lp.coeFn_zero ℂ 2 (configLaw g (n+1))]
    with X hX hzX h0
  rw [hX, h0]
  change f X = 0
  simpa only [heq] using hzX

end SFLean.Full.W.RESID407S
