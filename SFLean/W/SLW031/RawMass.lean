module

public import SFLean.Full.Slabs.LawNodes
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH024.Geometry

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW031
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem kernelMass_eq (G : Gas N X) (s : Duration) (c : Config N X × Config N X) :
    kernelMass G s c = (N.factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm (Fin N), G.bridge s c.1 (fun i => c.2 (π i)) G.survival := by
  unfold kernelMass rawSlab
  rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [Measure.map_apply (show Measurable (fun x : SlabPath N X =>
      ((⟨π, π.bijective⟩ : PermCode N), x)) from
      measurable_const.prodMk measurable_id) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

theorem measurable_kernelMass (G : Gas N X) (hs : MeasurableSet G.survival)
    (s : Duration) (hb : Measurable (fun c : Config N X × Config N X =>
      G.bridge s c.1 c.2)) : Measurable (kernelMass G s) := by
  change Measurable (fun c : Config N X × Config N X => kernelMass G s c)
  simp_rw [kernelMass_eq]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  have hp : Measurable (fun c : Config N X × Config N X =>
      (c.1, fun i => c.2 (π i))) := by fun_prop
  exact (Measure.measurable_coe hs).comp (hb.comp hp)

theorem measurable_cutDensity (G : Gas N X) (β δ : Duration)
    (hm : ∀ s : Duration, Measurable (kernelMass G s)) :
    Measurable (cutDensity G β δ) := by
  unfold cutDensity
  apply Measurable.const_mul
  apply Finset.measurable_prod
  intro j _
  exact (hm _).comp ((measurable_pi_apply j).prodMk
    (measurable_pi_apply (nextIndex j)))

theorem torus_kernelMass (N : ℕ) (L : Length) (a : ℝ) (s : Duration)
    (c : Configuration N L × Configuration N L) :
    kernelMass (torusGas N L a) s c = symmetrizedKernel N L a s c.1 c.2 := by
  rw [kernelMass_eq]
  rfl

theorem measurable_physical_kernelMass : Physical fun _ _ _ _ G =>
    ∀ s : Duration, Measurable (kernelMass G s) := by
  constructor
  · intro N L a _ s
    rw [show kernelMass (torusGas N L a) s =
      (fun c => symmetrizedKernel N L a s c.1 c.2) from funext (torus_kernelMass N L a s)]
    exact SFLean.Full.W.PATH024.measurable_symmetrizedKernel
      SFLean.Full.W.PATH024.measurable_euclideanBridge
      SFLean.Full.W.PATH013.DomainMeasurableStatement_holds N L a s
  · intro N L a Ω x₀ hs s
    exact measurable_kernelMass (containerGas N L a Ω x₀)
      (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hs.2.2.1).2.measurableSet
      s (SFLean.Full.W.PATH024.measurable_euclideanBridge N s)

theorem measurable_physical_cutDensity : Physical fun _ _ _ _ G =>
    ∀ β δ : Duration, Measurable (cutDensity G β δ) := by
  constructor
  · intro N L a hs β δ
    exact measurable_cutDensity _ β δ (measurable_physical_kernelMass.1 N L a hs)
  · intro N L a Ω x₀ hs β δ
    exact measurable_cutDensity _ β δ (measurable_physical_kernelMass.2 N L a Ω x₀ hs)

end SFLean.Full.W.SLW031
