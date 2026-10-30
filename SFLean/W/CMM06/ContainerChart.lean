module

public import SFLean.W.CMM06.Base
public import SFLean.W.F2OP008.Transport
public import SFLean.W.OPW010.CarrierDensity
public import SFLean.Full.Challenge.V2.L2Correspondence
public import SFLean.W.AMM17.Symmetric
public import SFLean.W.MGX077.NamedLaws
public import SFLean.W.OPW009.Density

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.CMM06.Container
open SFLean.Full.Defs.Paths
open SFLean.Full.W.F2OP008 (assembleConfiguration)
open SFLean.Full.Fix2.OP (configurationStart)

theorem project_preserving (N : ℕ) :
    MeasurePreserving (assembleConfiguration (N := N)) (configurationLebesgue N)
      (SFLean.Full.Operators.ambientLaw N) := MGX077.startAmbient_preserving N

theorem representative_preserving (N : ℕ) :
    MeasurePreserving (@configurationStart N) (SFLean.Full.Operators.ambientLaw N)
      (configurationLebesgue N) := F2OP008.configurationStart_measurePreserving N

def cellEquiv (N : ℕ) :
    Lp ℂ 2 (configurationLebesgue N) ≃ₗᵢ[ℂ] SFLean.Full.Operators.ContainerL2 N := by
  refine LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ _ (representative_preserving N))
    (Lp.compMeasurePreservingₗ ℂ _ (project_preserving N)) ?_ ?_
  · apply LinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving _ (project_preserving N) f)
        (representative_preserving N),
      (representative_preserving N).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f (project_preserving N))] with X h₁ h₂
    exact h₁.trans (h₂.trans (congrArg f (F2OP008.assemble_configurationStart X)))
  · apply LinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving _ (representative_preserving N) f)
        (project_preserving N),
      (project_preserving N).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f (representative_preserving N)),
      Filter.Eventually.of_forall F2OP008.configurationStart_assemble] with X h₁ h₂ h₃
    exact h₁.trans (h₂.trans (congrArg f h₃))

theorem cellEquiv_coe (N : ℕ) (f : Lp ℂ 2 (configurationLebesgue N)) :
    cellEquiv N f =ᵐ[SFLean.Full.Operators.ambientLaw N]
      fun X => f (configurationStart (N := N) X) :=
  Lp.coeFn_compMeasurePreserving f (representative_preserving N)

theorem cellEquiv_project (N : ℕ) (f : Lp ℂ 2 (configurationLebesgue N)) :
    (fun X => cellEquiv N f (assembleConfiguration (N := N) X)) =ᵐ[configurationLebesgue N] f := by
  filter_upwards [(project_preserving N).quasiMeasurePreserving.ae_eq_comp
    (cellEquiv_coe N f), Filter.Eventually.of_forall F2OP008.configurationStart_assemble] with X hX hrep
  exact hX.trans (congrArg f hrep)

theorem allowed_project (N : ℕ) (U : Set R3) (r : ℝ) (X : Start N) :
    X ∈ SFLean.Full.Thermal.Slab.allowed (.container U) N r ↔
      assembleConfiguration X ∈ SFLean.Full.Operators.containerAllowed N U r := by
  simp only [SFLean.Full.Thermal.Slab.allowed, SFLean.Full.Thermal.Slab.physicalRegion,
    SFLean.Full.Thermal.Slab.distance, SFLean.Full.Operators.containerAllowed,
    SFLean.Full.Operators.position, assembleConfiguration, mem_setOf_eq, dist_eq_norm]

theorem cellEquiv_physical (N : ℕ) (U : Set R3) (r : ℝ)
    (f : Lp ℂ 2 (configurationLebesgue N)) :
    cellEquiv N f ∈ SFLean.Full.Operators.containerPhysical N U r ↔
      (∀ᵐ X ∂configurationLebesgue N, X ∉ SFLean.Full.Thermal.Slab.allowed (.container U) N r →
        f X = 0) ∧
      ∀ π : Equiv.Perm (Fin N), ∀ᵐ X ∂configurationLebesgue N,
        f (fun i => X (π i)) = f X := by
  have hp (π : Equiv.Perm (Fin N)) :
      MeasurePreserving (fun X : Start N => fun i => X (π i))
        (configurationLebesgue N) (configurationLebesgue N) :=
    by
      have heq : (MeasurableEquiv.piCongrLeft
          (fun _ : Fin N => R3) π.symm : _ → _) =
          (fun X => fun i => X (π i)) := by
        funext X i
        simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      have hm : MeasurePreserving (fun X : Start N => fun i => X (π i))
          (configurationLebesgue N) (configurationLebesgue N) := by
        simpa [configurationLebesgue, euclideanLebesgue, heq] using
          measurePreserving_piCongrLeft
            (fun _ : Fin N => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.addHaar) π.symm
      exact hm
  constructor
  · rintro ⟨hs, hi⟩
    constructor
    · filter_upwards [(project_preserving N).quasiMeasurePreserving.ae hs,
        cellEquiv_project N f] with X hX hf hnot
      rw [← hf]
      exact hX (fun h => hnot ((allowed_project N U r X).mpr h))
    · intro π
      filter_upwards [(project_preserving N).quasiMeasurePreserving.ae (hi π),
        cellEquiv_project N f,
        (hp π).quasiMeasurePreserving.ae (cellEquiv_project N f)] with X hi hf hfp
      exact hfp.symm.trans (hi.trans hf)
  · rintro ⟨hs, hi⟩
    constructor
    · filter_upwards [(representative_preserving N).quasiMeasurePreserving.ae hs,
        cellEquiv_coe N f] with X hX hf hnot
      rw [hf]
      apply hX
      intro h
      apply hnot
      simpa only [F2OP008.assemble_configurationStart] using
        (allowed_project N U r (configurationStart (N := N) X)).mp h
    · intro π
      filter_upwards [(representative_preserving N).quasiMeasurePreserving.ae (hi π),
        cellEquiv_coe N f,
        (OPW010.permutation_preserves π).quasiMeasurePreserving.ae
          (cellEquiv_coe N f)] with X hi hf hfp
      exact hfp.trans (hi.trans hf.symm)

end SFLean.Full.W.CMM06.Container
