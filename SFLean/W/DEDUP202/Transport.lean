module

public import SFLean.Full.Contrib.AMM.Dict
public import SFLean.Full.Challenge.V2.L2Correspondence
public import SFLean.W.AMM17.Symmetric
public import SFLean.W.MGX077.NamedLaws
public import SFLean.W.OPW009.Density

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.DEDUP202
open SFLean.Full.Defs.Paths

theorem project_preserving (N : ℕ) (L : Length) :
    MeasurePreserving (projectConfiguration N L) (startLaw N L)
      (SFLean.Full.Operators.torusLaw N L) :=
  ⟨(PATH024.continuous_projectConfiguration N L).measurable,
    MGX077.torusLebesgue_eq_torusLaw N L⟩

theorem representative_project_ae (N : ℕ) (L : Length) :
    representative N L ∘ projectConfiguration N L =ᵐ[startLaw N L] id := by
  have hm : MeasurableSet (fundamentalCube N L) := by
    unfold fundamentalCube
    exact AMM17.measurableSet_forall fun i => AMM17.measurableSet_forall fun c =>
      measurableSet_Ico.preimage (show Measurable (fun X : Start N => X i c) by fun_prop)
  filter_upwards [ae_restrict_mem hm] with X hX
  funext i
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  funext c
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (by simpa using hX i c))

theorem representative_preserving (N : ℕ) (L : Length) :
    MeasurePreserving (representative N L) (SFLean.Full.Operators.torusLaw N L)
      (startLaw N L) := by
  refine ⟨PATH024.measurable_representative N L, ?_⟩
  rw [← (project_preserving N L).map_eq,
    Measure.map_map (PATH024.measurable_representative N L)
      (project_preserving N L).measurable,
    Measure.map_congr (representative_project_ae N L), Measure.map_id]

def cellEquiv (N : ℕ) (L : Length) :
    Lp ℂ 2 (startLaw N L) ≃ₗᵢ[ℂ] SFLean.Full.Operators.TorusL2 N L := by
  refine LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ _ (representative_preserving N L))
    (Lp.compMeasurePreservingₗ ℂ _ (project_preserving N L)) ?_ ?_
  · apply LinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving _ (project_preserving N L) f)
        (representative_preserving N L),
      (representative_preserving N L).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f (project_preserving N L))] with X h₁ h₂
    exact h₁.trans (h₂.trans (congrArg f (PATH024.project_representative N L X)))
  · apply LinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving _ (representative_preserving N L) f)
        (project_preserving N L),
      (project_preserving N L).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f (representative_preserving N L)),
      representative_project_ae N L] with X h₁ h₂ h₃
    exact h₁.trans (h₂.trans (congrArg f h₃))

theorem cellEquiv_coe (N : ℕ) (L : Length) (f : Lp ℂ 2 (startLaw N L)) :
    cellEquiv N L f =ᵐ[SFLean.Full.Operators.torusLaw N L]
      fun X => f (representative N L X) :=
  Lp.coeFn_compMeasurePreserving f (representative_preserving N L)

theorem cellEquiv_project (N : ℕ) (L : Length) (f : Lp ℂ 2 (startLaw N L)) :
    (fun X => cellEquiv N L f (projectConfiguration N L X)) =ᵐ[startLaw N L] f := by
  filter_upwards [(project_preserving N L).quasiMeasurePreserving.ae_eq_comp
    (cellEquiv_coe N L f), representative_project_ae N L] with X hX hrep
  exact hX.trans (congrArg f hrep)

theorem allowed_project (N : ℕ) (L : Length) (r : ℝ) (X : Start N) :
    X ∈ SFLean.Full.Thermal.Slab.allowed (.torus L) N r ↔
      projectConfiguration N L X ∈ SFLean.Full.Operators.torusAllowed N L r := by
  simp [SFLean.Full.Thermal.Slab.allowed, SFLean.Full.Thermal.Slab.physicalRegion,
    SFLean.Full.Thermal.Slab.distance, SFLean.Full.Operators.torusAllowed,
    SFLean.Full.Operators.torusDistance, torusDistance, projectConfiguration]

theorem cellEquiv_physical (N : ℕ) (L : Length) (r : ℝ)
    (f : Lp ℂ 2 (startLaw N L)) :
    cellEquiv N L f ∈ SFLean.Full.Operators.torusPhysical N L r ↔
      (∀ᵐ X ∂startLaw N L, X ∉ SFLean.Full.Thermal.Slab.allowed (.torus L) N r →
        f X = 0) ∧
      ∀ π : Equiv.Perm (Fin N), ∀ᵐ X ∂startLaw N L,
        f (fun i => X (π i)) = f X := by
  have hp (π : Equiv.Perm (Fin N)) :
      MeasurePreserving (fun X : Start N => fun i => X (π i))
        (startLaw N L) (startLaw N L) :=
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
      have hs : MeasurableSet (fundamentalCube N L) :=
        AMM17.measurableSet_forall fun i => AMM17.measurableSet_forall fun c =>
          measurableSet_Ico.preimage (show Measurable (fun X : Start N => X i c) by fun_prop)
      have he : (fun X : Start N => fun i => X (π i)) ⁻¹' fundamentalCube N L =
          fundamentalCube N L := by
        ext X
        exact ⟨fun h i c => by simpa using h (π.symm i) c, fun h i c => h (π i) c⟩
      simpa only [he, startLaw] using hm.restrict_preimage hs
  constructor
  · rintro ⟨hs, hi⟩
    constructor
    · filter_upwards [(project_preserving N L).quasiMeasurePreserving.ae hs,
        cellEquiv_project N L f] with X hX hf hnot
      rw [← hf]
      exact hX (fun h => hnot ((allowed_project N L r X).mpr h))
    · intro π
      filter_upwards [(project_preserving N L).quasiMeasurePreserving.ae (hi π),
        cellEquiv_project N L f,
        (hp π).quasiMeasurePreserving.ae (cellEquiv_project N L f)] with X hi hf hfp
      exact hfp.symm.trans (hi.trans hf)
  · rintro ⟨hs, hi⟩
    constructor
    · filter_upwards [(representative_preserving N L).quasiMeasurePreserving.ae hs,
        cellEquiv_coe N L f] with X hX hf hnot
      rw [hf]
      apply hX
      intro h
      apply hnot
      simpa only [PATH024.project_representative] using
        (allowed_project N L r (representative N L X)).mp h
    · intro π
      filter_upwards [(representative_preserving N L).quasiMeasurePreserving.ae (hi π),
        cellEquiv_coe N L f,
        (OPW009.torusPermute_measurePreserving π).quasiMeasurePreserving.ae
          (cellEquiv_coe N L f)] with X hi hf hfp
      exact hfp.trans (hi.trans hf.symm)

end SFLean.Full.W.DEDUP202
