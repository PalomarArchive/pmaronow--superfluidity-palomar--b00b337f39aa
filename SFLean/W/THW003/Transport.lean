module

public import SFLean.Full.Thermal.Energy.Geometry
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.THW003

open SFLean.Full.Thermal.Energy

def quotientLaw (j : ℕ) (L : OAI.HardSphere.Length) :
    Measure (OAI.HardSphere.Configuration j L) := MeasureSpace.volume

theorem project_preserving (j : ℕ) (L : OAI.HardSphere.Length) :
    MeasurePreserving (OAI.HardSphere.project j L) (configLaw (.torus L) j)
      (quotientLaw j L) := by
  exact measurePreserving_pi (fun _ : Fin j => pointLaw (.torus L))
    (fun _ : Fin j => (MeasureSpace.volume : Measure (OAI.HardSphere.Torus L)))
    (f := fun _ X c => (X c : AddCircle L.val)) (fun _ =>
      measurePreserving_pi (fun _ : Fin 3 => realLaw.restrict (Ico 0 L.val))
        (fun _ : Fin 3 => (MeasureSpace.volume : Measure (AddCircle L.val)))
        (f := fun _ x => (x : AddCircle L.val)) (fun _ => by
          change MeasurePreserving (fun x : ℝ => (x : AddCircle L.val))
            ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val)) _
          rw [restrict_Ico_eq_restrict_Ioc]
          simpa only [zero_add] using AddCircle.measurePreserving_mk L.val 0))

theorem representative_project_ae (j : ℕ) (L : OAI.HardSphere.Length) :
    OAI.HardSphere.representative j L ∘ OAI.HardSphere.project j L
      =ᵐ[configLaw (.torus L) j] id := by
  have hcell : ∀ᵐ X ∂configLaw (.torus L) j, ∀ i c, X i c ∈ Ico 0 L.val := by
    change ∀ᵐ X ∂Measure.pi (fun _ : Fin j => Measure.pi
      (fun _ : Fin 3 => (MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val))), _
    apply ae_all_iff.mpr
    intro i
    refine (Measure.quasiMeasurePreserving_eval (fun _ : Fin j => Measure.pi
      (fun _ : Fin 3 => (MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val))) i).ae
      (p := fun x => ∀ c, x c ∈ Ico 0 L.val) ?_
    apply ae_all_iff.mpr
    intro c
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin 3 => (MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val)) c).ae
      (p := fun x => x ∈ Ico 0 L.val) (ae_restrict_mem measurableSet_Ico)
  filter_upwards [hcell] with X hX
  funext i c
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (by simpa using hX i c))

theorem representative_measurable (j : ℕ) (L : OAI.HardSphere.Length) :
    Measurable (OAI.HardSphere.representative j L) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro c
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco L.val 0).measurable.comp
    ((measurable_pi_apply c).comp (measurable_pi_apply i)))

theorem representative_preserving (j : ℕ) (L : OAI.HardSphere.Length) :
    MeasurePreserving (OAI.HardSphere.representative j L) (quotientLaw j L)
      (configLaw (.torus L) j) := by
  refine ⟨representative_measurable j L, ?_⟩
  rw [← (project_preserving j L).map_eq,
    Measure.map_map (representative_measurable j L) (project_preserving j L).measurable,
    Measure.map_congr (representative_project_ae j L), Measure.map_id]

theorem scalar_roundtrip_cell (j : ℕ) (L : OAI.HardSphere.Length)
    (f : Scalar (.torus L) j) :
    Lp.compMeasurePreserving (OAI.HardSphere.project j L) (project_preserving j L)
      (Lp.compMeasurePreserving (OAI.HardSphere.representative j L)
        (representative_preserving j L) f) = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving _ (representative_preserving j L) f) (project_preserving j L),
    (project_preserving j L).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (representative_preserving j L)),
    representative_project_ae j L] with X h₁ h₂ h₃
  exact h₁.trans (h₂.trans (congrArg f h₃))

theorem scalar_roundtrip_quotient (j : ℕ) (L : OAI.HardSphere.Length)
    (f : OAI.HardSphere.ScalarL2 j L) :
    Lp.compMeasurePreserving (OAI.HardSphere.representative j L) (representative_preserving j L)
      (Lp.compMeasurePreserving (OAI.HardSphere.project j L) (project_preserving j L) f) = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving _ (project_preserving j L) f) (representative_preserving j L),
    (representative_preserving j L).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (project_preserving j L))] with X h₁ h₂
  exact h₁.trans (h₂.trans (congrArg f (OAI.HardSphere.project_representative j L X)))

def scalarTransport (j : ℕ) (L : OAI.HardSphere.Length) :
    Scalar (.torus L) j ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 j L :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ (OAI.HardSphere.representative j L)
      (representative_preserving j L))
    (Lp.compMeasurePreservingₗ ℂ (OAI.HardSphere.project j L) (project_preserving j L))
    (LinearMap.ext (scalar_roundtrip_quotient j L))
    (LinearMap.ext (scalar_roundtrip_cell j L))

def jetTransport (j : ℕ) (L : OAI.HardSphere.Length) :
    Jet (.torus L) j ≃L[ℂ] OAI.HardSphere.Jet j L :=
  (scalarTransport j L).toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.piCongrRight fun _ : Direction j =>
      (scalarTransport j L).toContinuousLinearEquiv)

theorem jetTransport_scalar (j : ℕ) (L : OAI.HardSphere.Length)
    (u : Jet (.torus L) j) : (jetTransport j L u).1 = scalarTransport j L u.1 := rfl

theorem jetTransport_energy (j : ℕ) (L : OAI.HardSphere.Length)
    (u : Jet (.torus L) j) : OAI.HardSphere.energy (jetTransport j L u) = kinetic u := by
  change (∑ p : Direction j, ‖scalarTransport j L (u.2 p)‖ ^ 2) = _
  simp only [LinearIsometryEquiv.norm_map, kinetic]

end SFLean.Full.W.THW003
