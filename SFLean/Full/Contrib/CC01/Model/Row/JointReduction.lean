module

public import SFLean.Full.Contrib.CC01.Model.Row.MixtureTransport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI

/-- A joint measure bound, with no conditional-kernel or refresh-family premise. -/
def JointIntensityStatement : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ side : Bool,
    let J := Concrete.rowIntensity (Concrete.F d).moves side
    IsFiniteMeasure J ∧ ENNReal.ofReal (lowerRowMass d.choices.t.val/2) • J ≤
      J.fst.compProd (boundedRowKernel d.duration)

theorem outer_finite_of_joint (h : JointIntensityStatement) : OuterFiniteStatement := by
  intro hLocal d hd side
  obtain ⟨hfin,_⟩ := h hLocal d hd side
  have hs := d.standing hd
  have hN : 0 < d.count := by
    have hn : 1 ≤ d.count := hs.2.2.1
    omega
  rw [Concrete.F, Concrete.bundle_ready d hd] at hfin ⊢
  have hout (b : Bool) (hb : IsFiniteMeasure (Concrete.rowIntensity
      (Concrete.readyBundle d hd).data.moves b)) :
      IsFiniteMeasure (Concrete.endpointRows hN (Concrete.readyBundle d hd).data.moves b
        (lowerRowMass d.choices.t.val)).outer := by
    letI := hb
    change IsFiniteMeasure (((Concrete.rowIntensity _ b).map Prod.fst).map
      (Concrete.endpointEnvironment d.count hN))
    infer_instance
  cases side <;> exact hout _ hfin

theorem endpoint_bounds_of_joint (h : JointIntensityStatement) : EndpointBoundsStatement := by
  intro hLocal d hd side
  obtain ⟨hfin,hle⟩ := h hLocal d hd side
  let J := Concrete.rowIntensity (Concrete.F d).moves side
  letI : IsFiniteMeasure J := hfin
  have hc : 0 < ENNReal.ofReal (lowerRowMass d.choices.t.val/2) :=
    ENNReal.ofReal_pos.mpr (half_pos (lowerRowMass_pos d.choices.t.property))
  have hb := bounds_of_scaled_joint_le d.duration _ hc ENNReal.ofReal_ne_top J hle
  have he : Concrete.endpointKernel J = J.condKernel := dite_eq_left hfin
  change ∀ᵐ z ∂J.fst, dist z.1 z.2 ≤ 40 ∧
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) • Concrete.endpointKernel J z ≤
      bridgeMeasure d.duration z.1 z.2
  rw [he]
  exact hb

theorem row_bounds_of_joint (h : JointIntensityStatement) : Concrete.RowBoundsStatement :=
  row_bounds_of_finite_and_endpoints (outer_finite_of_joint h) (endpoint_bounds_of_joint h)

end SFLean.Full.Contrib.CC01.Model.Row
