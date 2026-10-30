module

public import SFLean.W.CRM10.MinmaxTransport
public import SFLean.W.CRM10.SplitTrace
public import SFLean.W.CRM10.Vacuum
public import SFLean.W.BHYP.Container
public import SFLean.W.CC01.CDT.SpectralTrace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CRM10
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.CRM

theorem SymmetricTraceStatement_holds : SFLean.Full.Contrib.CRM.SymmetricTraceStatement := by
  intro _ hb hs hfk q hp _ _ j hne
  let U : Set Point := coordinates (Contrib.SUPC.region q)
  have hg : geometryValid (.container U) := hp.1
  have hr : 0 < radius (energyParameters q) := div_pos hp.2.2.1 hp.2.2.2.2
  rw [fullTrace_eq_diagonal hb hs (energyParameters q) U rfl hg hr hp.2.2.2.1 j]
  by_cases hj : j = 0
  · subst j
    rw [partition_vacuum, vacuum_diagonal]
  · rw [partition_transport (energyParameters q) U rfl hp.2.2.2.1 j hj]
    have hopen : IsOpen (WithLp.ofLp ⁻¹' U : Set Operators.R3) :=
      hg.1.1.preimage (PiLp.continuous_ofLp 2 _)
    have he : (WithLp.ofLp ⁻¹' U : Set Operators.R3) = WithLp.toLp 2 '' U := by
      ext x
      constructor
      · intro hx
        exact ⟨WithLp.ofLp x, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    have hbound : Bornology.IsBounded (WithLp.ofLp ⁻¹' U : Set Operators.R3) := by
      rw [he]
      let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
      exact E.toContinuousLinearMap.lipschitzWith.isBounded_image hg.1.2.1
    exact CC01.CDT.diagonalTrace_of_heatKernel
      (BHYP.ContainerHeatKernelStatementV2_holds hfk) j (Nat.pos_of_ne_zero hj)
      (WithLp.ofLp ⁻¹' U) (radius (energyParameters q)) q.T hopen hbound hr
      (containerAllowed_nonempty U _ j hg hne) 0 0

end SFLean.Full.W.CRM10
