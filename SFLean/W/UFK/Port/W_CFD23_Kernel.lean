module

public import SFLean.W.CFD23.Kernel
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CFD23


open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib
open SFLean.Full.Contrib.CFD23

/-- H-FK applies on the literal flattened labelled configuration domain. -/
theorem P_W_CFD23_coordinateKernel_energy (h : SFLean.Full.Contrib.UFK.BasisStatement)
    (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) :
    ∃ M : ℝ, 0 ≤ M ∧ BHYP.KernelEnergyStatement
      (BHYP.euclideanLaw (Direction j))
      (BHYP.euclideanFormDomain (Direction j) (coordinateDomain q r j))
      (BHYP.scalarForm (BHYP.euclideanLaw (Direction j)) (fun _ => 1) (coordinateField j W))
      (BHYP.euclideanKernel (Direction j) (fun _ => 1)
        (coordinateDomain q r j) (coordinateField j W)) M := by
  obtain ⟨M, hM0, hM⟩ := hW.2
  refine ⟨(j : ℝ)*M, mul_nonneg (Nat.cast_nonneg _) hM0, ?_⟩
  exact h.1 j (fun _ => 1) (rates13_unit j)
    (coordinateDomain q r j) (coordinateDomain_open q hp r j) (coordinate_bounded q hp r j)
    (coordinateField j W) (coordinateField_measurable j W hW)
    ((j : ℝ)*M) (mul_nonneg (Nat.cast_nonneg _) hM0) (coordinateField_bound j W M hM)

end SFLean.Full.W.UFK
