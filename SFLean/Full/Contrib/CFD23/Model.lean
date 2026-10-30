module

public import SFLean.Full.Contrib.CFD.Thermal
public import SFLean.W.ARM11.Domain
public import SFLean.W.DEDUP01.ContainerGeometry

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CFD23
open SFLean.Full.Thermal.Energy

def projectedForm (g : Geometry) (r : ℝ) (n : ℕ) : Bool →
    Submodule ℂ (Jet g (n+1))
  | true => SFLean.Full.W.THW005.domainSubmodule g r (n+1) univ true
  | false => SFLean.Full.W.ARM11.distinguishedSubmodule g r n

def projectedCarrier (g : Geometry) (r : ℝ) (n : ℕ) (b : Bool) :
    Submodule ℂ (Scalar g (n+1)) :=
  ((projectedForm g r n b).map
    (LinearMap.fst ℂ (Scalar g (n+1)) (Direction (n+1) → Scalar g (n+1)))).topologicalClosure

def projectedPartition (p : Parameters) (n : ℕ) : Bool → (Point → ℝ) → ℝ≥0∞
  | true => partition p (n+1)
  | false => distinguishedPartition p (n+1)

def projectedSpectrum (g : Geometry) (r : ℝ) (n : ℕ) (b : Bool)
    (W : Point → ℝ) (a : ℕ → ℝ) (v : ℕ → Jet g (n+1)) : Prop :=
  Monotone a ∧ Tendsto a atTop atTop ∧
  Orthonormal ℂ (fun k => (v k).1) ∧
  closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g (n+1))) =
    (projectedCarrier g r n b : Set (Scalar g (n+1))) ∧
  ∀ k, v k ∈ projectedForm g r n b ∧ ∀ u ∈ projectedForm g r n b,
    formPair W u (v k) = (a k : ℂ) * inner ℂ u.1 (v k).1

/-- The labelled exit-killed kernel occurring in the Euclidean clause of H-FK. -/
def containerFieldKernel (q : SUPC.Job) : HeatKernelData (CFD.energy q).geometry where
  labelled r j W t X Y :=
    if ht : 0 < t then
      (BHYP.euclideanKernel (Direction j) (fun _ => 1)
        ((SFLean.Full.W.DEDUP01.configAmbient j).symm ⁻¹'
          allowed (CFD.energy q).geometry r j univ)
        (fun Z => -particleSum W ((SFLean.Full.W.DEDUP01.configAmbient j).symm Z))
        ⟨t, ht⟩ (SFLean.Full.W.DEDUP01.configAmbient j X)
          (SFLean.Full.W.DEDUP01.configAmbient j Y)).re
    else 0

def projectedHalfKernel (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) : Bool → Config (n+1) → Config (n+1) → ℂ
  | true, X, Y => ((Nat.factorial (n+1) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (n+1)),
        h.labelled (radius p) (n+1) W (p.T⁻¹/2) X (fun i => Y (π i)) : ℝ)
  | false, X, Y => ((Nat.factorial n : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin n),
        h.labelled (radius p) (n+1) W (p.T⁻¹/2) X
          (fun i => Y (SFLean.Full.W.ARM.fixZero n π i)) : ℝ)

def projectedRow (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (b : Bool) (X : Config (n+1)) : Scalar p.geometry (n+1) :=
  if hLp : MemLp (projectedHalfKernel p h n W b X) 2 (configLaw p.geometry (n+1)) then
    hLp.toLp (projectedHalfKernel p h n W b X) else 0

def projectedDiagonal (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) : Bool → Config (n+1) → ℝ≥0∞
  | true, X => ENNReal.ofReal ((Nat.factorial (n+1) : ℝ)⁻¹) *
      ∑ π : Equiv.Perm (Fin (n+1)), ENNReal.ofReal
        (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (fun i => X (π i)))
  | false, X => ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) *
      ∑ π : Equiv.Perm (Fin n), ENNReal.ofReal
        (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X
          (fun i => X (SFLean.Full.W.ARM.fixZero n π i)))

end SFLean.Full.Contrib.CFD23
