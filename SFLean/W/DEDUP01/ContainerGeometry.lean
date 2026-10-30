module

public import SFLean.Full.Operators.Fix.Reuse.OPW012.Bumps
public import SFLean.W.THW018.ContainerDensity
public import SFLean.W.THW007.Core

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP01
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

def configAmbient (j : ℕ) : Config j ≃L[ℝ] SFLean.Full.Operators.Ambient j where
  toFun X := WithLp.toLp 2 (fun p : Direction j => X p.1 p.2)
  invFun Z i c := Z (i, c)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def ambientRegion (U : Set Point) : Set SFLean.Full.Operators.R3 :=
  (fun x => x.ofLp) ⁻¹' U

theorem ambientRegion_open {U : Set Point} (hU : IsOpen U) : IsOpen (ambientRegion U) :=
  hU.preimage (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous

theorem configAmbient_allowed (U : Set Point) (r : ℝ) (j : ℕ) (X : Config j) :
    configAmbient j X ∈ SFLean.Full.Operators.containerAllowed j (ambientRegion U) r ↔
      X ∈ allowed (.container U) r j univ := by
  have hd (i k : Fin j) :
      dist (SFLean.Full.Operators.position (configAmbient j X) i)
        (SFLean.Full.Operators.position (configAmbient j X) k) =
        distance (.container U) (X i) (X k) := by
    simp only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
    rfl
  simp only [SFLean.Full.Operators.containerAllowed, mem_ofPred_eq, hd, allowed,
    physicalRegion, mem_inter_iff, mem_univ, and_true]
  rfl

theorem container_allowed_nonempty (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (hn : nonzeroSector (.container U) r j) :
    (SFLean.Full.Operators.containerAllowed j (ambientRegion U) r).Nonempty := by
  obtain ⟨u, hu, hnorm⟩ := hn
  have hs := (SFLean.Full.W.THW018.scalarCarrier_subset_physicalScalar
    (.container U) hg r j true (subset_closure ⟨u, hu, rfl⟩)).1
  by_contra h
  have hz : u.1 = 0 := by
    apply Lp.ext
    filter_upwards [hs, Lp.coeFn_zero ℂ 2 (configLaw (.container U) j)] with X hX h0
    rw [h0]
    apply hX
    intro hallowed
    apply h
    exact ⟨configAmbient j X, (configAmbient_allowed U r j X).mpr hallowed⟩
  simp [hz] at hnorm

end SFLean.Full.W.DEDUP01
