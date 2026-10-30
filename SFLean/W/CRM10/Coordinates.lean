module

public import SFLean.W.CRM.FlatLaw
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CRM10
open SFLean.Full.Thermal.Energy

def uncurryLinear (j : ℕ) : Config j ≃ₗ[ℝ] (Direction j → ℝ) where
  toFun X p := X p.1 p.2
  invFun X i c := X (i, c)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flatEquiv (j : ℕ) : Config j ≃L[ℝ] Operators.Ambient j :=
  (uncurryLinear j).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Direction j => ℝ)).symm

theorem flatEquiv_apply (j : ℕ) (X : Config j) :
    flatEquiv j X = Contrib.CRM.flatten j X := rfl

theorem flat_preserving (U : Set Point) (j : ℕ) :
    MeasurePreserving (flatEquiv j) (configLaw (.container U) j)
      (Operators.ambientLaw j) := CRM.FlatLawStatement_holds U j

theorem unflat_preserving (U : Set Point) (j : ℕ) :
    MeasurePreserving (flatEquiv j).symm (Operators.ambientLaw j)
      (configLaw (.container U) j) :=
  (flat_preserving U j).symm (flatEquiv j).toHomeomorph.toMeasurableEquiv

def scalarEquiv (U : Set Point) (j : ℕ) :
    Scalar (.container U) j ≃ₗᵢ[ℂ] Operators.ContainerL2 j :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ _ (unflat_preserving U j))
    (Lp.compMeasurePreservingₗ ℂ _ (flat_preserving U j))
    (by
      apply LinearMap.ext
      intro f
      change Lp.compMeasurePreserving (flatEquiv j).symm (unflat_preserving U j)
        (Lp.compMeasurePreserving (flatEquiv j) (flat_preserving U j) f) = f
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving _ (flat_preserving U j) f) (unflat_preserving U j),
        (unflat_preserving U j).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving f (flat_preserving U j))] with X h₁ h₂
      exact h₁.trans (h₂.trans (congrArg f ((flatEquiv j).apply_symm_apply X))))
    (by
      apply LinearMap.ext
      intro f
      change Lp.compMeasurePreserving (flatEquiv j) (flat_preserving U j)
        (Lp.compMeasurePreserving (flatEquiv j).symm (unflat_preserving U j) f) = f
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving _ (unflat_preserving U j) f) (flat_preserving U j),
        (flat_preserving U j).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving f (unflat_preserving U j))] with X h₁ h₂
      exact h₁.trans (h₂.trans (congrArg f ((flatEquiv j).symm_apply_apply X))))

theorem scalarEquiv_toLp (U : Set Point) (j : ℕ) (f : Config j → ℂ)
    (hf : MemLp f 2 (configLaw (.container U) j)) :
    scalarEquiv U j (hf.toLp f) =
      (hf.comp_measurePreserving (unflat_preserving U j)).toLp
        (f ∘ (flatEquiv j).symm) := rfl

theorem distance_coordinates (U : Set Point) (x y : Point) :
    distance (.container U) x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  simp only [distance, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

theorem allowed_flat (U : Set Point) (r : ℝ) (j : ℕ) (X : Config j) :
    flatEquiv j X ∈ Operators.containerAllowed j (WithLp.ofLp ⁻¹' U) r ↔
      X ∈ allowed (.container U) r j univ := by
  simp only [Operators.containerAllowed, allowed, physicalRegion, mem_inter_iff,
    mem_univ, and_true, mem_ofPred_eq, ← distance_coordinates U]
  rfl

end SFLean.Full.W.CRM10
