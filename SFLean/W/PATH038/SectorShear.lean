module

public import SFLean.Full.Winding.ShearNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.PATH038
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem continuous_projectedPath (N : ℕ) (L : Length) :
    Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time =>
    projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

theorem continuous_shearEuclidean (N : ℕ) (v : R3) :
    Continuous (shearEuclidean N v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time =>
    fun i => p.1 p.2 i - p.2.val • v)
  fun_prop

theorem projectedPath_shear (N : ℕ) (L : Length) (v : R3)
    (x : ContainerPath N) :
    projectedPath N L (shearEuclidean N v x) =
      shearTorus N L v (projectedPath N L x) := by
  ext u i c
  change ((x u i c - u.val * v c : ℝ) : AddCircle L.val) =
    (x u i c : AddCircle L.val) - ((u.val * v c : ℝ) : AddCircle L.val)
  simp

theorem sector_displacement_sum (N : ℕ) (L : Length) (π : Equiv.Perm (Fin N))
    (X : Start N) (k : Sector N) :
    (∑ i, (liftedEndpoint N L (fun j => X (π j)) k i - X i)) =
      L.val • ∑ i, integerVector (k i) := by
  simp only [liftedEndpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp, add_sub_cancel_left, Finset.smul_sum]

theorem shear_preimage_survives (hsurvival : ShearSurvivalStatement)
    (N : ℕ) (L : Length) (a : ℝ) (v : R3) :
    (shearEuclidean N v) ⁻¹' ((projectedPath N L) ⁻¹' survives N L a) =
      (projectedPath N L) ⁻¹' survives N L a := by
  ext x
  change projectedPath N L (shearEuclidean N v x) ∈ survives N L a ↔
    projectedPath N L x ∈ survives N L a
  rw [projectedPath_shear]
  exact hsurvival N L a v (projectedPath N L x)

theorem sector_shearWeight (N : ℕ) (L : Length) (π : Equiv.Perm (Fin N))
    (X : Start N) (k : Sector N) (t : R3) :
    shearWeight N L X (liftedEndpoint N L (fun i => X (π i)) k) t =
      ENNReal.ofReal (Real.exp (inner ℝ t (∑ i, integerVector (k i)))) := by
  unfold shearWeight
  congr 2
  rw [← Finset.sum_div, ← inner_sum, sector_displacement_sum, real_inner_smul_right]
  exact mul_div_cancel_left₀ _ L.property.ne'

theorem SectorShearStatement_holds : SFLean.Full.Winding.SectorShearStatement := by
  intro _ _ _ _ hnormalized hsquare hweighted hsurvival hdomain N L a β π X k t
  have hproject := (continuous_projectedPath N L).measurable
  have hshear := (continuous_shearEuclidean N (shearVector L β t)).measurable
  have hsurv : MeasurableSet (survives N L a) := (hdomain.1 N L a).2.measurableSet
  have hpre := hsurv.preimage hproject
  have hmass := congrArg
    (fun μ : Measure (ContainerPath N) => μ ((projectedPath N L) ⁻¹' survives N L a))
    (hweighted hnormalized hsquare N L β X
      (liftedEndpoint N L (fun i => X (π i)) k) t)
  rw [Measure.map_apply hshear hpre, shear_preimage_survives hsurvival] at hmass
  simpa only [Measure.smul_apply, smul_eq_mul, sector_shearWeight,
    lintegral_const, Measure.restrict_apply_univ, Measure.map_apply hproject hsurv] using hmass

end SFLean.Full.W.PATH038
