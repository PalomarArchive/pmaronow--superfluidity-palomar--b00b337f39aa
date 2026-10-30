module

public import SFLean.W.F2SAN006.Weight
public import SFLean.W.SLW031.Container
public import SFLean.W.SLW039.KernelSymmetry

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.F2SAN006
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

def unitLength : Length := ⟨1, zero_lt_one⟩

theorem survival_container (U : Set R3) (N : ℕ) (r : ℝ) :
    survival (.container U) N r = containerSurvives N unitLength r U := by
  simp only [survival, containerSurvives, SFLean.Full.Thermal.Slab.allowed,
    physicalRegion, distance, containerAllowed, dilatedContainer, unitLength, one_smul,
    image_id']

theorem survival_torus (L : Length) (N : ℕ) (r : ℝ) :
    survival (.torus L) N r = projectedPath N L ⁻¹' survives N L r := by
  ext x
  simp [survival, SFLean.Full.Thermal.Slab.allowed, physicalRegion,
    distance, survives, SFLean.Full.Defs.Paths.allowed, projectedPath,
    projectConfiguration]

theorem survival_open (g : Geometry) (N : ℕ) (r : ℝ)
    (hg : IsOpen (physicalRegion g)) : IsOpen (survival g N r) := by
  cases g with
  | container U =>
    rw [survival_container]
    exact (PATH013.DomainMeasurableStatement_holds.2 N unitLength r U hg).2
  | torus L =>
    rw [survival_torus]
    exact (PATH013.DomainMeasurableStatement_holds.1 N L r).2.preimage
      (PATH012.continuous_projectedPath N L)

theorem labelled_torus (L : Length) (N : ℕ) (r u : ℝ) (X Y : Start N) :
    labelledKernel (.torus L) N r u X Y =
      torusBridge N L (duration u) X Y (survives N L r) := by
  have hS := (PATH013.DomainMeasurableStatement_holds.1 N L r).2.measurableSet
  rw [labelledKernel, freeBridge, survival_torus, torusBridge,
    Measure.sum_apply _ (hS.preimage (PATH012.continuous_projectedPath N L).measurable),
    Measure.sum_apply _ hS]
  apply tsum_congr
  intro k
  exact (Measure.map_apply (PATH012.continuous_projectedPath N L).measurable
    (PATH013.DomainMeasurableStatement_holds.1 N L r).2.measurableSet).symm

theorem measurable_freeBridge (g : Geometry) (N : ℕ) (u : ℝ) :
    Measurable (fun p : Start N × Start N => freeBridge g N u p.1 p.2) := by
  cases g with
  | container U => exact PATH024.measurable_euclideanBridge N (duration u)
  | torus L =>
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp only [freeBridge, Measure.sum_apply _ hS]
    apply Measurable.tsum
    intro k
    have hp : Measurable (fun p : Start N × Start N =>
        (p.1, liftedEndpoint N L p.2 k)) := by unfold liftedEndpoint; fun_prop
    have hb := (PATH024.measurable_euclideanBridge N (duration u)).comp
      (f := fun p : Start N × Start N => (p.1, liftedEndpoint N L p.2 k)) hp
    exact (Measure.measurable_coe hS).comp
      (f := fun p : Start N × Start N =>
        euclideanBridge N (duration u) p.1 (liftedEndpoint N L p.2 k)) hb

theorem measurable_labelledKernel (g : Geometry) (N : ℕ) (r u : ℝ)
    (hg : IsOpen (physicalRegion g)) :
    Measurable (fun p : Start N × Start N => labelledKernel g N r u p.1 p.2) :=
  (Measure.measurable_coe (survival_open g N r hg).measurableSet).comp
    (f := fun p : Start N × Start N => freeBridge g N u p.1 p.2)
      (measurable_freeBridge g N u)

theorem measurable_symmetricKernel (g : Geometry) (N : ℕ) (r u : ℝ)
    (hg : IsOpen (physicalRegion g)) :
    Measurable (fun p : Start N × Start N => symmetricKernel g N r u p.1 p.2) := by
  unfold symmetricKernel
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  exact (measurable_labelledKernel g N r u hg).comp
    (f := fun p : Start N × Start N => (p.1, fun i => p.2 (π i))) (by fun_prop)

theorem labelled_symmetry (g : Geometry) (N : ℕ) (r u : ℝ)
    (hg : IsOpen (physicalRegion g)) (X Y : Start N) :
    labelledKernel g N r u X Y = labelledKernel g N r u Y X := by
  cases g with
  | torus L =>
    rw [labelled_torus, labelled_torus]
    exact PATH011.torusBridge_survives_reverse N L r (duration u) X Y
  | container U =>
    simp only [labelledKernel, freeBridge, survival_container]
    exact SLW039.euclideanBridge_survives_reverse N unitLength r U hg (duration u) X Y

theorem labelled_permute (g : Geometry) (N : ℕ) (r u : ℝ)
    (hg : IsOpen (physicalRegion g)) (X Y : Start N) (π : Equiv.Perm (Fin N)) :
    labelledKernel g N r u (fun i => X (π i)) (fun i => Y (π i)) =
      labelledKernel g N r u X Y := by
  cases g with
  | torus L =>
    rw [labelled_torus, labelled_torus]
    exact PATH011.torusBridge_survives_permute N L r (duration u) π X Y
  | container U =>
    simp only [labelledKernel, freeBridge, survival_container]
    exact SLW039.euclideanBridge_survives_permute N unitLength r U hg (duration u) X Y π

theorem symmetric_symmetry (g : Geometry) (N : ℕ) (r u : ℝ)
    (hg : IsOpen (physicalRegion g)) (X Y : Start N) :
    symmetricKernel g N r u X Y = symmetricKernel g N r u Y X := by
  unfold symmetricKernel
  congr 1
  refine Fintype.sum_equiv (Equiv.symmEquiv (Fin N) (Fin N)) _ _ ?_
  intro π
  rw [labelled_symmetry g N r u hg]
  change labelledKernel g N r u (fun i => Y (π i)) X =
    labelledKernel g N r u Y (fun i => X (π.symm i))
  simpa only [Equiv.apply_symm_apply] using
    (labelled_permute g N r u hg (fun i => Y (π i)) X π.symm).symm

theorem duration_add (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    duration (u+v) = addDuration (duration u) (duration v) := by
  apply Subtype.ext
  simp [duration, addDuration, hu, hv, add_pos hu hv]

theorem labelled_split (g : Geometry) (N : ℕ) (r u v : ℝ)
    (hg : IsOpen (physicalRegion g)) (hu : 0 < u) (hv : 0 < v) (X Z : Start N) :
    (∫⁻ Y, labelledKernel g N r u X Y * labelledKernel g N r v Y Z
      ∂positionLaw g N) = labelledKernel g N r (u+v) X Z := by
  cases g with
  | torus L =>
    simp_rw [labelled_torus]
    rw [duration_add u v hu hv]
    exact (PATH012.torus_killed_split_cube PATH024.measurable_euclideanBridge
      PATH018.euclidean_split PATH010.BridgeRepresentativeStatement_holds
      PATH013.DomainMeasurableStatement_holds N L r (duration u) (duration v) X Z).symm
  | container U =>
    simp only [labelledKernel, freeBridge, survival_container, positionLaw]
    rw [duration_add u v hu hv]
    exact (SLW031.container_killed_split_full N unitLength r U hg
      (duration u) (duration v) X Z).symm

theorem labelled_symmetric_split (g : Geometry) (N : ℕ) (r u v : ℝ)
    (hg : IsOpen (physicalRegion g)) (hu : 0 < u) (hv : 0 < v) (X Z : Start N) :
    (∫⁻ Y, labelledKernel g N r u X Y * symmetricKernel g N r v Y Z
      ∂positionLaw g N) = symmetricKernel g N r (u+v) X Z := by
  let c : ℝ≥0∞ := (N.factorial : ℝ≥0∞)⁻¹
  have hm (π : Equiv.Perm (Fin N)) : Measurable (fun Y : Start N =>
      labelledKernel g N r u X Y * labelledKernel g N r v Y (fun i => Z (π i))) :=
    (measurable_labelledKernel g N r u hg).of_uncurry_left.mul
      (measurable_labelledKernel g N r v hg).of_uncurry_right
  have he (Y : Start N) :
      labelledKernel g N r u X Y * symmetricKernel g N r v Y Z =
        c * ∑ π : Equiv.Perm (Fin N),
          labelledKernel g N r u X Y * labelledKernel g N r v Y (fun i => Z (π i)) := by
    simp only [symmetricKernel, Finset.mul_sum, c]
    ac_rfl
  simp_rw [he]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ => hm π),
    lintegral_finsetSum _ (fun π _ => hm π)]
  simp_rw [labelled_split g N r u v hg hu hv]
  rfl

theorem symmetric_split (g : Geometry) (N : ℕ) (r u v : ℝ)
    (hg : IsOpen (physicalRegion g)) (hu : 0 < u) (hv : 0 < v) (X Z : Start N) :
    (∫⁻ Y, symmetricKernel g N r u X Y * symmetricKernel g N r v Y Z
      ∂positionLaw g N) = symmetricKernel g N r (u+v) X Z := by
  let c : ℝ≥0∞ := (N.factorial : ℝ≥0∞)⁻¹
  have hm (π σ : Equiv.Perm (Fin N)) : Measurable (fun Y : Start N =>
      labelledKernel g N r u X (fun i => Y (π i)) *
        labelledKernel g N r v Y (fun i => Z (σ i))) := by
    have hp : Measurable (fun Y : Start N => (X, fun i => Y (π i))) := by fun_prop
    exact ((measurable_labelledKernel g N r u hg).comp
      (f := fun Y : Start N => (X, fun i => Y (π i))) hp).mul
      (measurable_labelledKernel g N r v hg).of_uncurry_right
  have hfirst (s : ℝ) (U V : Start N) (π : Equiv.Perm (Fin N)) :
      labelledKernel g N r s U (fun i => V (π i)) =
        labelledKernel g N r s (fun i => U (π.symm i)) V := by
    simpa only [Equiv.symm_apply_apply] using
      labelled_permute g N r s hg (fun i => U (π.symm i)) V π
  have he (Y : Start N) :
      symmetricKernel g N r u X Y * symmetricKernel g N r v Y Z =
        c * c * ∑ π : Equiv.Perm (Fin N), ∑ σ : Equiv.Perm (Fin N),
          labelledKernel g N r u X (fun i => Y (π i)) *
            labelledKernel g N r v Y (fun i => Z (σ i)) := by
    simp only [symmetricKernel, c]
    rw [mul_mul_mul_comm, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [he]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ =>
      Finset.measurable_sum _ fun σ _ => hm π σ),
    lintegral_finsetSum _ (fun π _ => Finset.measurable_sum _ fun σ _ => hm π σ)]
  simp_rw [lintegral_finsetSum _ (fun σ _ => hm _ σ)]
  have hi (π σ : Equiv.Perm (Fin N)) :
      (∫⁻ Y, labelledKernel g N r u X (fun i => Y (π i)) *
        labelledKernel g N r v Y (fun i => Z (σ i)) ∂positionLaw g N) =
          labelledKernel g N r (u+v) X (fun i => Z ((σ * π) i)) := by
    simp_rw [hfirst u X _ π]
    rw [labelled_split g N r u v hg hu hv]
    exact (hfirst (u+v) X (fun i => Z (σ i)) π).symm
  simp_rw [hi]
  have hs (π : Equiv.Perm (Fin N)) :
      (∑ σ : Equiv.Perm (Fin N), labelledKernel g N r (u+v) X (fun i => Z ((σ*π) i))) =
        ∑ σ : Equiv.Perm (Fin N), labelledKernel g N r (u+v) X (fun i => Z (σ i)) :=
    Equiv.sum_comp (Equiv.mulRight π)
      (fun σ => labelledKernel g N r (u+v) X (fun i => Z (σ i)))
  simp_rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
    Fintype.card_fin]
  rw [mul_assoc c c, ← mul_assoc c (N.factorial : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N) (by simp), one_mul]
  rfl

end SFLean.Full.W.F2SAN006
