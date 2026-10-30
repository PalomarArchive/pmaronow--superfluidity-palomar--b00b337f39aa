module

public import SFLean.W.AMM34.KernelLaws

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM34
open SFLean.Full.Defs.Paths (R3 Time Start Duration Length)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib

attribute [local irreducible] SFLean.Full.Defs.Paths.euclideanBridge

theorem fin_one_const (X : Start 1) : (fun _ : Fin 1 => X 0) = X := by
  funext i
  exact congrArg X (Subsingleton.elim _ _)

theorem torus_auxiliary_eq_tsum (L : Length) (A : Finset Site) (n : ℕ)
    (u : Duration) (X Y : Start 1) :
    auxiliaryKernel (.torus L) A n u.val (X 0) (Y 0) =
      ∑' k : SFLean.Full.Defs.Paths.Sector 1,
        SFLean.Full.Defs.Paths.euclideanBridge 1 u X
          (SFLean.Full.Defs.Paths.liftedEndpoint 1 L Y k)
          (regionSurvival (neighborhood (.torus L) A n)) := by
  have hB := (regionSurvival_open _
    (SFLean.Full.W.F2SAN005.neighborhood_open (.torus L) A n)).measurableSet
  unfold auxiliaryKernel freeBridge
  rw [duration_val]
  change (Measure.sum (fun k : SFLean.Full.Defs.Paths.Sector 1 =>
    SFLean.Full.Defs.Paths.euclideanBridge 1 u (fun _ => X 0)
      (SFLean.Full.Defs.Paths.liftedEndpoint 1 L (fun _ => Y 0) k)))
        (regionSurvival (neighborhood (.torus L) A n)) = _
  rw [fin_one_const, fin_one_const, Measure.sum_apply _ hB]

theorem torus_auxiliary_split_euclidean (L : Length) (A : Finset Site) (n : ℕ)
    (s t : Duration) (X Z : Start 1) :
    auxiliaryKernel (.torus L) A n (s.val+t.val) (X 0) (Z 0) =
      ∫⁻ Y, SFLean.Full.Defs.Paths.euclideanBridge 1 s X Y
          (regionSurvival (neighborhood (.torus L) A n)) *
        auxiliaryKernel (.torus L) A n t.val (Y 0) (Z 0)
        ∂SFLean.Full.Defs.Paths.configurationLebesgue 1 := by
  let O := neighborhood (.torus L) A n
  have hO := SFLean.Full.W.F2SAN005.neighborhood_open (.torus L) A n
  have hm (u : Duration) : Measurable (fun p : Start 1 × Start 1 =>
      SFLean.Full.Defs.Paths.euclideanBridge 1 u p.1 p.2 (regionSurvival O)) :=
    (Measure.measurable_coe (regionSurvival_open O hO).measurableSet).comp
      (SFLean.Full.W.PATH024.measurable_euclideanBridge 1 u)
  change auxiliaryKernel (.torus L) A n
    (SFLean.Full.Defs.Paths.addDuration s t).val (X 0) (Z 0) = _
  rw [torus_auxiliary_eq_tsum L A n (SFLean.Full.Defs.Paths.addDuration s t)]
  have he (k : SFLean.Full.Defs.Paths.Sector 1) :
      SFLean.Full.Defs.Paths.euclideanBridge 1 (SFLean.Full.Defs.Paths.addDuration s t)
        X (SFLean.Full.Defs.Paths.liftedEndpoint 1 L Z k) (regionSurvival O) =
      ∫⁻ Y, SFLean.Full.Defs.Paths.euclideanBridge 1 s X Y (regionSurvival O) *
        SFLean.Full.Defs.Paths.euclideanBridge 1 t Y
          (SFLean.Full.Defs.Paths.liftedEndpoint 1 L Z k) (regionSurvival O)
            ∂SFLean.Full.Defs.Paths.configurationLebesgue 1 :=
    (region_euclidean_split O hO s t X
      (SFLean.Full.Defs.Paths.liftedEndpoint 1 L Z k)).symm
  change (∑' k : SFLean.Full.Defs.Paths.Sector 1,
    SFLean.Full.Defs.Paths.euclideanBridge 1 (SFLean.Full.Defs.Paths.addDuration s t)
      X (SFLean.Full.Defs.Paths.liftedEndpoint 1 L Z k) (regionSurvival O)) = _
  simp_rw [he]
  rw [← lintegral_tsum]
  · apply lintegral_congr
    intro Y
    rw [torus_auxiliary_eq_tsum, ENNReal.tsum_mul_left]
  · intro k
    exact (((hm s).comp (f := fun Y : Start 1 => (X, Y)) (by fun_prop)).mul
      ((hm t).comp (f := fun Y : Start 1 =>
        (Y, SFLean.Full.Defs.Paths.liftedEndpoint 1 L Z k)) (by fun_prop))).aemeasurable

theorem torus_auxiliary_composition (L : Length) (A : Finset Site) (n : ℕ)
    (s t : Duration) (x z : R3) :
    (∫⁻ y, auxiliaryKernel (.torus L) A n s.val x y *
      auxiliaryKernel (.torus L) A n t.val y z ∂AMM34.singlePosition (.torus L)) =
      auxiliaryKernel (.torus L) A n (s.val+t.val) x z := by
  let X : Start 1 := fun _ => x
  let Z : Start 1 := fun _ => z
  let O := neighborhood (.torus L) A n
  have hm : Measurable (fun Y : Start 1 =>
      SFLean.Full.Defs.Paths.euclideanBridge 1 s X Y (regionSurvival O)) := by
    have hh := (Measure.measurable_coe (regionSurvival_open O
      (SFLean.Full.W.F2SAN005.neighborhood_open (.torus L) A n)).measurableSet).comp
      (SFLean.Full.W.PATH024.measurable_euclideanBridge 1 s)
    exact hh.comp (f := fun Y : Start 1 => (X, Y)) (by fun_prop)
  have ht : Measurable (fun Y : Start 1 =>
      auxiliaryKernel (.torus L) A n t.val (Y 0) z) :=
    (measurable_auxiliaryKernel (.torus L) A n t.val).comp
      (f := fun Y : Start 1 => (Y 0, z)) (by fun_prop)
  have hp (Y : Start 1) (k : SFLean.Full.Defs.Paths.Sector 1) :
      auxiliaryKernel (.torus L) A n t.val
        (SFLean.Full.Defs.Paths.liftedEndpoint 1 L Y k 0) z =
      auxiliaryKernel (.torus L) A n t.val (Y 0) z :=
    auxiliaryKernel_torus_periodic L A n t Y Z k
  symm
  rw [torus_auxiliary_split_euclidean L A n s t X Z]
  change (∫⁻ Y, SFLean.Full.Defs.Paths.euclideanBridge 1 s X Y (regionSurvival O) *
    auxiliaryKernel (.torus L) A n t.val (Y 0) z
      ∂SFLean.Full.Defs.Paths.configurationLebesgue 1) = _
  rw [SFLean.Full.W.PATH012.lintegral_configuration_tiling 1 L
    (fun Y : Start 1 => SFLean.Full.Defs.Paths.euclideanBridge 1 s X Y (regionSurvival O) *
      auxiliaryKernel (.torus L) A n t.val (Y 0) z) (hm.mul ht)]
  simp_rw [hp]
  rw [← lintegral_tsum]
  · calc
      _ = ∫⁻ Y, auxiliaryKernel (.torus L) A n s.val x (Y 0) *
          auxiliaryKernel (.torus L) A n t.val (Y 0) z
            ∂SFLean.Full.Defs.Paths.startLaw 1 L := by
        apply lintegral_congr
        intro Y
        rw [torus_auxiliary_eq_tsum L A n s X Y, ENNReal.tsum_mul_right]
      _ = _ := lintegral_position_one (.torus L) (fun y =>
        auxiliaryKernel (.torus L) A n s.val x y * auxiliaryKernel (.torus L) A n t.val y z)
  · intro k
    apply Measurable.aemeasurable
    apply Measurable.mul _ ht
    exact hm.comp (f := fun Y : Start 1 => SFLean.Full.Defs.Paths.liftedEndpoint 1 L Y k)
      (by unfold SFLean.Full.Defs.Paths.liftedEndpoint; fun_prop)

theorem AuxiliarySemigroupStatement_holds : AMM34.AuxiliarySemigroupStatement := by
  intro a _ n u v hu hv x y
  have h := torus_auxiliary_composition (SUPT.length a.q) (AMM.sites a.q a.A) n
    ⟨3*u, by positivity⟩ ⟨3*v, by positivity⟩ x y
  simpa only [SUPT.native, mul_add] using h

end SFLean.Full.W.AMM34
