module

public import SFLean.W.AMM34.Position
public import SFLean.W.SLW041.ContainerKernel
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH012.Kernel
public import SFLean.Full.Fix2.OP.Paths

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM34
open SFLean.Full.Defs.Paths (R3 Time Start Duration Length)
open SFLean.Full.Thermal.Slab

attribute [local irreducible] SFLean.Full.Defs.Paths.euclideanBridge

def regionSurvival (O : Set R3) : Set (Path 1) := {w | ∀ t : Time, w t 0 ∈ O}

theorem regionSurvival_open (O : Set R3) (hO : IsOpen O) : IsOpen (regionSurvival O) := by
  simpa only [regionSurvival, preimage_ofPred_eq, range_subset_iff, particle,
    ContinuousMap.coe_mk] using
    (ContinuousMap.isOpen_setOfPred_range_subset hO).preimage
      (SFLean.Full.W.F2SAN005.continuous_particle 1 0)

theorem regionSurvival_container (O : Set R3) :
    regionSurvival O = SFLean.Full.Defs.Paths.containerSurvives 1
      SFLean.Full.Fix2.OP.unitLength 0 O := by
  ext w
  simp [regionSurvival, SFLean.Full.Defs.Paths.containerSurvives,
    SFLean.Full.Defs.Paths.containerAllowed, SFLean.Full.Defs.Paths.dilatedContainer,
    SFLean.Full.Fix2.OP.unitLength, Fin.forall_fin_one]

theorem measurable_auxiliaryKernel (g : Geometry) (A : Finset Site) (n : ℕ) (u : ℝ) :
    Measurable (fun p : R3 × R3 => auxiliaryKernel g A n u p.1 p.2) := by
  let O := neighborhood g A n
  have hB : MeasurableSet (regionSurvival O) :=
    (regionSurvival_open O (SFLean.Full.W.F2SAN005.neighborhood_open g A n)).measurableSet
  have hm := (Measure.measurable_coe hB).comp
    (SFLean.Full.W.PATH024.measurable_euclideanBridge 1 (duration u))
  cases g with
  | container U =>
    change Measurable (fun p : R3 × R3 =>
      SFLean.Full.Defs.Paths.euclideanBridge 1 (duration u) (fun _ => p.1) (fun _ => p.2)
        (regionSurvival O))
    exact hm.comp (by fun_prop : Measurable (fun p : R3 × R3 =>
      ((fun _ : Fin 1 => p.1), (fun _ : Fin 1 => p.2))))
  | torus L =>
    change Measurable (fun p : R3 × R3 =>
      (Measure.sum (fun k : SFLean.Full.Defs.Paths.Sector 1 =>
        SFLean.Full.Defs.Paths.euclideanBridge 1 (duration u) (fun _ => p.1)
          (SFLean.Full.Defs.Paths.liftedEndpoint 1 L (fun _ => p.2) k))) (regionSurvival O))
    simp only [Measure.sum_apply _ hB]
    apply Measurable.tsum
    intro k
    exact hm.comp (f := fun p : R3 × R3 =>
      ((fun _ : Fin 1 => p.1), SFLean.Full.Defs.Paths.liftedEndpoint 1 L
        (fun _ : Fin 1 => p.2) k)) (by unfold SFLean.Full.Defs.Paths.liftedEndpoint; fun_prop)

theorem region_euclidean_split (O : Set R3) (hO : IsOpen O)
    (s t : Duration) (X Z : Start 1) :
    (∫⁻ Y, SFLean.Full.Defs.Paths.euclideanBridge 1 s X Y (regionSurvival O) *
      SFLean.Full.Defs.Paths.euclideanBridge 1 t Y Z (regionSurvival O)
        ∂SFLean.Full.Defs.Paths.configurationLebesgue 1) =
      SFLean.Full.Defs.Paths.euclideanBridge 1
        (SFLean.Full.Defs.Paths.addDuration s t) X Z (regionSurvival O) := by
  rw [regionSurvival_container]
  exact SFLean.Full.W.SLW041.container_killed_split 1
    SFLean.Full.Fix2.OP.unitLength 0 O hO s t X Z

def torusDistanceTo (L : Length) (A : Finset Site)
    (X : SFLean.Full.Defs.Paths.Configuration 1 L) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ A, r = SFLean.Full.Defs.Paths.torusDistance L (X 0)
    (SFLean.Full.Defs.Paths.project L (center v))}

def torusNeighborhood (L : Length) (A : Finset Site) (n : ℕ) :
    Set (SFLean.Full.Defs.Paths.Configuration 1 L) :=
  {X | torusDistanceTo L A X < 32*((n:ℝ)+1)+2}

def torusSurvival (L : Length) (A : Finset Site) (n : ℕ) :
    Set (SFLean.Full.Defs.Paths.ConfigurationPath 1 L) :=
  {w | ∀ t : Time, w t ∈ torusNeighborhood L A n}

theorem torusSurvival_open (L : Length) (A : Finset Site) (n : ℕ) :
    IsOpen (torusSurvival L A n) := by
  have hc : Continuous (fun p : SFLean.Full.Defs.Paths.Configuration 1 L × Site =>
      SFLean.Full.Defs.Paths.torusDistance L (p.1 0)
        (SFLean.Full.Defs.Paths.project L (center p.2))) := by
    unfold SFLean.Full.Defs.Paths.torusDistance SFLean.Full.Defs.Paths.project
    fun_prop
  have hd : Continuous (torusDistanceTo L A) := by
    have h := A.finite_toSet.isCompact.continuous_sInf
      (f := fun (X : SFLean.Full.Defs.Paths.Configuration 1 L) (v : Site) =>
        SFLean.Full.Defs.Paths.torusDistance L (X 0)
        (SFLean.Full.Defs.Paths.project L (center v))) hc
    convert h using 1
    funext X
    unfold torusDistanceTo
    congr 1
    ext r
    simp only [mem_ofPred_eq, mem_image, Finset.mem_coe]
    exact exists_congr (fun v => and_congr_right (fun _ => eq_comm))
  have hO : IsOpen (torusNeighborhood L A n) := isOpen_lt hd continuous_const
  simpa only [torusSurvival, range_subset_iff] using
    ContinuousMap.isOpen_setOfPred_range_subset hO

theorem torusSurvival_preimage (L : Length) (A : Finset Site) (n : ℕ) :
    SFLean.Full.Defs.Paths.projectedPath 1 L ⁻¹' torusSurvival L A n =
      regionSurvival (neighborhood (.torus L) A n) := rfl

theorem duration_val (u : Duration) : duration u.val = u := by
  apply Subtype.ext
  exact ite_eq_left u.property

theorem auxiliaryKernel_torusBridge (L : Length) (A : Finset Site) (n : ℕ)
    (u : Duration) (x y : R3) :
    auxiliaryKernel (.torus L) A n u.val x y =
      SFLean.Full.Defs.Paths.torusBridge 1 L u (fun _ => x) (fun _ => y)
        (torusSurvival L A n) := by
  have hC := (torusSurvival_open L A n).measurableSet
  have hB := (regionSurvival_open _
    (SFLean.Full.W.F2SAN005.neighborhood_open (.torus L) A n)).measurableSet
  unfold auxiliaryKernel freeBridge SFLean.Full.Defs.Paths.torusBridge
  rw [duration_val, Measure.sum_apply _ hC]
  change (Measure.sum (fun k : SFLean.Full.Defs.Paths.Sector 1 =>
    SFLean.Full.Defs.Paths.euclideanBridge 1 u (fun _ => x)
      (SFLean.Full.Defs.Paths.liftedEndpoint 1 L (fun _ => y) k)))
        (regionSurvival (neighborhood (.torus L) A n)) = _
  rw [Measure.sum_apply _ hB]
  apply tsum_congr
  intro k
  rw [Measure.map_apply (SFLean.Full.W.PATH010.continuous_projectedPath 1 L).measurable hC,
    torusSurvival_preimage]

theorem auxiliaryKernel_torus_periodic (L : Length) (A : Finset Site) (n : ℕ)
    (u : Duration) (X Y : Start 1) (k : SFLean.Full.Defs.Paths.Sector 1) :
    auxiliaryKernel (.torus L) A n u.val
      (SFLean.Full.Defs.Paths.liftedEndpoint 1 L X k 0) (Y 0) =
      auxiliaryKernel (.torus L) A n u.val (X 0) (Y 0) := by
  rw [auxiliaryKernel_torusBridge, auxiliaryKernel_torusBridge]
  have hX : (fun _ : Fin 1 => X 0) = X := by ext i; fin_cases i; rfl
  have hY : (fun _ : Fin 1 => Y 0) = Y := by ext i; fin_cases i; rfl
  have hk : (fun _ : Fin 1 => SFLean.Full.Defs.Paths.liftedEndpoint 1 L X k 0) =
      SFLean.Full.Defs.Paths.liftedEndpoint 1 L X k := by ext i; fin_cases i; rfl
  rw [hX, hY, hk]
  have he := SFLean.Full.W.PATH010.torusBridge_lattice_shift 1 L u X Y k 0
  have hz : SFLean.Full.Defs.Paths.liftedEndpoint 1 L Y 0 = Y := by
    ext i c
    simp [SFLean.Full.Defs.Paths.liftedEndpoint, SFLean.Full.Defs.Paths.integerVector]
  rw [hz] at he
  exact congrArg (fun μ => μ (torusSurvival L A n)) he

end SFLean.Full.W.AMM34
