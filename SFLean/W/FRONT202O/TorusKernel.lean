module

public import SFLean.W.FRONT202O.TorusRegion
public import SFLean.W.UFK07S.Dictionary
public import SFLean.W.WSFK.Gaussian
public import SFLean.W.RESID412.Regularity

@[expose] public section

/-! The flat periodic killed kernel of `flatRegion`, at points of the cell, is
the literal native half-row of the torus. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT202O
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.BHYP

/-- Lifted region in flat coordinates, written directly. -/
def flatCover (R : Set Point) : Set (Direction 1 → ℝ) := {z | (fun c => z (0, c)) ∈ R}

theorem coverDensity_one (t : Defs.Paths.Duration) (x y : Direction 1 → ℝ) :
    UFK07S.coverDensity (fun _ : Direction 1 => (1 : ℝ)) t x y =
      Defs.Paths.heatDensity t
        (WithLp.toLp 2 (fun c => y (0, c)) - WithLp.toLp 2 (fun c => x (0, c))) := by
  have h := WSFK.heatDensity_product t 1 one_pos
    (WithLp.toLp 2 (fun c => y (0, c)) - WithLp.toLp 2 (fun c => x (0, c)))
  have ht : (⟨t.val * 1, mul_pos t.property one_pos⟩ : Defs.Paths.Duration) = t :=
    Subtype.ext (mul_one _)
  rw [ht] at h
  change _ = Challenge.V2.Stiffness.Paths.heatDensity t _
  rw [h]
  unfold UFK07S.coverDensity UFK07S.scalarDensity
  rw [Fintype.prod_prod_type, Fintype.prod_unique]
  apply Finset.prod_congr rfl
  intro c _
  rfl

theorem noise_survival (R : Set Point) (hR : IsOpen R) (t : Defs.Paths.Duration)
    (x y : Direction 1 → ℝ) :
    Defs.Paths.normalizedEuclideanBridge 1 t (fun _ => WithLp.toLp 2 (fun c => x (0, c)))
        (fun _ => WithLp.toLp 2 (fun c => y (0, c))) {p | ∀ u, (fun c => p u 0 c) ∈ R} =
      UFK07S.coverExpectation (fun _ => 1) (flatCover R) t x y := by
  let A : Defs.Paths.Start 1 := fun _ => WithLp.toLp 2 (fun c => x (0, c))
  let B : Defs.Paths.Start 1 := fun _ => WithLp.toLp 2 (fun c => y (0, c))
  let S : Set (Defs.Paths.ContainerPath 1) := {p | ∀ u, (fun c => p u 0 c) ∈ R}
  have hS : MeasurableSet S := (RESID412.survival_open R hR).measurableSet
  let F : (Direction 1 → Defs.Paths.Noise) → UFK07S.BridgeFamily (Direction 1) :=
    fun ω i => Defs.Paths.bridge (ω i)
  have : IsProbabilityMeasure Defs.Paths.noiseLaw := by
    unfold Defs.Paths.noiseLaw; infer_instance
  have hF : Measurable F :=
    Measurable.of_eval fun i => Defs.Paths.measurable_bridge.comp (measurable_pi_apply i)
  have hmap : (Defs.Paths.independentNoise 1).map F = UFK07S.bridgeFamilyLaw (Direction 1) :=
    Measure.pi_map_pi fun _ => Defs.Paths.measurable_bridge.aemeasurable
  have hpt (ω : Direction 1 → Defs.Paths.Noise) :
      UFK07S.survival (flatCover R) (UFK07S.rawPath (fun _ => 1) t x y (F ω)) =
        S.indicator 1 (Defs.Paths.euclideanPaths 1 t A B ω) := by
    have he : (∀ u, UFK07S.rawPath (fun _ => (1 : ℝ)) t x y (F ω) u ∈ flatCover R) ↔
        Defs.Paths.euclideanPaths 1 t A B ω ∈ S := by
      apply forall_congr'
      intro u
      have hf : (fun c => UFK07S.rawPath (fun _ => (1 : ℝ)) t x y (F ω) u (0, c)) =
          (fun c => Defs.Paths.euclideanPaths 1 t A B ω u 0 c) := by
        funext c
        simp only [UFK07S.rawPath, ContinuousMap.coe_mk, Defs.Paths.euclideanPaths, A, B, F,
          mul_one]
      change (fun c => UFK07S.rawPath (fun _ => (1 : ℝ)) t x y (F ω) u (0, c)) ∈ R ↔ _
      rw [hf]
    unfold UFK07S.survival
    by_cases h : ∀ u, UFK07S.rawPath (fun _ => (1 : ℝ)) t x y (F ω) u ∈ flatCover R
    · rw [ite_eq_left h, indicator_of_mem (he.mp h)]
      rfl
    · rw [ite_eq_right h, indicator_of_notMem (fun hh => h (he.mpr hh))]
  unfold UFK07S.coverExpectation
  have hH : IsOpen (flatCover R) :=
    hR.preimage (by fun_prop : Continuous (fun z : Direction 1 → ℝ => fun c => z (0, c)))
  rw [← hmap, lintegral_map (UFK07S.measurable_raw_survival _ _ hH t x y) hF]
  simp_rw [hpt]
  unfold Defs.Paths.normalizedEuclideanBridge
  rw [Measure.map_apply (Defs.Paths.measurable_euclideanPaths 1 t A B) hS,
    ← lintegral_indicator_one ((Defs.Paths.measurable_euclideanPaths 1 t A B) hS)]
  rfl

theorem coverKilledMass_eq_killed (R : Set Point) (hR : IsOpen R) (t : Defs.Paths.Duration)
    (x y : Direction 1 → ℝ) :
    UFK07S.coverKilledMass (fun _ => 1) (flatCover R) t x y =
      Contrib.ACAL17.killedPointMass R t (fun c => x (0, c)) (fun c => y (0, c)) := by
  unfold UFK07S.coverKilledMass Contrib.ACAL17.killedPointMass Defs.Paths.euclideanBridge
  rw [Measure.smul_apply, smul_eq_mul, noise_survival R hR, coverDensity_one]
  unfold Defs.Paths.endpointWeight
  rw [Fintype.prod_unique]

/-- Reindexing of one-particle lattice vectors. -/
def latticeEquiv : (Direction 1 → ℤ) ≃ (Fin 3 → ℤ) where
  toFun k c := k (0, c)
  invFun z p := z p.2
  left_inv k := by
    funext p
    obtain ⟨i, c⟩ := p
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rfl
  right_inv _ := rfl

theorem coverDomain_flatRegion (L : OAI.HardSphere.Length) (O : Set Point) :
    UFK07S.coverDomain L (flatRegion L O) =
      flatCover (Contrib.RESID321.nativeRegion (.torus L) O) :=
  preimage_flatRegion L O

theorem torus_periodicMass (L : OAI.HardSphere.Length) (O : Set Point) (hO : IsOpen O)
    (t : Defs.Paths.Duration) (X Y : Config 1)
    (hX : curryEquiv.symm X ∈ UFK07S.cell (Direction 1) L)
    (hY : curryEquiv.symm Y ∈ UFK07S.cell (Direction 1) L) :
    periodicMass (Direction 1) L (fun _ => 1) (flatRegion L O) (fun _ => 0) t
        (projOne L X) (projOne L Y) =
      Contrib.RESID321.killedKernelMass (.torus L)
        (Contrib.RESID321.nativeRegion (.torus L) O) t (X 0) (Y 0) := by
  rw [UFK07S.periodicMass_eq_latticeSum (fun _ => 1) (fun _ => one_pos) _
    (flatRegion_isOpen L hO)]
  have hx : periodicRepresentative (Direction 1) L (projOne L X) = curryEquiv.symm X :=
    UFK07S.representative_project _ L hX
  have hy : periodicRepresentative (Direction 1) L (projOne L Y) = curryEquiv.symm Y :=
    UFK07S.representative_project _ L hY
  rw [hx, hy]
  unfold UFK07S.latticeSum
  rw [coverDomain_flatRegion]
  simp_rw [coverKilledMass_eq_killed _ (RESID321.nativeRegion_isOpen _ hO)]
  exact latticeEquiv.tsum_eq (fun z => Contrib.ACAL17.killedPointMass
    (Contrib.RESID321.nativeRegion (.torus L) O) t (X 0)
      (fun c => Y 0 c + L.val * (z c : ℝ)))

theorem torus_kernel_eq (L : OAI.HardSphere.Length) (O : Set Point) (hO : IsOpen O)
    (s : Defs.Paths.Duration) (X Y : Config 1)
    (hX : curryEquiv.symm X ∈ UFK07S.cell (Direction 1) L)
    (hY : curryEquiv.symm Y ∈ UFK07S.cell (Direction 1) L) :
    periodicKernel (Direction 1) L (fun _ => 1) (flatRegion L O) (fun _ => 0)
        (Contrib.RESID321.halfTime s) (projOne L X) (projOne L Y) =
      Contrib.RESID321.nativeHalfRow (.torus L) O s X Y := by
  rw [RESID321.nativeHalfRow_eq]
  unfold periodicKernel
  rw [torus_periodicMass L O hO _ X Y hX hY,
    ite_eq_right_iff.mpr (fun h => absurd h (RESID321.killedKernelMass_ne_top _ _ _ _ _))]

end SFLean.Full.W.FRONT202O
