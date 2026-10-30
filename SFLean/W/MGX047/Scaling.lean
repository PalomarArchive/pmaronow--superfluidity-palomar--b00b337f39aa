module

public import SFLean.W.MGX047.Moments
public import SFLean.W.ARW002.DyadicTransform
public import SFLean.Full.Area.AlgebraProofs
public import SFLean.W.ARW004.Polygon

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX047
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem singleLeftSum_affine (m : ℕ) (a v : Paths.R3) (c : ℝ)
    (x : C(Paths.Time, Paths.R3)) :
    Paths.singleLeftSum m a (Area.affinePath c v x) =
      c^2 • Paths.singleLeftSum m 0 x +
        (c/2) • Paths.cross3 (v-a) (x Paths.oneTime-x Paths.zeroTime) := by
  have href := Area.dyadic_reference ARW004.PolygonReferenceStatement_holds Area.dyadic_polygon
  have hs : Paths.singleLeftSum m v (Area.affinePath c v x) =
      c^2 • Paths.singleLeftSum m 0 x := by
    rw [Area.dyadic_polygon, Area.dyadic_polygon, ARW002.dyadicPolygon_affinePath]
    simpa only [smul_zero, zero_add]
      using ARW004.PolygonSimilarityStatement_holds (2^m) (Area.dyadicPolygon m x) 0 v c
  rw [href m v a, hs]
  congr 1
  ext k
  fin_cases k <;>
    simp [Paths.cross3, crossProduct, Area.affinePath, PiLp.sub_apply, PiLp.smul_apply] <;> ring

theorem singleArea_affine (a v : Paths.R3) (c : ℝ)
    (x : C(Paths.Time, Paths.R3)) (hx : Area.converges 0 x) :
    Paths.singleArea a (Area.affinePath c v x) =
      c^2 • Paths.singleArea 0 x +
        (c/2) • Paths.cross3 (v-a) (x Paths.oneTime-x Paths.zeroTime) := by
  apply Area.singleArea_eq_of_tendsto
  simp_rw [singleLeftSum_affine]
  exact ((Area.singleArea_tendsto hx).const_smul (c^2)).add_const _

theorem singleArea_affine_comparison (a v : Paths.R3) (c : ℝ)
    (x : C(Paths.Time, Paths.R3)) (hx : Area.converges 0 x) :
    Paths.singleArea a (Area.affinePath c v x) =
      c^2 • Paths.singleArea 0 x +
        c • (Paths.singleArea a (Area.affinePath 1 v x)-Paths.singleArea 0 x) := by
  rw [singleArea_affine a v c x hx, singleArea_affine a v 1 x hx]
  simp only [one_pow, one_smul, add_sub_cancel_left, smul_smul]
  congr 2
  ring

def baseTrajectory (N : ℕ) (w : Paths.Direction N → C(Paths.Time, ℝ)) :
    Paths.ContainerPath N := euclideanTrajectory N (1/2) (fun _ => 0) w

theorem baseTrajectory_apply (N : ℕ) (w : Paths.Direction N → C(Paths.Time, ℝ))
    (s : Paths.Time) (i : Fin N) :
    baseTrajectory N w s i = WithLp.toLp 2 (fun c => w (i,c) s) := by
  simp [baseTrajectory, euclideanTrajectory]

theorem particle_trajectory_eq_affine {N : ℕ} (t : ℝ) (X : Paths.Start N)
    (w : Paths.Direction N → C(Paths.Time, ℝ)) (i : Fin N) :
    Paths.containerParticlePath N (euclideanTrajectory N t X w) i =
      Area.affinePath (Real.sqrt (2*t)) (X i)
        (Paths.containerParticlePath N (baseTrajectory N w) i) := by
  ext s k
  simp only [Paths.containerParticlePath, euclideanTrajectory, ContinuousMap.coe_mk,
    Area.affinePath, baseTrajectory_apply, PiLp.add_apply, PiLp.smul_apply]
  ring

def centralPhase (p : Problem) (w : Paths.Direction p.N → C(Paths.Time, ℝ)) : ℝ :=
  inner ℝ p.field (euclideanArea 0 (baseTrajectory p.N w))

theorem memLp_centralPhase (h7 : N7FreeMomentStatement) (p : Problem) :
    MemLp (centralPhase p) 2 (coordinateWiener p.N) := by
  exact (memLp_euclideanArea h7 p.N (1/2) (fun _ => 0) 0 (by norm_num)).const_inner p.field

theorem freePhase_scaling (h3 : N3ConvergenceStatement) (p : Problem) :
    ∀ᵐ w ∂coordinateWiener p.N, ∀ t : ℝ, 0 < t → ∀ X : State p,
      freePhase p t X w = (2*t)*centralPhase p w +
        Real.sqrt (2*t)*(freePhase p (1/2) X w-centralPhase p w) := by
  filter_upwards [h3 p.N (1/2) (fun _ => 0) (by norm_num)] with w hw
  intro t ht X
  have harea : euclideanArea p.center (liftedFreePath p t X w) =
      (2*t) • euclideanArea 0 (baseTrajectory p.N w) +
        Real.sqrt (2*t) • (euclideanArea p.center (liftedFreePath p (1/2) X w) -
          euclideanArea 0 (baseTrajectory p.N w)) := by
    unfold euclideanArea
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := singleArea_affine_comparison p.center
      (Paths.representative p.N p.M X i) (Real.sqrt (2*t))
      (Paths.containerParticlePath p.N (baseTrajectory p.N w) i) (hw i)
    rw [Real.sq_sqrt (by positivity)] at h
    rw [liftedFreePath, particle_trajectory_eq_affine]
    convert h using 1
    congr 3
    rw [liftedFreePath, particle_trajectory_eq_affine]
    norm_num
  unfold freePhase
  rw [harea, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right]
  rfl

end SFLean.Full.W.MGX047
