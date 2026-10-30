module

public import SFLean.Full.Magnetic.GeneratorNodes
public import SFLean.W.PATH007.AreaBorel
public import OAI.Analysis.HardSphere.PathBounds.PathTailConstant
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX049
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem realLaw_eq : Operators.realLebesgue = MeasureTheory.volume := by
  simp [Operators.realLebesgue, OrthonormalBasis.addHaar_eq_volume]

theorem torusLaw_eq (N : ℕ) (M : Length) :
    Operators.torusLaw N M =
      (MeasureTheory.volume : Measure (Paths.Configuration N M)) := by
  have hc : Operators.circleLaw M =
      (MeasureTheory.volume : Measure (AddCircle M.val)) := by
    letI : Fact (0 < M.val) := ⟨M.property⟩
    simpa only [Operators.circleLaw, realLaw_eq, restrict_Ico_eq_restrict_Ioc,
      zero_add] using (AddCircle.measurePreserving_mk M.val 0).map_eq
  simp only [Operators.torusLaw, hc, MeasureTheory.volume_pi]

theorem coordinateLaw_eq (N : ℕ) :
    coordinateWiener N = OAI.HardSphere.coordinateWiener N := rfl

theorem coordinate_probability (N : ℕ) : IsProbabilityMeasure (coordinateWiener N) := by
  rw [coordinateLaw_eq]
  infer_instance

theorem trajectory_continuous (p : Problem) (t : ℝ) :
    Continuous (fun z : (Paths.Direction p.N → C(Paths.Time, ℝ)) × State p =>
      trajectory p t z.1 z.2) :=
  OAI.HardSphere.freeTrajectory_continuous p.N p.M t

theorem freeLaw_eq (p : Problem) (t : ℝ) :
    freeLaw p t = OAI.HardSphere.freePathLaw p.N p.M t := by
  simp only [freeLaw, OAI.HardSphere.freePathLaw, coordinateLaw_eq, torusLaw_eq]
  rfl

theorem endpoint_preserving (p : Problem) (t : ℝ) (s : Paths.Time) :
    MeasurePreserving (fun x : Path p => x s) (freeLaw p t)
      (Operators.torusLaw p.N p.M) := by
  rw [freeLaw_eq, torusLaw_eq]
  exact OAI.HardSphere.freePathLaw_marginal p.N p.M t s

theorem test_continuous {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    Continuous f :=
  OAI.HardSphere.continuous_of_continuous_lift hf.1.continuous

theorem project_representative (N : ℕ) (M : Length) (X : Paths.Configuration N M) :
    Paths.projectConfiguration N M (Paths.representative N M X) = X := by
  ext i c
  exact (QuotientAddGroup.equivIcoMod M.property 0).symm_apply_apply (X i c)

theorem trajectory_start (p : Problem) (t : ℝ) :
    ∀ᵐ w ∂coordinateWiener p.N, ∀ X : State p,
      trajectory p t w X Paths.zeroTime = X := by
  exact OAI.HardSphere.freeTrajectory_initial_ae p.N p.M t

theorem projected_liftedFreePath (p : Problem) (t : ℝ) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) (s : Paths.Time) :
    Paths.projectConfiguration p.N p.M (liftedFreePath p t X w s) =
      trajectory p t w X s := by
  ext i c
  change ((Paths.representative p.N p.M X i c +
    Real.sqrt (2*t) * w (i,c) s : ℝ) : AddCircle p.M.val) = _
  rw [AddCircle.coe_add]
  rw [show (Paths.representative p.N p.M X i c : AddCircle p.M.val) = X i c from
    congrFun (congrFun (project_representative p.N p.M X) i) c]
  rfl

theorem cell_coordinate_ne_zero {N : ℕ} {M : Length} {X : Paths.Configuration N M}
    (hX : X ∈ cell N M) (i : Fin N) (c : Fin 3) : X i c ≠ 0 := by
  letI : Fact (0 < M.val) := ⟨M.property⟩
  obtain ⟨Y, hY, rfl⟩ := hX
  intro h
  have hY' : Y i c ∈ Ico 0 (0 + M.val) := by
    simpa only [zero_add] using Ioo_subset_Ico_self (hY i c)
  have hzero : (0 : ℝ) ∈ Ico 0 (0 + M.val) := by
    simpa only [zero_add] using (show (0 : ℝ) ∈ Ico 0 M.val from ⟨le_rfl, M.property⟩)
  have he : Y i c = 0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico hY' hzero).mp h
  exact (hY i c).1.ne' he

theorem continuous_representative_path (p : Problem) (hp : Valid p)
    (x : Path p) (hx : x ∈ survival p) :
    Continuous (fun s => Paths.representative p.N p.M (x s)) := by
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  have hcoord (i : Fin p.N) (c : Fin 3) : Continuous (fun s : Paths.Time =>
      (AddCircle.equivIco p.M.val 0 (x s i c)).val) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hxcont : ContinuousAt (fun u : Paths.Time => x u i c) s :=
      (by fun_prop : Continuous (fun u : Paths.Time => x u i c)).continuousAt
    have hecont : ContinuousAt (AddCircle.equivIco p.M.val 0) (x s i c) :=
      AddCircle.continuousAt_equivIco p.M.val 0
        (cell_coordinate_ne_zero (hp.2.2.1 (subset_closure (hx s))) i c)
    exact continuous_subtype_val.continuousAt.comp
      (f := fun u : Paths.Time => AddCircle.equivIco p.M.val 0 (x u i c))
      (hecont.comp (f := fun u : Paths.Time => x u i c) hxcont)
  exact continuous_pi fun i =>
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi (hcoord i))

theorem chartPath_eq_representative (p : Problem) (hp : Valid p)
    (x : Path p) (hx : x ∈ survival p) (s : Paths.Time) :
    chartPath p x s = Paths.representative p.N p.M (x s) := by
  simp only [chartPath, dif_pos (continuous_representative_path p hp x hx),
    ContinuousMap.coe_mk]

theorem chartPath_trajectory (p : Problem) (hp : Valid p) (t : ℝ)
    (X : State p) (w : Paths.Direction p.N → C(Paths.Time, ℝ))
    (hw : ∀ d, w d Paths.zeroTime = 0) (hx : trajectory p t w X ∈ survival p) :
    chartPath p (trajectory p t w X) = liftedFreePath p t X w := by
  have hc := continuous_representative_path p hp (trajectory p t w X) hx
  have hstart : trajectory p t w X Paths.zeroTime = X := by
    ext i c
    simp [trajectory, hw]
  have he (i : Fin p.N) (c : Fin 3) :
      (fun s => Paths.representative p.N p.M (trajectory p t w X s) i c) =
        (fun s => liftedFreePath p t X w s i c) := by
    apply (AddCircle.isCoveringMap_coe p.M.val).eq_of_comp_eq
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) c).comp
        ((continuous_apply i).comp hc))
      (by fun_prop : Continuous (fun s => liftedFreePath p t X w s i c))
      (a := Paths.zeroTime)
    · funext s
      exact (congrFun (congrFun (project_representative p.N p.M
        (trajectory p t w X s)) i) c).trans
          (congrFun (congrFun (projected_liftedFreePath p t X w s) i) c).symm
    · simp [hstart, liftedFreePath, euclideanTrajectory, hw]
  ext s i c
  rw [chartPath_eq_representative p hp _ hx]
  exact congrFun (he i c) s

theorem multiplier_trajectory (p : Problem) (hp : Valid p) (t : ℝ)
    (X : State p) (w : Paths.Direction p.N → C(Paths.Time, ℝ))
    (hw : ∀ d, w d Paths.zeroTime = 0) :
    multiplier p t (trajectory p t w X) =
      {w | trajectory p t w X ∈ survival p}.indicator (fun w =>
        Complex.exp (-Complex.I * (freePhase p t X w : ℂ) -
          (freePotential p t X w : ℂ))) w := by
  classical
  by_cases hx : trajectory p t w X ∈ survival p
  · simp only [multiplier, indicator_of_mem hx,
      indicator_of_mem (show w ∈ {w | trajectory p t w X ∈ survival p} from hx)]
    congr 1
    rw [pathArea, chartPath_trajectory p hp t X w hw hx]
    simp only [freePhase, euclideanArea, freePotential, potentialIntegral,
      projected_liftedFreePath]
  · simp [multiplier, hx]

end SFLean.Full.W.MGX049
