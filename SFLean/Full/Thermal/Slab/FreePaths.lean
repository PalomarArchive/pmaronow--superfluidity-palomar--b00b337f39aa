module

public import SFLean.Full.Thermal.Slab.Laws
public import Mathlib.Topology.ContinuousMap.Interval

@[expose] public section

/-! Free laws, exact exit bins, and the two levels of the cutoff proof. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

def motionPath (u : ℝ) (y : R3) (w : Fin 3 → Noise) : SinglePath :=
  ⟨fun a => y + Real.sqrt (2*u) • WithLp.toLp 2 (fun c => wienerPath (w c) a), by fun_prop⟩
def motion (u : ℝ) (y : R3) : Measure SinglePath :=
  (Measure.pi (fun _ : Fin 3 => noiseLaw)).map (motionPath u y)
def bridge (u : ℝ) (y z : R3) : Measure SinglePath :=
  (normalizedEuclideanBridge 1 (duration u) (fun _ => y) (fun _ => z)).map
    (fun x => particle x 0)
def concatenate (z w : SinglePath) : SinglePath := by
  letI : Fact ((0 : ℝ) ≤ 1/2) := ⟨by norm_num⟩
  letI : Fact ((1/2 : ℝ) ≤ 1) := ⟨by norm_num⟩
  exact ContinuousMap.concat
    (⟨fun a : Icc (0:ℝ) (1/2) => z (clampTime (2*a.val)), by unfold clampTime; fun_prop⟩)
    (⟨fun a : Icc (1/2:ℝ) 1 => w (clampTime (2*a.val-1)), by unfold clampTime; fun_prop⟩)
def twoLegs (t : ℝ) (y u z : R3) : Measure SinglePath :=
  ((bridge t y u).prod (bridge t u z)).map (fun p => concatenate p.1 p.2)
def ConcatenationMeasurableStatement : Prop :=
  Measurable (fun p : SinglePath × SinglePath => concatenate p.1 p.2)
def FreeLawProbabilityStatement : Prop :=
  ∀ t : ℝ, 0 < t → ∀ y,
    IsProbabilityMeasure (motion t y) ∧
    (∀ z, IsProbabilityMeasure (bridge t y z)) ∧
    (∀ u z, IsProbabilityMeasure (twoLegs t y u z))

def cubicMean : ℝ := ∫ z, (1+pathDiameter z)^3 ∂motion 2 0
def regularityBudget (s : Spatial) : Prop := 256*(1+cubicMean) ≤ s.Creg
def GaussianMaximumStatement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ u a y, 0 < u → 0 < a →
    motion u y {z | a < pathDiameter z} ≤ ENNReal.ofReal (C*Real.exp (-c*a^2/u))
def CubicIntegrabilityStatement : Prop :=
  Integrable (fun z => (1+pathDiameter z)^3) (motion 2 0)
def MeshIndependenceStatement (q : Parameters) : Prop :=
  ∀ y, ProbabilityTheory.iIndepFun
    (fun j : Fin (meshCount q) => fun z => meshOscillation q j z) (motion (delta q) y)
def CenteredMeshMomentStatement (q : Parameters) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y,
    Integrable (fun z => |(meshCount q : ℝ)⁻¹ * ∑ j,
      ((1+meshOscillation q j z)^3-
        ∫ w, (1+meshOscillation q j w)^3 ∂motion (delta q) y)|^(2*k))
      (motion (delta q) y) ∧
    (∫ z, |(meshCount q : ℝ)⁻¹ * ∑ j,
      ((1+meshOscillation q j z)^3-
        ∫ w, (1+meshOscillation q j w)^3 ∂motion (delta q) y)|^(2*k)
      ∂motion (delta q) y) ≤ C*(halfMesh q : ℝ)^(-(k:ℝ))

def FreeMotionCutoffStatement (s : Spatial) : Prop :=
  ∀ t a : ℝ, 0 < t → 0 < a → ∃ C D0 : ℝ, 0 < C ∧ 2 < D0 ∧
    ∀ q : Parameters, q.t = t → alphaWindow s q → D0 ≤ density q →
    scaleRanges s q → ∀ y,
      motion (delta q) y {z | ¬regular s q z} ≤ ENNReal.ofReal (C*density q^(-a))
def BridgeCutoffStatement (s : Spatial) : Prop :=
  ∀ t a L : ℝ, 0 < t → 0 < a → 0 ≤ L →
    ∃ C D0 : ℝ, 0 < C ∧ 2 < D0 ∧ ∀ q : Parameters,
    q.t = t → alphaWindow s q → D0 ≤ density q → scaleRanges s q →
    ∀ y z, ‖z-y‖ ≤ L →
      bridge (delta q) y z {w | ¬regular s q w} ≤ ENNReal.ofReal (C*density q^(-a))
def TwoLegCutoffStatement (s : Spatial) : Prop :=
  ∀ t a L : ℝ, 0 < t → 0 < a → 0 ≤ L →
    ∃ C D0 : ℝ, 0 < C ∧ 2 < D0 ∧ ∀ q : Parameters,
    q.t = t → alphaWindow s q → D0 ≤ density q → scaleRanges s q →
    ∀ y u z v, ‖y-v‖ ≤ L → ‖u-v‖ ≤ L → ‖z-v‖ ≤ L →
      twoLegs t y u z {w | ¬regular s q w} ≤ ENNReal.ofReal (C*density q^(-a))
def ConfinementStatement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t y u z v,
    0 < t → t ≤ 1 → ‖y-v‖ ≤ 3 → ‖u-v‖ ≤ 3 → ‖z-v‖ ≤ 3 →
    twoLegs t y u z {w | ∃ a : Time, 10 < ‖w a-v‖} ≤
      ENNReal.ofReal (C*Real.exp (-c/t))
def FreeCutoffsStatement (s : Spatial) : Prop :=
  FreeMotionCutoffStatement s ∧ BridgeCutoffStatement s ∧
  TwoLegCutoffStatement s ∧ ConfinementStatement

/-- Greedy first unit-ball exits on the first half; 1 is a no-exit sentinel. -/
def exitTime (z : SinglePath) : ℕ → ℝ
  | 0 => 0
  | n+1 => sInf ({a : ℝ | exitTime z n ≤ a ∧ a ≤ 1/2 ∧
      1 ≤ ‖z (clampTime a)-z (clampTime (exitTime z n))‖} ∪ {1})
def halfExitCount (z : SinglePath) : ℕ := sInf {n : ℕ | (1/2 : ℝ) < exitTime z n} - 1
def reversed (z : SinglePath) : SinglePath :=
  ⟨fun a => z (clampTime (1-a.val)), by unfold clampTime; fun_prop⟩
def exitCount (z : SinglePath) : ℕ := halfExitCount z + halfExitCount (reversed z)
def ExitCountFiniteStatement : Prop :=
  ∀ z : SinglePath, ∃ n : ℕ, (1/2 : ℝ) < exitTime z n
def ExitLaplaceStatement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t k y,
    0 < t → t ≤ 1 → motion t y {z | k ≤ halfExitCount z} ≤
      ENNReal.ofReal (C*Real.exp (-c*(k:ℝ)^2/t))

theorem freeCutoffs_assembly (s : Spatial) (hm : FreeMotionCutoffStatement s)
    (hb : BridgeCutoffStatement s) (h2 : TwoLegCutoffStatement s)
    (hc : ConfinementStatement) : FreeCutoffsStatement s := ⟨hm, hb, h2, hc⟩

end SFLean.Full.Thermal.Slab
