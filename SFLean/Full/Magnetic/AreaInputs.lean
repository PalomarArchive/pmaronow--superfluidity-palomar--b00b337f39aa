module

public import SFLean.Full.Magnetic.Vocabulary
public import SFLean.Full.Defs.Paths.AreaNodes

@[expose] public section

/-! Explicit interfaces to the area's N1--N7 obligations in the design memo. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

def piece {N : ℕ} (x : Paths.ContainerPath N) (a b : Paths.Time) :
    Paths.ContainerPath N :=
  ⟨fun s => x (clampTime ((1-s.val)*a.val + s.val*b.val)), by
    apply x.continuous.comp
    exact Continuous.subtype_mk (by fun_prop) _⟩

def euclideanTrajectory (N : ℕ) (t : ℝ) (X : Paths.Start N)
    (w : Paths.Direction N → C(Paths.Time, ℝ)) : Paths.ContainerPath N :=
  ⟨fun s i => X i + Real.sqrt (2*t) • WithLp.toLp 2 (fun c => w (i,c) s), by fun_prop⟩

def euclideanArea {N : ℕ} (center : R3) (x : Paths.ContainerPath N) : R3 :=
  ∑ i, Paths.singleArea center (Paths.containerParticlePath N x i)

def AreaConverges {N : ℕ} (x : Paths.ContainerPath N) : Prop :=
  ∀ i, ∃ v, Tendsto (fun m => Paths.singleLeftSum m 0
    (Paths.containerParticlePath N x i)) atTop (𝓝 v)

def N1BorelStatement : Prop := Paths.AreaBorelStatement

def N1AlgebraStatement : Prop :=
  ∀ (N : ℕ) (x : Paths.ContainerPath N) (a b : R3), AreaConverges x →
    euclideanArea b x = euclideanArea a x +
      (1/2 : ℝ) • Paths.cross3 (a-b) (∑ i, (x Paths.oneTime i - x Paths.zeroTime i))

def N2WienerStatement : Prop :=
  ∀ N, IsProbabilityMeasure (coordinateWiener N) ∧
    ∀ᵐ w ∂coordinateWiener N, ∀ d, w d Paths.zeroTime = 0

def N3ConvergenceStatement : Prop :=
  ∀ (N : ℕ) (t : ℝ) (X : Paths.Start N), 0 < t →
    ∀ᵐ w ∂coordinateWiener N, AreaConverges (euclideanTrajectory N t X w)

def N4FreeAdditivityStatement : Prop :=
  ∀ (N : ℕ) (t : ℝ) (X : Paths.Start N) (a : R3) (s : Paths.Time),
    0 < t → 0 < s.val → s.val < 1 →
    ∀ᵐ w ∂coordinateWiener N,
      euclideanArea a (euclideanTrajectory N t X w) =
        euclideanArea a (piece (euclideanTrajectory N t X w) Paths.zeroTime s) +
        euclideanArea a (piece (euclideanTrajectory N t X w) s Paths.oneTime)

def N5BridgeAdditivityStatement : Prop :=
  ∀ (N : ℕ) (β : Duration) (X Y : Paths.Start N) (a : R3) (s : Paths.Time),
    0 < s.val → s.val < 1 →
    ∀ᵐ x ∂Paths.normalizedEuclideanBridge N β X Y,
      AreaConverges x ∧ euclideanArea a x =
        euclideanArea a (piece x Paths.zeroTime s) +
        euclideanArea a (piece x s Paths.oneTime)

def N5ReversalStatement : Prop :=
  ∀ (N : ℕ) (β : Duration) (X Y : Paths.Start N) (a : R3),
    ∀ᵐ x ∂Paths.normalizedEuclideanBridge N β X Y,
      euclideanArea a (piece x Paths.oneTime Paths.zeroTime) = -euclideanArea a x

def N6BridgeMomentStatement : Prop :=
  ∀ (β : Duration) (X d a : R3),
    MemLp (Paths.singleArea a) 2 (Paths.singleBridge β X (X+d)) ∧
    Integrable (fun x => ‖Paths.singleArea a x‖ ^ 2) (Paths.singleBridge β X (X+d)) ∧
    (∫ x, ‖Paths.singleArea a x‖ ^ 2 ∂Paths.singleBridge β X (X+d)) =
      β.val ^ 2 + β.val * ‖d‖ ^ 2 / 3 + ‖Paths.cross3 (X-a) d‖ ^ 2 / 4

def N7FreeMomentStatement : Prop :=
  ∀ (t : ℝ) (X a : R3), 0 < t →
    let A := fun w => euclideanArea a (euclideanTrajectory 1 t (fun _ => X) w)
    MemLp A 2 (coordinateWiener 1) ∧
    Integrable A (coordinateWiener 1) ∧ (∫ w, A w ∂coordinateWiener 1) = 0 ∧
    Integrable (fun w => ‖A w‖ ^ 2) (coordinateWiener 1) ∧
    (∫ w, ‖A w‖ ^ 2 ∂coordinateWiener 1) =
      3*t^2 + t*‖X-a‖^2

def N7EndpointOrthogonalityStatement : Prop :=
  ∀ (t : ℝ) (X n : R3) (g : Paths.Start 1 → ℂ), 0 < t →
    MemLp (fun w => g (euclideanTrajectory 1 t (fun _ => X) w Paths.oneTime))
      2 (coordinateWiener 1) →
    let f := fun w => (inner ℝ n
      (euclideanArea X (euclideanTrajectory 1 t (fun _ => X) w)) : ℂ) *
        g (euclideanTrajectory 1 t (fun _ => X) w Paths.oneTime)
    Integrable f (coordinateWiener 1) ∧ (∫ w, f w ∂coordinateWiener 1) = 0

end SFLean.Full.Magnetic
