module

public import SFLean.Full.Defs.Paths.AreaAssembly
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Concrete additions to PATH's fixed left-dyadic area vocabulary.
The scalar series has variance s; physical paths have variance 2t s.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

abbrev Path := C(Time, R3)
abbrev Noise3 := Fin 3 → Noise
abbrev Orthogonal := R3 ≃ₗᵢ[ℝ] R3

def noise3Law : Measure Noise3 := Measure.pi (fun _ => noiseLaw)
def seriesPath (ξ : Noise3) : Path :=
  ⟨fun s => WithLp.toLp 2 (fun i => wienerPath (ξ i) s), by fun_prop⟩
def wiener3 : Measure Path := noise3Law.map seriesPath
def vectorLevel (m : ℕ) (ξ : Noise3) (s : Time) : R3 :=
  WithLp.toLp 2 (fun i => level m (ξ i) s)
def coefficient (ξ : Noise3) (j : Index) : R3 := WithLp.toLp 2 (fun i => ξ i j)
def headIndex (m : ℕ) : Index → Prop
  | .inl _ => True
  | .inr j => j.1 < m
abbrev Head (m : ℕ) := Fin 3 × {j : Index // headIndex m j}
def headCoordinates (m : ℕ) (ξ : Noise3) : Head m → ℝ := fun p => ξ p.1 p.2.val
def detailCoordinates (m : ℕ) (ξ : Noise3) : Fin (2^m) → R3 :=
  fun k => coefficient ξ (.inr ⟨m, k⟩)
def standardVectorLaw : Measure R3 :=
  (Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 1)).map (WithLp.toLp 2)
def detailLaw (m : ℕ) : Measure (Fin (2^m) → R3) :=
  Measure.pi (fun _ => standardVectorLaw)

def converges (a : R3) (x : Path) : Prop :=
  ∃ v, Tendsto (fun m => singleLeftSum m a x) atTop (𝓝 v)
def areaIncrement (m : ℕ) (a : R3) (x : Path) : R3 :=
  singleLeftSum (m+1) a x - singleLeftSum m a x
def chord (m : ℕ) (x : Path) (k : Fin (2^m)) : R3 :=
  x (meshTime m (k.val+1)) - x (meshTime m k.val)
def delta (i j : Fin 3) : ℝ := if i = j then 1 else 0
def perpendicularSquared (d : R3) : ℝ := (d 0)^2 + (d 1)^2

def affinePath (c : ℝ) (v : R3) (x : Path) : Path :=
  ⟨fun s => c • x s + v, by fun_prop⟩
def driftPath (c : ℝ) (v h : R3) (x : Path) : Path :=
  ⟨fun s => v+s.val • h+c • x s, by fun_prop⟩
def rotatePath (Q : Orthogonal) (x : Path) : Path :=
  ⟨fun s => Q (x s), Q.continuous.comp x.continuous⟩
def determinant (Q : Orthogonal) : ℝ := LinearMap.det Q.toLinearEquiv.toLinearMap
def rotationMatrix (Q : Orthogonal) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => Q (WithLp.toLp 2 (Pi.single j 1)) i
def reverseTime (s : Time) : Time :=
  ⟨1-s.val, sub_nonneg.mpr s.property.2, by linarith [s.property.1]⟩
def reversePath (x : Path) : Path :=
  ⟨fun s => x (reverseTime s), by unfold reverseTime; fun_prop⟩
def segmentTime (u v s : Time) : Time :=
  ⟨(1-s.val)*u.val+s.val*v.val,
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) u.property.1)
      (mul_nonneg s.property.1 v.property.1),
    by
      have hu := mul_le_mul_of_nonneg_left u.property.2 (sub_nonneg.mpr s.property.2)
      have hv := mul_le_mul_of_nonneg_left v.property.2 s.property.1
      nlinarith⟩
def segment (u v : Time) (x : Path) : Path :=
  ⟨fun s => x (segmentTime u v s), by unfold segmentTime; fun_prop⟩
def normalizedSegment (u v : Time) (x : Path) : Path :=
  affinePath ((Real.sqrt (v.val-u.val))⁻¹)
    (-((Real.sqrt (v.val-u.val))⁻¹) • x u) (segment u v x)

def freePath (t : Duration) (X : R3) (w : Path) : Path :=
  affinePath (Real.sqrt (2*t.val)) X w
def bridgePath (t : Duration) (X Y : R3) (w : Path) : Path :=
  ⟨fun s => X + s.val • (Y-X) + Real.sqrt (2*t.val) • (w s-s.val • w oneTime),
    by fun_prop⟩
def unnormalizedBridge (t : Duration) (X Y : R3) : Measure Path :=
  ENNReal.ofReal (heatDensity t (Y-X)) • singleBridge t X Y

def polygonSum {n : ℕ} (v : Fin (n+1) → R3) (a : R3) : R3 :=
  (1/2 : ℝ) • ∑ k : Fin n, cross3 (v k.castSucc-a) (v k.succ-v k.castSucc)
def polygonPrefix (n m : ℕ) (v : Fin (n+m+1) → R3) : Fin (n+1) → R3 :=
  fun i => v ⟨i.val, by omega⟩
def polygonSuffix (n m : ℕ) (v : Fin (n+m+1) → R3) : Fin (m+1) → R3 :=
  fun i => v ⟨n+i.val, by omega⟩
def dyadicPolygon (m : ℕ) (x : Path) : Fin (2^m+1) → R3 :=
  fun k => x (meshTime m k.val)
def validPartition {n : ℕ} (p : Fin (n+1) → Time) : Prop :=
  p 0 = zeroTime ∧ p (Fin.last n) = oneTime ∧ StrictMono p
def partitionSum {n : ℕ} (p : Fin (n+1) → Time) (a : R3) (x : Path) : R3 :=
  polygonSum (fun k => x (p k)) a
def partitionMesh {n : ℕ} (p : Fin (n+1) → Time) : ℝ :=
  sSup (Set.range (fun k : Fin n => (p k.succ).val - (p k.castSucc).val))
def refines {n m : ℕ} (p : Fin (n+1) → Time) (q : Fin (m+1) → Time) : Prop :=
  Set.range p ⊆ Set.range q
def pieceArea {n : ℕ} (p : Fin (n+1) → Time) (a : R3) (x : Path) : R3 :=
  ∑ k : Fin n, singleArea a (segment (p k.castSucc) (p k.succ) x)

def realTimeLaw : Measure ℝ := MeasureTheory.volume
def clampTime (s : ℝ) : Time :=
  ⟨max 0 (min 1 s), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
def pathAverage (w : Path) : R3 :=
  ∫ s in (0 : ℝ)..1, w (clampTime s) ∂realTimeLaw
def bridgeCorrection (t : Duration) (X Y a : R3) (w : Path) : R3 :=
  (1/2 : ℝ) • cross3 (X-a) (Y-X) +
    Real.sqrt (2*t.val) • cross3 (pathAverage w)
      (Y-X-Real.sqrt (2*t.val) • w oneTime) +
    (Real.sqrt (2*t.val)/2) • cross3 (Y-X) (w oneTime)
def bridgeCovariance (t : Duration) (d : R3) (i j : Fin 3) : ℝ :=
  (t.val^2/3)*delta i j + (t.val/6)*(‖d‖^2*delta i j-d i*d j)
def bridgeIncrementCovariance (t : Duration) (d : R3) (m : ℕ) (i j : Fin 3) : ℝ :=
  (t.val^2/2)*((1/2 : ℝ)^m-(1/4 : ℝ)^m)*delta i j +
    (t.val/8)*(1/4 : ℝ)^m*(‖d‖^2*delta i j-d i*d j)

def rotateNoise (Q : Orthogonal) (ξ : Noise3) : Noise3 :=
  fun i j => Q (coefficient ξ j) i
def rotateConfiguration (N : ℕ) (Q : Orthogonal) (X : Start N) : Start N :=
  fun i => Q (X i)
def rotateContainerPath (N : ℕ) (Q : Orthogonal) (x : ContainerPath N) : ContainerPath N :=
  ⟨fun s => rotateConfiguration N Q (x s), by unfold rotateConfiguration; fun_prop⟩
def rotateSample (N : ℕ) (Q : Orthogonal) (s : ContainerSample N) : ContainerSample N :=
  (s.1, rotateContainerPath N Q s.2)
def rotatedContainer (Q : Orthogonal) (Ω : Set R3) : Set R3 := Q '' Ω
def conjugateCovariance (Q : Orthogonal) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := rotationMatrix Q * M * (rotationMatrix Q).transpose

end SFLean.Full.Area
