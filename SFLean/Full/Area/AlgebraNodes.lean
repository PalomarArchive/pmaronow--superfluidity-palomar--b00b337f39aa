module

public import SFLean.Full.Area.Vocabulary

@[expose] public section

/-! N1: finite polygon algebra, then the fixed zero-default representative. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Area
open SFLean.Full.Defs.Paths

def MidpointCrossStatement : Prop :=
  ∀ P M Q a : R3,
    (1/2 : ℝ) • (cross3 (P-a) (M-P) + cross3 (M-a) (Q-M) - cross3 (P-a) (Q-P)) =
      (1/2 : ℝ) • cross3 (M-(1/2 : ℝ) • (P+Q)) (Q-P)

def PolygonReferenceStatement : Prop :=
  ∀ (n : ℕ) (v : Fin (n+1) → R3) (a b : R3),
    polygonSum v b = polygonSum v a +
      (1/2 : ℝ) • cross3 (a-b) (v (Fin.last n)-v 0)

def PolygonConcatenationStatement : Prop :=
  ∀ (n m : ℕ) (v : Fin (n+m+1) → R3) (a : R3),
    polygonSum v a = polygonSum (polygonPrefix n m v) a +
      polygonSum (polygonSuffix n m v) a

def PolygonSimilarityStatement : Prop :=
  ∀ (n : ℕ) (v : Fin (n+1) → R3) (a z : R3) (c : ℝ),
    polygonSum (fun k => c • v k+z) (c • a+z) = c^2 • polygonSum v a

def PolygonRotationStatement : Prop :=
  ∀ (n : ℕ) (v : Fin (n+1) → R3) (a : R3) (Q : Orthogonal),
    polygonSum (fun k => Q (v k)) (Q a) = determinant Q • Q (polygonSum v a)

def PolygonReversalStatement : Prop :=
  ∀ (n : ℕ) (v : Fin (n+1) → R3) (a : R3),
    polygonSum (fun k => v k.rev) a = -polygonSum v a

def DyadicPolygonStatement : Prop :=
  ∀ (m : ℕ) (a : R3) (x : Path),
    singleLeftSum m a x = polygonSum (dyadicPolygon m x) a

def MeshEndpointsStatement : Prop :=
  ∀ m : ℕ, meshTime m 0 = zeroTime ∧ meshTime m (2^m) = oneTime

def DyadicReferenceStatement : Prop :=
  ∀ (m : ℕ) (a b : R3) (x : Path), singleLeftSum m b x = singleLeftSum m a x +
    (1/2 : ℝ) • cross3 (a-b) (x oneTime-x zeroTime)

def DyadicTransformStatement : Prop :=
  PolygonSimilarityStatement → PolygonRotationStatement → PolygonReversalStatement →
  DyadicPolygonStatement →
  (∀ (m : ℕ) (a v : R3) (c : ℝ) (x : Path),
    singleLeftSum m (c • a+v) (affinePath c v x) = c^2 • singleLeftSum m a x) ∧
  (∀ (m : ℕ) (a : R3) (Q : Orthogonal) (x : Path),
    singleLeftSum m (Q a) (rotatePath Q x) = determinant Q • Q (singleLeftSum m a x)) ∧
  (∀ (m : ℕ) (a : R3) (x : Path),
    singleLeftSum m a (reversePath x) = -singleLeftSum m a x)

def LimitReferenceStatement : Prop :=
  DyadicReferenceStatement → ∀ (a b : R3) (x : Path),
    (converges b x ↔ converges a x) ∧
    (converges a x → singleArea b x = singleArea a x +
      (1/2 : ℝ) • cross3 (a-b) (x oneTime-x zeroTime))

def LimitTransformsStatement : Prop :=
  DyadicTransformStatement → PolygonSimilarityStatement → PolygonRotationStatement →
  PolygonReversalStatement → DyadicPolygonStatement →
  (∀ (a v : R3) (c : ℝ) (x : Path),
    singleArea (c • a+v) (affinePath c v x) = c^2 • singleArea a x) ∧
  (∀ (a : R3) (Q : Orthogonal) (x : Path),
    singleArea (Q a) (rotatePath Q x) = determinant Q • Q (singleArea a x)) ∧
  (∀ (a : R3) (x : Path), singleArea a (reversePath x) = -singleArea a x)

def ConvergenceTransformsStatement : Prop :=
  DyadicTransformStatement → PolygonSimilarityStatement → PolygonRotationStatement →
  PolygonReversalStatement → DyadicPolygonStatement →
  (∀ (a v : R3) (c : ℝ) (x : Path), c ≠ 0 →
    (converges (c • a+v) (affinePath c v x) ↔ converges a x)) ∧
  (∀ (a : R3) (Q : Orthogonal) (x : Path),
    (converges (Q a) (rotatePath Q x) ↔ converges a x)) ∧
  (∀ (a : R3) (x : Path), converges a (reversePath x) ↔ converges a x)

def AlgebraPackageStatement : Prop :=
  (∀ (a b : R3) (x : Path), converges b x ↔ converges a x) ∧
  (∀ (a b : R3) (x : Path), converges a x → singleArea b x = singleArea a x +
    (1/2 : ℝ) • cross3 (a-b) (x oneTime-x zeroTime)) ∧
  (∀ (a v : R3) (c : ℝ) (x : Path),
    singleArea (c • a+v) (affinePath c v x) = c^2 • singleArea a x) ∧
  (∀ (a : R3) (Q : Orthogonal) (x : Path),
    singleArea (Q a) (rotatePath Q x) = determinant Q • Q (singleArea a x)) ∧
  (∀ (a : R3) (x : Path), singleArea a (reversePath x) = -singleArea a x) ∧
  (∀ (a b : R3) (x : Path), converges a x → x oneTime = x zeroTime →
    singleArea b x = singleArea a x) ∧
  (∀ (a v : R3) (c : ℝ) (x : Path), c ≠ 0 →
    (converges (c • a+v) (affinePath c v x) ↔ converges a x)) ∧
  (∀ (a : R3) (Q : Orthogonal) (x : Path),
    (converges (Q a) (rotatePath Q x) ↔ converges a x)) ∧
  (∀ (a : R3) (x : Path), converges a (reversePath x) ↔ converges a x)

end SFLean.Full.Area
