module

public import SFLean.Full.NCRI.Thermal

@[expose] public section

/-! Euclidean geometry and the shape scale, P:4075–4114 and P:4490–4541. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff
namespace SFLean.Full.NCRI

/-- Positive finite volume is proved independently of the thermal supply. -/
def VolumeStatement : Prop :=
  ∀ Ω : Set R3, geometric Ω → MeasurableSet Ω ∧ leb Ω ≠ ⊤ ∧ 0 < size Ω
def InteriorBallStatement : Prop :=
  ∀ Ω : Set R3, geometric Ω → ∃ x : R3, ∃ R : ℝ,
    0 < R ∧ Metric.closedBall x (2*R) ⊆ Ω
def CellGeometryStatement : Prop :=
  (∀ v : Cell, MeasurableSet (cell v) ∧ leb (cell v) = 1 ∧
    ∀ x ∈ cell v, dist x (center v) ≤ Real.sqrt 3/2) ∧
  (∀ v w : Cell, v ≠ w → Disjoint (cell v) (cell w))
def InteriorCountStatement : Prop :=
  ∀ U : Set R3, geometric U → ∀ R : ℝ, 12 < R → ∀ A : Finset Cell,
    (∀ v ∈ A, interior U R v) → (A.card : ℝ) ≤ size U
def ActiveFiniteStatement : Prop :=
  ∀ U : Set R3, Bornology.IsBounded U → ∀ depth : ℝ,
    {v : Cell | interior U depth v}.Finite
def BulkCutoffStatement : Prop :=
  ∀ Ω : Set R3, geometric Ω → ∃ g : R3 → ℝ, bulkCutoff Ω g
def CutoffTransportStatement : Prop :=
  ∀ (Ω : Set R3) (g : R3 → ℝ) (Q : Rotation), geometric Ω →
    bulkCutoff Ω g → bulkCutoff (rotate Q Ω) (g ∘ Q.symm) ∧
    cutoffMass (g ∘ Q.symm) = cutoffMass g ∧ cutoffEnergy (g ∘ Q.symm) = cutoffEnergy g
def ShapeScaleStatement : Prop :=
  ∀ Ω : Set R3, geometric Ω →
    1 ≤ shapeScale Ω ∧ size Ω ^ (-(1/3) : ℝ) ≤ shapeScale Ω ∧
    ∃ g, bulkCutoff Ω g ∧ cutoffEnergy g ≤ shapeScale Ω ^ 2
def ShapeRotationStatement : Prop :=
  ∀ (Ω : Set R3) (Q : Rotation), geometric Ω →
    geometric (rotate Q Ω) ∧ size (rotate Q Ω) = size Ω ∧
    shapeScale (rotate Q Ω) = shapeScale Ω
def BallRotationStatement : Prop :=
  ∀ (Ω : Set R3) (x : R3) (R : ℝ) (Q : Rotation),
    Metric.closedBall x (2*R) ⊆ Ω →
    Metric.closedBall (Q x) (2*R) ⊆ rotate Q Ω
def HeightBoundsStatement : Prop :=
  ∀ (R : ℝ) (K : ℕ), 0 < R → 20 ≤ R*(K : ℝ) →
    R*(K : ℝ) ≤ (height R K : ℝ) ∧ (height R K : ℝ) ≤ 2*R*(K : ℝ)
def NearestCornerStatement : Prop :=
  ∀ (x : R3) (K H : ℕ), ∃ v : Cell,
    dist (center v + (((H : ℝ)-1)/2) • (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ))))
      ((K : ℝ) • x) ≤ Real.sqrt 3/2
def CubeRadiusStatement : Prop :=
  ∀ (x : R3) (R : ℝ) (K : ℕ) (v : Cell), 0 < R → 20 ≤ R*(K : ℝ) →
    dist (center v + (((height R K : ℝ)-1)/2) •
      (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ)))) ((K : ℝ) • x) ≤ Real.sqrt 3/2 →
    innerRegion v (height R K) ⊆ Metric.ball ((K : ℝ) • x) (R*(K : ℝ))
def CubeDepthStatement : Prop :=
  ∀ (Ω : Set R3) (x : R3) (R : ℝ) (K : LatticeScale) (v : Cell),
    0 < R → Metric.closedBall x (2*R) ⊆ Ω →
    innerRegion v (height R K.val) ⊆ Metric.ball ((K.val : ℝ) • x) (R*K.val) →
    ∀ w ∈ innerCells v (height R K.val), interior (dilate (latticeLength K) Ω) (R*K.val) w
def RouteContainmentStatement : Prop :=
  ∀ (U : Set R3) (A B : Set Cell), A ⊆ B →
    (∀ v ∈ B, interior U 64 v) → ∀ v ∈ A,
      Metric.closedBall (center v) 61 ⊆ U

/-- Interior paths have no additional wall normalizer. -/
theorem interior_closedBall {U : Set R3} {depth R : ℝ} {v : Cell}
    (hv : interior U depth v) (hR : R < depth) : Metric.closedBall (center v) R ⊆ U := by
  intro y hy
  by_contra h
  have hd := hv.2 y h
  have he := Metric.mem_closedBall.mp hy
  rw [dist_comm] at he
  linarith

theorem route_containment : RouteContainmentStatement := by
  intro U A B hAB hB v hv
  exact interior_closedBall (hB v (hAB hv)) (by norm_num)

/-- The active lattice is fixed while the container and its cutoff are transported. -/
theorem cube_active (hdepth : CubeDepthStatement) (Ω : Set R3) (x : R3) (R : ℝ)
    (K : LatticeScale) (v : Cell) (hR : 0 < R) (hball : Metric.closedBall x (2*R) ⊆ Ω)
    (hregion : innerRegion v (height R K.val) ⊆ Metric.ball ((K.val : ℝ) • x) (R*K.val))
    (h64 : 64 ≤ R*K.val) :
    ∀ w ∈ innerCells v (height R K.val), interior (dilate (latticeLength K) Ω) 64 w := by
  intro w hw
  have hd := hdepth Ω x R K v hR hball hregion w hw
  exact ⟨hd.1, fun y hy => h64.trans (hd.2 y hy)⟩

end SFLean.Full.NCRI
