module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

/-! Second split of the widened, all-permitted-opponent insertion estimate. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.NCRI.Local

def widened (p : Parameters) (E : Exposed p) (i j : Row p) : Set Path :=
  {w | halfMinus p (E.1.1 i) w ∧ halfPlus p (E.1.2 j) w}
def collidesOn (p : Parameters) (z w : Path) (A : Set Time) : Prop :=
  ∃ s ∈ A, dist (z s) (w s) ≤ r p
def EndpointExclusionStatement : Prop :=
  ∀ p, standing p → ∀ E, validTables p E → separated p E →
    ∀ i ∈ rows p E, ∀ j ∈ slots p E, ∀ k ∈ rows p E, k ≠ i →
    ∀ l ∈ slots p E, l ≠ j → ∀ z ∈ permitted p E k l, ∀ w ∈ widened p E i j,
      ¬collidesOn p z w (firstWindow p ∪ lastWindow p)
def prefixSize (β : Duration) (τ : ℝ) (w : Path) : ℝ :=
  sSup {x | ∃ s : Time, s.val ≤ τ/β.val ∧ x = ‖w s‖}
def ResidualThirdMomentStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (β : Duration) (τ : ℝ), 0 < τ → τ ≤ β.val →
    (∫⁻ w, ENNReal.ofReal (prefixSize β τ w^3) ∂bridgeLaw β 0 0) ≤ ENNReal.ofReal (C*τ ^ (3/2 : ℝ))
def MeshTailStatement : Prop :=
  ∀ τ h : ℝ, 0 < τ → 0 < h → τ ≤ h/2 →
    (∑' k : ℕ, if ⌈h/(2*τ)⌉₊ ≤ k then ((k : ℝ)*τ) ^ (-(3/2) : ℝ) else 0) ≤
      3*Real.sqrt 2/(τ*Real.sqrt h)
def intervalBound (s : Spatial) (t : Duration) (C : ℝ) : Prop :=
  ∀ p, standing p → p.spatial = s → p.t = t → ∀ E, validTables p E → separated p E →
    ∀ i ∈ rows p E, ∀ j ∈ slots p E, ∀ k ∈ rows p E, k ≠ i →
    ∀ l ∈ slots p E, l ≠ j → ∀ z ∈ permitted p E k l,
    ∀ q < halfMesh p, (D p)⁻¹/2 ≤ (q : ℝ)*p.t.val/halfMesh p →
      bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)
        {w | w ∈ widened p E i j ∧ collidesOn p z w (window p q)} ≤
      ENNReal.ofReal (C*r p^3*D p ^ (1/4 : ℝ)/
        (p.t.val ^ (3/2 : ℝ)*((q : ℝ)*p.t.val/halfMesh p) ^ (3/2 : ℝ)))
def IntervalCollisionStatement : Prop :=
  SFLean.Full.Defs.Paths.EuclideanBridgeSplitStatement → ResidualThirdMomentStatement →
    ∀ s, bridgeSpatial s → ∀ t : Duration, t.val ≤ 1 → ∃ C > 0, intervalBound s t C
def halfCollisionBound (s : Spatial) (t : Duration) (C : ℝ) : Prop :=
  ∀ p, standing p → p.spatial = s → p.t = t → ∀ E, validTables p E → separated p E →
    ∀ i ∈ rows p E, ∀ j ∈ slots p E, ∀ k ∈ rows p E, k ≠ i →
    ∀ l ∈ slots p E, l ≠ j → ∀ z ∈ permitted p E k l,
    bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)
      {w | w ∈ widened p E i j ∧ collidesOn p z w {a | a.val ≤ 1/2}} ≤
        ENNReal.ofReal (C*s.alpha0*t.val ^ (-(3/2) : ℝ)*D p ^ (-(1/4) : ℝ))
def FirstHalfCollisionStatement : Prop :=
  EndpointExclusionStatement → MeshTailStatement → ∀ s, bridgeSpatial s →
  ∀ t : Duration, t.val ≤ 1 → (∃ C > 0, intervalBound s t C) →
    ∃ C > 0, halfCollisionBound s t C
def reversePath (w : Path) : Path := ⟨fun s => w (reverseTime s), by unfold reverseTime; fun_prop⟩
def BridgeReversalStatement : Prop :=
  (∀ (δ : Duration) (y z : R3), (bridgeMeasure δ y z).map reversePath = bridgeMeasure δ z y) ∧
  ∀ p, standing p → ∀ y w, halfMinus p y w ↔ halfPlus p y (reversePath w)
def collisionBound (s : Spatial) (t : Duration) (C : ℝ) : Prop :=
  ∀ p, standing p → p.spatial = s → p.t = t → ∀ E, validTables p E → separated p E →
    ∀ i ∈ rows p E, ∀ j ∈ slots p E, ∀ k ∈ rows p E, k ≠ i →
    ∀ l ∈ slots p E, l ≠ j → ∀ z ∈ permitted p E k l,
    bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)
      {w | w ∈ widened p E i j ∧ collidesOn p z w univ} ≤
        ENNReal.ofReal (C*s.alpha0*t.val ^ (-(3/2) : ℝ)*D p ^ (-(1/4) : ℝ))
def CollisionReversalAssemblyStatement : Prop :=
  BridgeReversalStatement → HalfBorelStatement → ∀ s, bridgeSpatial s →
    ∀ t : Duration, t.val ≤ 1 → (∃ C > 0, halfCollisionBound s t C) → ∃ C > 0, collisionBound s t C
def CollisionNormalizationStatement : Prop :=
  ∀ s, bridgeSpatial s → ∀ t : Duration, t.val ≤ 1 → (∃ C > 0, collisionBound s t C) →
    ∃ Ct > 0, ∀ p, standing p → p.spatial = s → p.t = t → oneOpponent p Ct
def InsertionUnionStatement : Prop :=
  NearbyRowsStatement → ∀ p, standing p → ∀ Ct : ℝ, 0 ≤ Ct → oneOpponent p Ct → insertion p Ct

theorem slab_insertion (hSplit : SFLean.Full.Defs.Paths.EuclideanBridgeSplitStatement)
    (hResidual : ResidualThirdMomentStatement) (hEndpoint : EndpointExclusionStatement)
    (hTail : MeshTailStatement) (hInterval : IntervalCollisionStatement)
    (hHalf : FirstHalfCollisionStatement) (hReverse : BridgeReversalStatement)
    (hBorel : HalfBorelStatement) (hFull : CollisionReversalAssemblyStatement)
    (hNorm : CollisionNormalizationStatement) (hRows : NearbyRowsStatement)
    (hUnion : InsertionUnionStatement) : SlabInsertionStatement := by
  intro s hs t ht
  have hi := hInterval hSplit hResidual s hs t ht
  have hh := hHalf hEndpoint hTail s hs t ht hi
  have hf := hFull hReverse hBorel s hs t ht hh
  obtain ⟨Ct, hCt, hOpp⟩ := hNorm s hs t ht hf
  exact ⟨Ct, hCt, fun p hp hps hpt =>
    ⟨hOpp p hp hps hpt, hUnion hRows p hp Ct hCt.le (hOpp p hp hps hpt)⟩⟩

end SFLean.Full.NCRI.Local
