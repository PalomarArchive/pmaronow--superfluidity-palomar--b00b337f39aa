module

public import SFLean.Full.Torus.MassNodes

@[expose] public section

/-! Two-level split of widened insertion, P:3653–3715. Opponents are arbitrary permitted paths. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

def reverseTime (s : Time) : Time := ⟨1-s.val,by have := s.property.2; linarith,
  by have := s.property.1; linarith⟩
def reversePath (p : SlabParams) (ω : RowPath p) : RowPath p :=
  ⟨fun s => ω (reverseTime s),by unfold reverseTime; fun_prop⟩
def collidesOn (p : SlabParams) (η ω : RowPath p) (A : Set Time) : Prop :=
  ∃ s ∈ A, torusDistance (side p) (ω s) (η s) ≤ r p
def widened (p : SlabParams) (E : Exposed p) (i j : Row p) : Set (RowPath p) :=
  {ω | halfMinus p (E.1.1 i) ω ∧ halfPlus p (E.1.2 j) ω}
def PairChecksBorelStatement : Prop :=
  ∀ p, standing p → ∀ E i k,
    MeasurableSet {z : RowPath p × RowPath p | pass p E i k z.1 z.2}
def EndpointWindowsStatement : Prop :=
  ∀ p, standing p → ∀ E, separated p E → ∀ i ∈ rows p E, ∀ j ∈ slots p E,
    ∀ k ∈ rows p E, k ≠ i → ∀ l ∈ slots p E, l ≠ j →
    ∀ η ∈ permitted p E k l, ∀ ω ∈ widened p E i j,
      ¬ collidesOn p η ω (firstWindow p ∪ lastWindow p)
def prefixSize (β : Duration) (τ : ℝ) (b : ContainerPath 1) : ℝ :=
  sSup {x | ∃ s : Time, s.val ≤ τ/β.val ∧ x = ‖b s 0‖}
/-- Physical generator-Δ residual supremum moment; no fixed midpoint collision assertion. -/
def ResidualThirdMomentStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (β : Duration) (τ : ℝ), 0 < τ → τ ≤ β.val →
    (∫⁻ b, ENNReal.ofReal (prefixSize β τ b ^ 3)
      ∂normalizedEuclideanBridge 1 β 0 0) ≤ ENNReal.ofReal (C*τ^(3/2 : ℝ))
def intervalCollisionBound (C : ℝ) : Prop :=
  ∀ p, standing p → ∀ E, ValidTables p E → separated p E →
    ∀ i ∈ rows p E, ∀ j ∈ slots p E, ∀ k ∈ rows p E, k ≠ i →
    ∀ l ∈ slots p E, l ≠ j → ∀ η ∈ permitted p E k l,
    ∀ q < mt p, (D p)⁻¹/2 ≤ (q : ℝ)*p.t.val/mt p →
      (singleBridge p E i j) {ω | ω ∈ widened p E i j ∧ collidesOn p η ω (meshWindow p q)} ≤
        ENNReal.ofReal (C*r p^3*D p^(1/4 : ℝ) /
          (p.t.val^(3/2 : ℝ)*((q : ℝ)*p.t.val/mt p)^(3/2 : ℝ)))
/-- Position/residual independence, a random-radius ball, and its Gaussian density bound. -/
def IntervalCollisionStatement : Prop :=
  BridgeProjectionStatement → EuclideanBridgeSplitStatement → ResidualThirdMomentStatement →
  LocalChartStatement → HalfRangeStatement → ∃ C : ℝ, 0 < C ∧ intervalCollisionBound C
def MeshTailStatement : Prop :=
  ∀ (τ h : ℝ), 0 < τ → 0 < h → τ ≤ h/2 →
    (∑' k : ℕ, if ⌈h/(2*τ)⌉₊ ≤ k then ((k : ℝ)*τ)^(-3/2 : ℝ) else 0) ≤
      3*Real.sqrt 2/(τ*Real.sqrt h)
def halfCollisionBound (C : ℝ) : Prop :=
  ∀ p, standing p → ∀ E, ValidTables p E → separated p E →
    ∀ i ∈ rows p E, ∀ j ∈ slots p E, ∀ k ∈ rows p E, k ≠ i →
    ∀ l ∈ slots p E, l ≠ j → ∀ η ∈ permitted p E k l,
      (singleBridge p E i j) {ω | ω ∈ widened p E i j ∧
        collidesOn p η ω {s | s.val ≤ 1/2}} ≤
          ENNReal.ofReal (C*p.sc.α0*p.t.val^(-3/2 : ℝ)*D p^(-1/4 : ℝ))
def FirstHalfCollisionStatement : Prop :=
  EndpointWindowsStatement → MeshTailStatement →
  (∃ C : ℝ, 0 < C ∧ intervalCollisionBound C) →
    ∃ C : ℝ, 0 < C ∧ halfCollisionBound C
def BridgeReversalStatement : Prop :=
  ∀ p, standing p → ∀ E i j,
    (singleBridge p E i j).map (reversePath p) =
      ((torusBridge 1 (side p) (slabDuration p)
        (fun _ => representative p.N (side p) E.1.2 j)
        (fun _ => representative p.N (side p) E.1.1 i)).map
          (fun ω => particlePath 1 (side p) ω 0)) ∧
    ∀ ω, halfMinus p (E.1.1 i) ω ↔ halfPlus p (E.1.1 i) (reversePath p ω)
def collisionMassBound (C : ℝ) : Prop :=
  ∀ p, standing p → ∀ E, ValidTables p E → separated p E →
    ∀ i ∈ rows p E, ∀ j ∈ slots p E, ∀ k ∈ rows p E, k ≠ i →
    ∀ l ∈ slots p E, l ≠ j → ∀ η ∈ permitted p E k l,
      (singleBridge p E i j) {ω | ω ∈ widened p E i j ∧ collidesOn p η ω univ} ≤
        ENNReal.ofReal (C*p.sc.α0*p.t.val^(-3/2 : ℝ)*D p^(-1/4 : ℝ))
def CollisionReversalAssemblyStatement : Prop :=
  BridgeReversalStatement → HalfEventsBorelStatement →
  (∃ C : ℝ, 0 < C ∧ halfCollisionBound C) →
    ∃ C : ℝ, 0 < C ∧ collisionMassBound C
def OneOpponentAt (p : SlabParams) (Ct : ℝ) : Prop :=
  ∀ E, ValidTables p E → separated p E →
    ∀ i ∈ rows p E, ∀ j ∈ slots p E,
      ENNReal.ofReal (zminus p) ≤ rowKernel p E i j univ →
      ∀ k ∈ rows p E, k ≠ i → ∀ l ∈ slots p E, l ≠ j →
      ∀ η ∈ permitted p E k l,
        rowKernel p E i j {ω | ¬ pass p E i k ω η} ≤
          ENNReal.ofReal (Ct*D p^(-1/4 : ℝ))*rowKernel p E i j univ
def InsertionAt (p : SlabParams) (Ct : ℝ) : Prop :=
  ∀ E, ValidTables p E → separated p E →
    ∀ σ : Row p → Row p, Set.BijOn σ (rows p E) (slots p E) →
    ∀ i ∈ rows p E, ENNReal.ofReal (zminus p) ≤ rowKernel p E i (σ i) univ →
    ∀ F ⊆ rows p E \ {i}, ∀ ω : Row p → RowPath p,
      (∀ k ∈ F, ω k ∈ permitted p E k (σ k)) →
      ENNReal.ofReal (1-247^3*p.m*p.M*Ct*D p^(-1/4 : ℝ))*rowKernel p E i (σ i) univ ≤
        ∫⁻ η, ∏ k ∈ F, {η' | pass p E i k η' (ω k)}.indicator 1 η ∂rowKernel p E i (σ i)
def CollisionNormalizationStatement : Prop :=
  (∃ C : ℝ, 0 < C ∧ collisionMassBound C) →
    ∀ α0 : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∃ Ct > 0,
      ∀ p, standing p → p.sc.α0 = α0 → p.t.val = t → OneOpponentAt p Ct
def InsertionUnionStatement : Prop :=
  PairChecksBorelStatement → NearbyRowsStatement →
  ∀ p, standing p → ∀ Ct ≥ (0 : ℝ), OneOpponentAt p Ct → InsertionAt p Ct
def SlabInsertionStatement : Prop :=
  ∀ α0 : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∃ Ct > 0,
    ∀ p, standing p → p.sc.α0 = α0 → p.t.val = t → OneOpponentAt p Ct ∧ InsertionAt p Ct

theorem assemble_insertion (hproj : BridgeProjectionStatement) (hsplit : EuclideanBridgeSplitStatement)
    (hres : ResidualThirdMomentStatement) (hchart : LocalChartStatement)
    (hend : EndpointWindowsStatement) (htail : MeshTailStatement)
    (hint : IntervalCollisionStatement) (hhalf : FirstHalfCollisionStatement)
    (hrev : BridgeReversalStatement) (hb : HalfEventsBorelStatement)
    (hfull : CollisionReversalAssemblyStatement) (hnorm : CollisionNormalizationStatement)
    (hcheck : PairChecksBorelStatement) (hrows : NearbyRowsStatement)
    (hunion : InsertionUnionStatement) : SlabInsertionStatement := by
  have hi := hint hproj hsplit hres hchart half_range
  have hf := hfull hrev hb (hhalf hend htail hi)
  intro α0 t ht
  obtain ⟨Ct,hCt,hopp⟩ := hnorm hf α0 t ht
  exact ⟨Ct,hCt,fun p hs hα ht' =>
    ⟨hopp p hs hα ht',hunion hcheck hrows p hs Ct hCt.le (hopp p hs hα ht')⟩⟩

end SFLean.Full.Torus
