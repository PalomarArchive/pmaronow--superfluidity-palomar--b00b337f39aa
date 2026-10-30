module

public import SFLean.Full.NCRI.Local
public import SFLean.Full.NCRI.SupplyAssembly

@[expose] public section

/-! Two-level container adapters for Chapters 5–9. The probability law and every kernel are explicit. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.NCRI.Local

def standing (p : Parameters) : Prop :=
  geometric p.Ω ∧ bridgeSpatial p.spatial ∧ 1 ≤ p.N ∧
  shapeScale p.Ω ≤ (p.K.val : ℝ) ∧ 2 < D p ∧
  p.alpha ∈ Icc (p.spatial.alpha0/2) (2*p.spatial.alpha0) ∧ p.t.val ≤ 1 ∧
  (delta p).val < p.temperature.val⁻¹ ∧ scaleRestrictions p.spatial (D p) p.alpha p.t.val 60 ∧
  1 ≤ p.groups ∧ 1 ≤ p.perCell
def separated (p : Parameters) (E : Exposed p) : Prop :=
  (∀ i ∈ rows p E, ∀ k, k ≠ i → closeScale p.spatial (D p) < dist (E.1.1 i) (E.1.1 k)) ∧
  (∀ j ∈ slots p E, ∀ k, k ≠ j → closeScale p.spatial (D p) < dist (E.1.2 j) (E.1.2 k))
def validTables (p : Parameters) (E : Exposed p) : Prop :=
  (∀ v, (E.2.2.1 v).entries.Nodup ∧
    ((E.2.2.1 v).entries.length = p.groups*p.perCell ∨ (E.2.2.1 v).entries = [])) ∧
  (∀ v w, v ≠ w → Disjoint (E.2.2.1 v).entries.toFinset (E.2.2.1 w).entries.toFinset) ∧
  ∀ i ∈ rows p E, E.1.1 i ∈ cell (anchor p E i) ∧ anchor p E i ∈ active p
def ActiveCellsStatement : Prop :=
  ∀ p, geometric p.Ω → ∀ v : Cell,
    v ∈ active p ↔ interior (dilate (side p) p.Ω) 64 v
def HalfBorelStatement : Prop :=
  ∀ p, standing p → MeasurableSet {z : R3 × Path | halfMinus p z.1 z.2} ∧
    MeasurableSet {z : R3 × Path | halfPlus p z.1 z.2} ∧
    ∀ i j, MeasurableSet {z : Exposed p × Path | z.2 ∈ permitted p z.1 i j}
def AllocationBorelStatement : Prop :=
  ∀ p, standing p → (∀ i, MeasurableSet {s | eligible p s i}) ∧
    (∀ s, IsProbabilityMeasure (allocationLaw p s)) ∧
    (∀ A : Set (Allocation p), MeasurableSet A → Measurable (fun s => allocationLaw p s A)) ∧
    Measurable (expose p) ∧ MeasurableSet {z | selected p z}
def SlabMarginalStatement : Prop :=
  ∀ p, standing p → (configuration p.Ω p.N (side p) (r p)).Nonempty →
    IsProbabilityMeasure (ordinarySlab p) ∧ IsProbabilityMeasure (markedSlab p) ∧
    (ordinarySlab p).map (fun s => s.2.2) = slabLaw p.Ω p.N (side p) (r p) p.temperature (delta p) ∧
    ∀ᵐ z ∂markedSlab p, selected p z
def TablesStatement : Prop :=
  ∀ p, standing p → ∀ E, attained p E → validTables p E ∧ separated p E
def RetainedEligibilityStatement : Prop :=
  ∀ p, standing p → ∀ E, attained p E → ∀ π, matchesFrozen p E π →
    ∀ z, (∀ i ∈ rows p E, z i ∈ permitted p E i (π i)) →
    (∀ i ∉ rows p E, z i = frozenPath p E i) →
    ∀ i ∈ rows p E, eligible p (reconstruct p E π z).1 i
def FrozenEligibilityStatement : Prop :=
  ∀ p, standing p → ∀ w, selected p w → ∀ π, matchesFrozen p (expose p w) π →
    ∀ z, (∀ i ∉ rows p (expose p w), z i = frozenPath p (expose p w) i) →
    ∀ i ∉ rows p (expose p w),
      (eligible p (reconstruct p (expose p w) π z).1 i ↔ eligible p w.1 i)
def AllocationInvarianceStatement : Prop :=
  ∀ p, standing p → ∀ w, selected p w → ∀ π, matchesFrozen p (expose p w) π →
    ∀ z, (∀ i ∈ rows p (expose p w), z i ∈ permitted p (expose p w) i (π i)) →
    (∀ i ∉ rows p (expose p w), z i = frozenPath p (expose p w) i) →
    ∀ v, listChoices p (reconstruct p (expose p w) π z).1 v = listChoices p w.1 v
def EncodingStatement : Prop :=
  ∀ p, standing p → ∀ w, selected p w → reconstruct p (expose p w)
    (Equiv.ofBijective _ w.1.2.1.property) (pathOf p w.1) = w
def PermutationExtensionStatement : Prop :=
  ∀ p, standing p → ∀ E, attained p E → ∀ τ : Row p → Row p,
    Set.BijOn τ (rows p E) (slots p E) → ∃! π : Equiv.Perm (Row p),
      matchesFrozen p E π ∧ ∀ i ∈ rows p E, π i = τ i
def ReferenceFactorizationStatement : Prop :=
  ∀ p, standing p → ∃ ν : Measure (Exposed p),
    ∀ f : Exposed p × Marked p → ℝ≥0∞, Measurable f →
      (∫⁻ z, f (expose p z,z) ∂markedSlab p) =
        ∫⁻ E, ∫⁻ z, f (E,z) ∂matchingRaw p E ∂ν
def MatchingBorelStatement : Prop :=
  ∀ p, standing p → ∀ A : Set (Marked p), MeasurableSet A → Measurable (fun E => matchingRaw p E A)
def NormalizerFiniteStatement : Prop :=
  ∀ p, standing p → ∀ E, attained p E → Xi p E < ⊤
def NormalizerPositiveStatement : Prop :=
  ∀ p, standing p → (configuration p.Ω p.N (side p) (r p)).Nonempty →
    ∀ᵐ E ∂exposedLaw p, 0 < Xi p E ∧ Xi p E < ⊤
def ConditionalKernelStatement : Prop :=
  ∀ p, standing p → (∀ E, conditionalKernel p E = conditionalLaw p E) ∧
    ProbabilityTheory.IsMarkovKernel (conditionalKernel p)
def DisintegrationStatement : Prop :=
  ∀ p, standing p → (configuration p.Ω p.N (side p) (r p)).Nonempty →
    markedSlab p = (exposedLaw p).bind (conditionalKernel p) ∧
    ∀ᵐ E ∂exposedLaw p, ∀ᵐ z ∂conditionalKernel p E, expose p z = E
def HalfRangeStatement : Prop :=
  ∀ p y z w, halfMinus p y w → halfPlus p z w →
    ‖w 1-w 0‖ ≤ 40 ∧ ∀ s : Time, ‖w s-w 0‖ ≤ 60
def RetainedRangeStatement : Prop :=
  ∀ p, standing p → ∀ E, validTables p E → ∀ i ∈ rows p E, ∀ j ∈ slots p E,
    ∀ w ∈ permitted p E i j, ∀ s : Time,
      dist (w s) (center (anchor p E i)) ≤ 61 ∧ w s ∈ dilate (side p) p.Ω
def DistantAvoidanceStatement : Prop :=
  ∀ p, standing p → ∀ E, validTables p E → ∀ i ∈ rows p E, ∀ k ∈ rows p E,
    123 < cellDistance (anchor p E i) (anchor p E k) →
    ∀ j ∈ slots p E, ∀ l ∈ slots p E, ∀ w ∈ permitted p E i j, ∀ z ∈ permitted p E k l,
      ∀ s : Time, r p < dist (w s) (z s)
def NearbyRowsStatement : Prop :=
  ∀ p, standing p → ∀ E, validTables p E → ∀ i ∈ rows p E,
    ((rows p E).filter (fun k => cellDistance (anchor p E i) (anchor p E k) ≤ 123)).card ≤
      247^3*p.groups*p.perCell
def HalfProbabilitiesStatement : Prop :=
  ∀ p, standing p → (∀ E i j u, pMinus p E i u ≤ 1 ∧ pPlus p E j u ≤ 1) ∧
    (∀ i j, Measurable (fun z : Exposed p × R3 => pMinus p z.1 i z.2) ∧
      Measurable (fun z : Exposed p × R3 => pPlus p z.1 j z.2)) ∧
    ∀ i j, MeasurableSet {E | accessible p E i j}
def midpointMass (p : Parameters) (E : Exposed p) (i j : Row p) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity p.t (u-E.1.1 i))*
    ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity p.t (E.1.2 j-u))*pMinus p E i u*pPlus p E j u ∂leb
def MidpointFactorizationStatement : Prop :=
  ∀ p, standing p → ∀ E, validTables p E → ∀ i ∈ rows p E, ∀ j ∈ slots p E,
    rowKernel p E i j univ = midpointMass p E i j
def CrossedMassStatement : Prop :=
  ∀ p, standing p → ∀ E, validTables p E →
    (∀ i ∈ rows p E, ∀ j ∈ slots p E,
      rowKernel p E i j univ ≤ ENNReal.ofReal ((8*Real.pi*p.t.val) ^ (-(3/2) : ℝ))) ∧
    ∀ i ∈ rows p E, ∀ k ∈ rows p E, target (anchor p E i) (anchor p E k) →
    ∀ j ∈ slots p E, ∀ l ∈ slots p E, accessible p E i j → accessible p E k l →
      ENNReal.ofReal (lowerRowMass p.t.val) ≤ rowKernel p E i l univ
def oneOpponent (p : Parameters) (Ct : ℝ) : Prop :=
  ∀ E, validTables p E → separated p E → ∀ i ∈ rows p E, ∀ j ∈ slots p E,
    ENNReal.ofReal (lowerRowMass p.t.val) ≤ rowKernel p E i j univ →
    ∀ k ∈ rows p E, k ≠ i → ∀ l ∈ slots p E, l ≠ j → ∀ z ∈ permitted p E k l,
    rowKernel p E i j {w | ¬pass p E i k w z} ≤
      ENNReal.ofReal (Ct*D p ^ (-(1/4) : ℝ))*rowKernel p E i j univ
def insertion (p : Parameters) (Ct : ℝ) : Prop :=
  ∀ E, validTables p E → separated p E → ∀ τ : Row p → Row p, Set.BijOn τ (rows p E) (slots p E) →
    ∀ i ∈ rows p E, ENNReal.ofReal (lowerRowMass p.t.val) ≤ rowKernel p E i (τ i) univ →
    ∀ F ⊆ rows p E \ {i}, ∀ z : Row p → Path,
    (∀ k ∈ F, z k ∈ permitted p E k (τ k)) →
      ENNReal.ofReal (1-247^3*p.groups*p.perCell*Ct*D p ^ (-(1/4) : ℝ))*rowKernel p E i (τ i) univ ≤
        ∫⁻ w, ∏ k ∈ F, {w' | pass p E i k w' (z k)}.indicator 1 w ∂rowKernel p E i (τ i)
def SlabInsertionStatement : Prop :=
  ∀ s : Spatial, bridgeSpatial s → ∀ t : Duration, t.val ≤ 1 → ∃ Ct > 0,
    ∀ p, standing p → p.spatial = s → p.t = t → oneOpponent p Ct ∧ insertion p Ct
def SourceRowDisintegrationStatement : Prop :=
  ∀ p, standing p → (configuration p.Ω p.N (side p) (r p)).Nonempty → ∀ i : Row p,
    (∀ e, sourceRowKernel p i e = sourceRowLaw p i e) ∧
    ProbabilityTheory.IsMarkovKernel (sourceRowKernel p i) ∧ Measurable (sourceKey p i) ∧
    let μ := (markedSlab p).restrict {z | i ∈ rows p (expose p z)}
    μ.map (fun z => (sourceKey p i z,pathOf p z.1 i)) =
      (μ.map (sourceKey p i)).compProd (sourceRowKernel p i)
def SourceRateIdentityStatement : Prop :=
  ∀ p, standing p → (configuration p.Ω p.N (side p) (r p)).Nonempty → ∀ i : Row p,
    ∀ (g : SourceKey p → ℝ≥0∞) (f : Path → ℝ≥0∞), Measurable g → Measurable f →
    let μ := (markedSlab p).restrict {z | i ∈ rows p (expose p z)}
    (∫⁻ z, g (sourceKey p i z)*f (pathOf p z.1 i) ∂μ) =
      ∫⁻ e, g e*(∫⁻ w, f w ∂sourceRowKernel p i e) ∂μ.map (sourceKey p i)
def RowNormalizerStatement : Prop :=
  ∀ p, standing p → ∀ Ct : ℝ, 0 ≤ Ct → insertion p Ct →
    247^3*p.groups*p.perCell*Ct*D p ^ (-(1/4) : ℝ) ≤ 1/2 →
    ∀ E, validTables p E → separated p E →
    ∀ π : Equiv.Perm (Row p), matchesFrozen p E π →
    Set.BijOn π (rows p E) (slots p E) → ∀ i ∈ rows p E,
    ENNReal.ofReal (lowerRowMass p.t.val) ≤ rowKernel p E i (π i) univ →
    ∀ z : Row p → Path, (∀ k ∈ rows p E, k ≠ i → z k ∈ permitted p E k (π k)) →
    let e : SourceKey p := (E,(⟨π,π.bijective⟩,z))
    sourceRowRaw p i e ≤ bridgeMeasure (delta p) (E.1.1 i) (E.1.2 (π i)) ∧
    sourceRowRaw p i e univ ≠ ⊤ ∧
    lowerRowMass p.t.val/2 ≤ (sourceRowRaw p i e univ).toReal

/-- The finite Gibbs-coordinate identity used for the exact target block law. -/
def FiniteProductResamplingStatement : Prop :=
  ∀ {I X : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)] (A : Set (I → X)), MeasurableSet A →
    let ν := normalize ((Measure.pi μ).restrict A)
    ((Measure.pi μ).restrict A) univ ≠ 0 → ((Measure.pi μ).restrict A) univ ≠ ⊤ →
    ∀ i : I, ∀ f : (I → X) → ℝ≥0∞, Measurable f →
      (∫⁻ z, f z ∂ν) = ∫⁻ z, ∫⁻ w, f (Function.update z i w)
        ∂normalize ((μ i).restrict {w | Function.update z i w ∈ A}) ∂ν
def jointBound (p : Parameters) (H base : ℝ) : Prop :=
  ∀ A : Finset Cell, A ⊆ active p →
    ordinarySlab p {z | ∀ v ∈ A, ¬certificate p.spatial H (D p) p.alpha p.t.val v z.2.2} ≤
      ENNReal.ofReal (base^A.card)
def VulnerableTailStatement : Prop :=
  ∀ p, standing p → ∀ H base : ℝ, 0 < H → base ∈ Ioo 0 1 →
    deterministicSupply p.spatial H p.t.val (D p) → jointBound p H base →
    let q := 9*p.spatial.ell/(20*H)
    let mst := ⌊q*p.perCell/4⌋₊
    (p.groups : ℝ)*p.perCell ≤ p.spatial.ell*D p/2 → 16 ≤ q*p.perCell →
    ∀ a ∈ Finset.Icc 1 p.groups, ∀ b ∈ Finset.Icc 1 p.groups, ∀ A : Finset Cell,
    markedSlab p {z | A ⊆ vulnerable p mst a z ∪ vulnerable p mst b z} ≤
      ENNReal.ofReal ((base+2*Real.exp (-q*p.perCell/8))^A.card)

def PackageStatement : Prop :=
  ActiveCellsStatement ∧ HalfBorelStatement ∧ AllocationBorelStatement ∧ SlabMarginalStatement ∧
  TablesStatement ∧ RetainedEligibilityStatement ∧ FrozenEligibilityStatement ∧ AllocationInvarianceStatement ∧
  EncodingStatement ∧ PermutationExtensionStatement ∧ ReferenceFactorizationStatement ∧ MatchingBorelStatement ∧
  NormalizerFiniteStatement ∧ NormalizerPositiveStatement ∧ ConditionalKernelStatement ∧ DisintegrationStatement ∧
  HalfRangeStatement ∧ RetainedRangeStatement ∧ DistantAvoidanceStatement ∧ NearbyRowsStatement ∧
  HalfProbabilitiesStatement ∧ MidpointFactorizationStatement ∧ CrossedMassStatement ∧
  SlabInsertionStatement ∧ SourceRowDisintegrationStatement ∧ SourceRateIdentityStatement ∧
  RowNormalizerStatement ∧ FiniteProductResamplingStatement ∧ VulnerableTailStatement

theorem half_range : HalfRangeStatement := by
  intro p y z w hm hp
  let mid : Time := ⟨1/2, by norm_num, by norm_num⟩
  have hl := hm.2.1 mid (by norm_num [mid])
  have hr := hp.2.1 mid (by norm_num [mid])
  have hend : ‖w 1-w 0‖ ≤ 40 := by
    have h := norm_add_le (w 1-w mid) (w mid-w 0)
    rw [sub_add_sub_cancel, norm_sub_rev (w 1) (w mid)] at h
    linarith
  refine ⟨hend, ?_⟩
  intro s
  by_cases hs : s.val ≤ 1/2
  · exact (hm.2.1 s hs).trans (by norm_num)
  · have hh := hp.2.1 s (le_of_not_ge hs)
    have h := norm_add_le (w s-w 1) (w 1-w 0)
    rw [sub_add_sub_cancel] at h
    linarith

end SFLean.Full.NCRI.Local
