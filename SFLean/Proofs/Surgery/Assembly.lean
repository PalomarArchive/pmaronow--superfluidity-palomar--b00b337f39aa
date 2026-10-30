module

public import SFLean.Statements.Surgery.Nodes
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Chapter 7: complete conditional assembly of the L3 results
Source: `06-surgery.tex`, Lemmas 7.3–7.13 and Theorem 7.14, Steps 1–6.
Every writer obligation is an explicit hypothesis. The assembly uses the corrected
same-group contract V2, retaining the printed contract as an unproved finding.
The optional kernel and lattice bridges and the V1 test do not enter this algebraic implication.
-/
noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- Positivity of the finite matching weights preserves pointwise inequalities. -/
theorem matchingMean_mono (F : Fiber I J P) {f g : (I ≃ J) → ℝ} (h : ∀ τ, f τ ≤ g τ) :
    F.matchingMean f ≤ F.matchingMean g := by
  unfold Fiber.matchingMean
  exact Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (h τ) ENNReal.toReal_nonneg

/-- Constant multiples pass through the finite matching mean. -/
theorem matchingMean_const_mul (F : Fiber I J P) (c : ℝ) (f : (I ≃ J) → ℝ) :
    F.matchingMean (fun τ => c * f τ) = c * F.matchingMean f := by
  simp only [Fiber.matchingMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  ring

variable (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
variable (RM : RouteMap G Skel) (p : ComparisonData)

/-- Theorem 7.14, Steps 1–6: integrate the deterministic estimate against the actual matching law. -/
theorem fiber_same_group_from_pointwise
    (hExpansion : FiberFourTermExpansionStatement G D F RM p)
    (hPointwise : PointwiseSameGroupStatement G D RM) : FiberSameGroupStatementV2 G D F RM p := by
  intro hF hcmp hball hRc lam εmax crec Cch hlam hM hε hCch hrec hsmall a Γ Γ' h5c
  have hzm : 0 < (p.zlo : ℝ) := by exact_mod_cast hF.2.1.1
  have hzz : (p.zlo : ℝ) ≤ (p.zhi : ℝ) := by exact_mod_cast hF.2.1.2.1
  have hratio : 1 ≤ 2 * (p.zhi : ℝ) / p.zlo := by
    apply (le_div_iff₀ hzm).2
    linarith
  have hG : 1 ≤ p.G := one_le_pow₀ hratio
  have hR : 1 ≤ p.R := (le_max_right p.Rint 1).trans hcmp.1
  have hη : (p.ηloc : ℝ) ≤ 1/2 := by exact_mod_cast hcmp.2
  have hPoint := hPointwise hF.1.1 hF.1.2.1 hF.2.2.2
    p.R p.Rc p.G lam p.ηloc εmax crec Cch hR hRc hG hlam hM
    (NNReal.coe_nonneg _) hη hε hCch hrec hsmall
  have hlog : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hcrec : 0 < crec := by
    have hc := mul_nonneg hCch hε.le
    linarith
  have hε₀ : 0 < epsilon0 εmax crec := lt_min hε hcrec
  obtain ⟨hfinite, hsum⟩ := hExpansion hF hcmp hball a Γ Γ'
  have hmean := matchingMean_mono F (fun σ => (hPoint a σ Γ Γ' (h5c σ)).2)
  rw [matchingMean_const_mul] at hmean
  exact ⟨hε₀, hfinite, hsum.trans hmean⟩

/-- All fixed-fiber Chapter 7 conclusions follow from the named writer nodes. -/
theorem assemble
    (hA1 : NodeA1Statement G D)
    (hA1Index : NodeA1IndexStatement G D)
    (hA2Rate : NodeA2RateStatement G D)
    (hA2 : NodeA2Statement G D RM)
    (hA3 : NodeA3Statement G D)
    (hA4 : NodeA4Statement G D F RM)
    (hA5 : NodeA5Statement G D)
    (hA6 : NodeA6Statement G D RM)
    (hA7 : NodeA7Statement G D RM)
    (hA8 : NodeA8Statement)
    (hA9 : NodeA9Statement G D RM)
    (hA10 : NodeA10Statement G D RM)
    (hA11 : NodeA11Statement G D RM)
    (hA12 : NodeA12Statement)
    (hB1 : NodeB1Statement I P)
    (hB1Factor : NodeB1FactorStatement F)
    (hB2Split : NodeB2SplitStatement F)
    (hB2 : NodeB2Statement F)
    (hB3 : NodeB3Statement G D F p)
    (hB4 : NodeB4Statement G D F p)
    (hB5 : NodeB5Statement G D F RM p)
    (hB6 : NodeB6Statement F)
    (hB7 : NodeB7Statement G D F RM p)
    (hB8 : NodeB8Statement G D F p)
    (hB9 : NodeB9Statement G D F p)
    (hB10 : NodeB10Statement G D F RM p)
    (hB11 : NodeB11Statement G D F RM p)
    (hB12 : NodeB12Statement G D F RM p)
    (hB13 : NodeB13Statement G D F RM p) : SurgeryAlgebraStatement G D F RM p := by
  have hIndex := hA1Index hA1
  have hOutgoing := hA2 hIndex hA2Rate
  have hSectors := hA3 hA1 hIndex
  obtain ⟨hNear, hExact, hChecks, hCross1⟩ := hA4 hIndex
  have hFields := hA5 hIndex
  have hRelaxed := hA6 hFields hA8
  obtain ⟨hShared, hLabels⟩ := hA7 hRelaxed hA2Rate hA8
  have hIndicators := hA9 hFields
  have hPointwise := hA10 hExact hShared hLabels hIndicators hA8
  have hPointCross := hA11 hOutgoing hCross1 hA8
  have hFactor := hB1Factor hB1
  have hSplit := hB2Split hB1
  have hMeasure := hB2 hB1 hFactor hSplit
  have hInsertion1 := hB3 hSplit hFactor hMeasure
  have hInsertion2 := hB4 hInsertion1
  have hReverse1 := hB5 hSectors hInsertion1 hMeasure
  have hReverse := hB6 hB1 hSplit
  obtain ⟨hMasses, hSandwich⟩ := hB8 hNear hSectors hInsertion1 hInsertion2 hFactor
  have hFourIntegral := hB9 hMasses hSandwich hFactor
  have hFour := hB10 hA1.2 hMeasure hReverse hFourIntegral
  obtain ⟨hReverse2, hReverse3, hEasy, hL2⟩ := hB7 hIndex hOutgoing hMeasure hReverse1 hReverse hFour
  have hExact3 := hB11 hExact hChecks hFactor hInsertion1 hMeasure
  obtain ⟨hCross2, hCross⟩ := hB12 hCross1 hEasy hFour hExact3 hL2 hPointCross
  have hExpansion := hB13 hEasy hL2 hFour
  have hSame := fiber_same_group_from_pointwise G D F RM p hExpansion hPointwise
  exact ⟨⟨hInsertion1, hInsertion2⟩, ⟨hSectors, fun h => h⟩,
    ⟨hReverse1, hReverse2, hReverse3⟩, hEasy, ⟨hFourIntegral, hFour⟩, ⟨hExact, hChecks, hExact3⟩,
    hFields, hLabels, ⟨hCross1, hCross2, hCross, hA12⟩, hSame, hL2, hReverse⟩

/-- Lemma 7.3, extracted from the complete assembly. -/
theorem lem_surgery_insertion (h : SurgeryAlgebraStatement G D F RM p) : LemSurgeryInsertionStatement G D F p := h.1
/-- Lemma 7.4, extracted from the complete assembly. -/
theorem lem_surgery_sectors (h : SurgeryAlgebraStatement G D F RM p) : LemSurgerySectorsStatement G D F p := h.2.1
/-- Lemma 7.6, extracted from the complete assembly. -/
theorem lem_surgery_reverse (h : SurgeryAlgebraStatement G D F RM p) : LemSurgeryReverseStatement G D F RM p := h.2.2.1
/-- Lemma 7.7, extracted from the complete assembly. -/
theorem lem_surgery_easy (h : SurgeryAlgebraStatement G D F RM p) : LemSurgeryEasyStatement G D F RM p := h.2.2.2.1
/-- Lemma 7.8, extracted from the complete assembly. -/
theorem lem_surgery_four (h : SurgeryAlgebraStatement G D F RM p) : LemSurgeryFourStatement G D F RM p := h.2.2.2.2.1
/-- Lemma 7.9, extracted from the complete assembly. -/
theorem lem_surgery_exact (h : SurgeryAlgebraStatement G D F RM p) : LemSurgeryExactStatement G D F RM p := h.2.2.2.2.2.1
/-- Lemma 7.11, extracted from the complete assembly. -/
theorem lem_surgery_fields (h : SurgeryAlgebraStatement G D F RM p) : LemSurgeryFieldsStatement G D := h.2.2.2.2.2.2.1
/-- Lemma 7.12, extracted from the complete assembly. -/
theorem lem_surgery_labels (h : SurgeryAlgebraStatement G D F RM p) : LemSurgeryLabelsStatement G D RM := h.2.2.2.2.2.2.2.1
/-- Lemma 7.13, with its generic instantiated fourth part, extracted from the assembly. -/
theorem lem_surgery_cross (h : SurgeryAlgebraStatement G D F RM p) : LemSurgeryCrossStatement G D F RM p := h.2.2.2.2.2.2.2.2.1
/-- Theorem 7.14, Steps 1–6, corrected fixed-fiber conclusion extracted from the assembly. -/
theorem fiber_same_group (h : SurgeryAlgebraStatement G D F RM p) : FiberSameGroupStatementV2 G D F RM p := h.2.2.2.2.2.2.2.2.2.1
/-- Lemma 7.13(3), the cross-group fixed-fiber conclusion extracted from the assembly. -/
theorem fiber_cross_group (h : SurgeryAlgebraStatement G D F RM p) : FiberCrossGroupStatement G D F RM p := h.2.2.2.2.2.2.2.2.1.2.2.1
/-- Theorem 7.14, Step 1, its L² bound extracted from the assembly. -/
theorem density_l2 (h : SurgeryAlgebraStatement G D F RM p) : DensityL2Statement G D F RM p := h.2.2.2.2.2.2.2.2.2.2.1
/-- Lemma 7.6(2), its general reverse identity extracted from the assembly. -/
theorem reverse_density (h : SurgeryAlgebraStatement G D F RM p) : ReverseDensityStatement F := h.2.2.2.2.2.2.2.2.2.2.2

end SFLean.Surgery
