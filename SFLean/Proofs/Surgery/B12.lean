module

public import SFLean.Proofs.Surgery.B12_Mean
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Lemma 7.13(2),(3): cross-group estimates on a fiber

Source: `06-surgery.tex`, lines 492–523. All dependencies are exactly
the explicit arguments of the frozen node contract.
-/

noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal Classical

namespace SFLean.Surgery

variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

namespace B12

theorem cross_part2 (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData)
    (hCross : LemSurgeryCrossPart1Statement G D RM)
    (hEasy : LemSurgeryEasyStatement G D F RM p)
    (hFour : FourMatchingsStatement G D F RM p)
    (hExact : LemSurgeryExactPart3Statement G D F RM p) :
    LemSurgeryCrossPart2Statement G D F RM p := by
  intro hF hcmp hball a b hab u v Γ Γ'
  obtain ⟨hdis, hcomm, hinv⟩ := hCross a b hab u v
  have hu : ∀ σ Γ, u.R RM (ract σ v.perm) Γ = u.R RM σ Γ :=
    fun σ => (hinv σ).2.2.2.1
  have hv : ∀ σ Γ', v.R RM (ract σ u.perm) Γ' = v.R RM σ Γ' :=
    fun σ => (hinv σ).2.2.2.2.2.2.2
  have hconj : conjugate u.perm v.perm = u.perm := by
    unfold conjugate
    rw [← hcomm]
    simp [mul_assoc]
  let M := F.mean (fun σ _ => u.R RM σ Γ * v.R RM σ Γ')
  have hfinite : ∀ σ, u.R RM σ Γ * v.R RM σ Γ' ≠ ⊤ :=
    fun σ => ENNReal.mul_ne_top (rate_ne_top u RM σ Γ) (rate_ne_top v RM σ Γ')
  have hM : M ≠ ⊤ := mean_matching_ne_top F hF.1.2.2 _ hfinite
  have hMreal : M.toReal =
      F.matchingMean (fun σ => (u.R RM σ Γ).toReal * (v.R RM σ Γ').toReal) := by
    rw [mean_matching_toReal F hF.1.2.2 _ hfinite]
    simp only [ENNReal.toReal_mul]
  obtain ⟨hio, hoi, hoo⟩ := hEasy hF a b u v Γ Γ'
  simp only [hv] at hio
  simp only [hu] at hoi
  have hbound := hFour hF hcmp hball a b u v Γ Γ'
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdis] at hbound
  simp only [card_empty, pow_zero, one_mul, hconj, hu, hv] at hbound
  let L := encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))
  have hη : (p.ηloc : ℝ) ≤ 1/2 := by exact_mod_cast hcmp.2
  have hL : 0 ≤ L := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have hLM : ENNReal.ofReal L * M ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  have hcc : F.ip (incoming D F RM u Γ) (incoming D F RM v Γ') ≠ ⊤ :=
    ne_top_of_le_ne_top hLM hbound
  have hreal := ENNReal.toReal_mono hLM hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL, hMreal] at hreal
  refine ⟨⟨hcc, hio.trans_ne hM, hoi.trans_ne hM, hoo.trans_ne hM⟩, ?_, ?_⟩
  · unfold signedPair
    rw [hio, hoi, hoo, hMreal]
    change _ ≤ (L-1) * _
    nlinarith only [hreal]
  · intro hJ
    have hex := (hExact hF.1 hF.2.1 hF.2.2.1.1 hF.2.2.1.2.1
      hF.2.2.1.2.2.1 hF.2.2.2 hcmp.1 a b u v hJ).2 Γ Γ'
    simp only [hu, hv] at hex
    unfold signedPair
    rw [hex, hio, hoi, hoo]
    ring

theorem cross_group (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData)
    (hPair : LemSurgeryCrossPart2Statement G D F RM p)
    (hPoint : PointwiseCrossGroupStatement G D RM) :
    FiberCrossGroupStatement G D F RM p := by
  intro hF hcmp hball Cch a b hab Γ Γ' h5c
  have hη : (p.ηloc : ℝ) ≤ 1/2 := by exact_mod_cast hcmp.2
  have hpoint := fun σ => hPoint hF.1.2.1 hF.2.2.2 p.R p.Rc p.ηloc Cch
    (NNReal.coe_nonneg _) hη a b σ Γ Γ' (h5c σ)
  refine ⟨fun u v => (hPair hF hcmp hball a b hab u v Γ Γ').1,
    fun σ => (hpoint σ).1, ?_, ?_⟩
  · calc
      (∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D b,
          signedPair D F RM u v Γ Γ') ≤
          ∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D b,
            (encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))-1) *
              F.matchingMean (fun σ => (u.R RM σ Γ).toReal * (v.R RM σ Γ').toReal) := by
        apply Finset.sum_le_sum
        intro u _
        apply Finset.sum_le_sum
        intro v _
        exact (hPair hF hcmp hball a b hab u v Γ Γ').2.1
      _ = ∑ u : LabeledRoute G D a, F.matchingMean (fun σ =>
          ∑ v : LabeledRoute G D b,
            (encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))-1) *
              ((u.R RM σ Γ).toReal * (v.R RM σ Γ').toReal)) := by
        apply Finset.sum_congr rfl
        intro u _
        simp_rw [← matchingMean_const_mul]
        exact matchingMean_sum F _
      _ = F.matchingMean (fun σ =>
          ∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D b,
            (encounterLoss p.ηloc (JR p.R (some u.1.toRoute) (some v.1.toRoute))-1) *
              ((u.R RM σ Γ).toReal * (v.R RM σ Γ').toReal)) := matchingMean_sum F _
      _ ≤ F.matchingMean (fun σ =>
          encounterLoss p.ηloc
            (JR p.R (RM.route (bad D a σ) Γ) (RM.route (bad D b σ) Γ'))-1) := by
        apply matchingMean_mono
        intro σ
        simpa only [mul_assoc] using (hpoint σ).2.1
  · exact matchingMean_mono F (fun σ => (hpoint σ).2.2)

end B12

/-- Lemma 7.13(2),(3), with precisely the frozen dependency arguments. -/
theorem node_b12 (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : NodeB12Statement G D F RM p := by
  intro hCross hEasy hFour hExact _hL2 hPoint
  have hPair := B12.cross_part2 G D F RM p hCross hEasy hFour hExact
  exact ⟨hPair, B12.cross_group G D F RM p hPair hPoint⟩

end SFLean.Surgery
