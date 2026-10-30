module

public import SFLean.Full.Contrib.CCAL67.Model
public import SFLean.W.ARM03.Hilbert
public import SFLean.W.THX003.CompactEmbedding
public import SFLean.W.ARM13.Minmax

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL67
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL67
open SFLean.Full.W.THW007

theorem mem_labelledForm (g : Geometry) (r : ℝ) (j : ℕ) (u : HilbertJet g j) :
    u ∈ labelledForm g r j ↔ jetEquiv g j u ∈ formDomain g r j univ false := Iff.rfl

theorem labelledForm_closed (g : Geometry) (r : ℝ) (j : ℕ) :
    IsClosed (labelledForm g r j : Set (HilbertJet g j)) :=
  isClosed_closure.preimage (jetEquiv g j).continuous

theorem labelledForm_image (g : Geometry) (r : ℝ) (j : ℕ) :
    jetEquiv g j '' (labelledForm g r j : Set (HilbertJet g j)) =
      formDomain g r j univ false := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hu
    refine ⟨(jetEquiv g j).symm u, ?_, (jetEquiv g j).apply_symm_apply u⟩
    change jetEquiv g j ((jetEquiv g j).symm u) ∈ formDomain g r j univ false
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu

theorem labelled_closed_field {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) :
    Operators.IsClosedForm (labelledForm g r j : Set (HilbertJet g j))
      (labelledEnergy g j W) := by
  obtain ⟨M, hM0, hM⟩ := hW.2
  refine ⟨labelledForm_closed g r j, ⟨labelledForm g r j, rfl⟩, ?_,
    1 + (j : ℝ) * M, 1, 1 + (j : ℝ) * M, zero_lt_one, by positivity, ?_⟩
  · intro u hu v hv he
    apply (jetEquiv g j).injective
    exact THX001.form_scalar_injOn g r j univ false hu hv he
  · intro u _
    have hp := THX001.potential_le hW (fun x => (hM x).2) (jetEquiv g j u)
    have hp0 : 0 ≤ potential W (jetEquiv g j u) :=
      integral_nonneg fun X => mul_nonneg
        (Finset.sum_nonneg fun i _ => (hM (X i)).1) (sq_nonneg _)
    have hk := kinetic_nonneg (jetEquiv g j u)
    have hJM : 0 ≤ (j : ℝ) * M := mul_nonneg (Nat.cast_nonneg j) hM0
    have hn := ARM03.hilbert_norm_sq g j u
    change 0 ≤ fieldEnergy W (jetEquiv g j u) + _ ∧
      ‖u‖ ^ 2 ≤ 1 * (fieldEnergy W (jetEquiv g j u) + _) ∧
      fieldEnergy W (jetEquiv g j u) + _ ≤ _
    simp only [THX001.scalar_jetEquiv, fieldEnergy]
    constructor
    · nlinarith [sq_nonneg ‖(jetEquiv g j u).1‖]
    · constructor <;> nlinarith

theorem labelled_pairLaws {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) :
    Operators.FormPairLaws (labelledForm g r j : Set (HilbertJet g j))
      (labelledPair g j W) (labelledEnergy g j W) := by
  refine ⟨fun u _ => THW005.formPair_self W _,
    fun u _ v _ => THX001.formPair_star W _ _, ?_, ?_⟩
  · intro u _ v _ w _
    dsimp only [labelledPair]
    rw [map_add]
    exact THW005.formPair_add_right hW _ _ _
  · intro c u _ v _
    dsimp only [labelledPair]
    rw [map_smul]
    exact THW005.formPair_smul_right W c _ _

theorem labelled_compact (g : Geometry) (hg : geometryValid g) (r : ℝ) (j : ℕ) :
    Operators.HasCompactFormEmbedding
      (labelledForm g r j : Set (HilbertJet g j)) := by
  refine ⟨labelledForm g r j, rfl, ?_⟩
  let s : labelledForm g r j →L[ℂ] Scalar g j :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction j) => Scalar g j) none).comp
      (labelledForm g r j).subtypeL
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    s.toLinearMap (r := 1) zero_lt_one).mpr
  refine ⟨_, THX003.CompactEmbeddingStatement_holds g hg r j false, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  apply subset_closure
  refine ⟨jetEquiv g j u, ⟨u.property, ?_⟩, rfl⟩
  have hn : ‖(u : HilbertJet g j)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.norm_coe] using hu
  rw [← ARM03.hilbert_norm_sq]
  nlinarith [norm_nonneg (u : HilbertJet g j)]

theorem labelled_physical_carrier (g : Geometry) (r : ℝ) (j : ℕ) :
    (Operators.physicalSpace (labelledForm g r j : Set (HilbertJet g j)) :
      Set (Scalar g j)) = scalarCarrier g r j false := by
  let s : labelledForm g r j →L[ℂ] Scalar g j :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction j) => Scalar g j) none).comp
      (labelledForm g r j).subtypeL
  have hscalar : Operators.scalar '' (labelledForm g r j : Set (HilbertJet g j)) =
      Prod.fst '' formDomain g r j univ false := by
    rw [← labelledForm_image g r j, image_image]
    rfl
  have hrange : Operators.scalar '' (labelledForm g r j : Set (HilbertJet g j)) =
      (s.range : Set (Scalar g j)) := by
    ext f
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.property, rfl⟩
  simp only [Operators.physicalSpace, Submodule.topologicalClosure_coe,
    scalarCarrier, ← hscalar, hrange, Submodule.span_eq]

theorem labelled_minmax_eq (g : Geometry) (r : ℝ) (j : ℕ) (W : Point → ℝ) (k : ℕ) :
    Operators.minmax Operators.scalar
      (labelledForm g r j : Set (HilbertJet g j)) (labelledEnergy g j W) k =
      minmaxOn (formDomain g r j univ false) (fieldEnergy W) k :=
  ARM13.minmax_equiv (jetEquiv g j).toLinearEquiv Operators.scalar Prod.fst
    (labelledEnergy g j W) (fieldEnergy W)
    (labelledForm g r j : Set (HilbertJet g j)) (formDomain g r j univ false)
    (fun _ => rfl) (fun _ => rfl) (labelledForm_image g r j) k

end SFLean.Full.W.CCAL67
