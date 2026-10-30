module

public import SFLean.W.DEDUP01.Spectral
public import SFLean.W.DEDUP12.Spectral

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID220
open SFLean.Full.Thermal.Energy SFLean.Full.W.THW007

def labelledForm (g : Geometry) (r : ℝ) (j : ℕ) : Submodule ℂ (Jet g j) :=
  (coreSubmodule g r j univ false).topologicalClosure

def labelledHilbertForm (g : Geometry) (r : ℝ) (j : ℕ) :
    Submodule ℂ (HilbertJet g j) :=
  (labelledForm g r j).comap (jetEquiv g j).toLinearMap

def labelledLift {g : Geometry} {r : ℝ} {j : ℕ} (u : Jet g j)
    (hu : u ∈ formDomain g r j univ false) : labelledHilbertForm g r j :=
  ⟨(jetEquiv g j).symm u, by
    change jetEquiv g j ((jetEquiv g j).symm u) ∈ formDomain g r j univ false
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu⟩

theorem jetEquiv_labelledLift {g : Geometry} {r : ℝ} {j : ℕ} (u : Jet g j)
    (hu : u ∈ formDomain g r j univ false) :
    jetEquiv g j (labelledLift u hu : HilbertJet g j) = u :=
  (jetEquiv g j).apply_symm_apply u

theorem scalar_labelledLift {g : Geometry} {r : ℝ} {j : ℕ} (u : Jet g j)
    (hu : u ∈ formDomain g r j univ false) :
    SFLean.Full.Operators.scalar (labelledLift u hu : HilbertJet g j) = u.1 :=
  congrArg Prod.fst (jetEquiv_labelledLift u hu)

theorem labelled_closed_field {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) :
    SFLean.Full.Operators.IsClosedForm
      (labelledHilbertForm g r j : Set (HilbertJet g j))
      (fun u => fieldEnergy W (jetEquiv g j u)) := by
  obtain ⟨M, hM0, hM⟩ := hW.2
  refine ⟨?_, ⟨labelledHilbertForm g r j, rfl⟩, ?_,
    1 + (j : ℝ) * M, 1, 1 + (j : ℝ) * M, zero_lt_one, by positivity, ?_⟩
  · exact (Submodule.isClosed_topologicalClosure _).preimage (jetEquiv g j).continuous
  · intro u hu v hv he
    apply (jetEquiv g j).injective
    exact SFLean.Full.W.THX001.form_scalar_injOn g r j univ false hu hv he
  · intro u _
    have hp := SFLean.Full.W.THX001.potential_le hW (fun x => (hM x).2)
      (jetEquiv g j u)
    have hp0 : 0 ≤ potential W (jetEquiv g j u) :=
      integral_nonneg fun X => mul_nonneg
        (Finset.sum_nonneg fun i _ => (hM (X i)).1) (sq_nonneg _)
    have hk := kinetic_nonneg (jetEquiv g j u)
    have hJM : 0 ≤ (j : ℝ) * M := mul_nonneg (Nat.cast_nonneg j) hM0
    have hn := SFLean.Full.W.ARM03.hilbert_norm_sq g j u
    change 0 ≤ fieldEnergy W (jetEquiv g j u) + _ ∧
      ‖u‖ ^ 2 ≤ 1 * (fieldEnergy W (jetEquiv g j u) + _) ∧
      fieldEnergy W (jetEquiv g j u) + _ ≤ _
    simp only [SFLean.Full.W.THX001.scalar_jetEquiv, fieldEnergy]
    constructor
    · nlinarith [sq_nonneg ‖(jetEquiv g j u).1‖]
    · constructor <;> nlinarith

theorem labelled_compact (g : Geometry) (hg : geometryValid g) (r : ℝ) (j : ℕ) :
    SFLean.Full.Operators.HasCompactFormEmbedding
      (labelledHilbertForm g r j : Set (HilbertJet g j)) := by
  let S : labelledHilbertForm g r j →L[ℂ] Scalar g j :=
    (PiLp.proj 2 (fun _ : Option (Direction j) => Scalar g j) none).comp
      (labelledHilbertForm g r j).subtypeL
  refine ⟨labelledHilbertForm g r j, rfl, ?_⟩
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    S.toLinearMap (r := 1) zero_lt_one).mpr
  refine ⟨_, SFLean.Full.W.THX003.CompactEmbeddingStatement_holds g hg r j false, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  apply subset_closure
  refine ⟨jetEquiv g j u, ⟨u.property, ?_⟩, rfl⟩
  have hn : ‖(u : HilbertJet g j)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.norm_coe] using hu
  rw [← SFLean.Full.W.ARM03.hilbert_norm_sq]
  nlinarith [norm_nonneg (u : HilbertJet g j)]

theorem labelled_physical_carrier (g : Geometry) (r : ℝ) (j : ℕ) :
    (SFLean.Full.Operators.physicalSpace
      (labelledHilbertForm g r j : Set (HilbertJet g j)) : Set (Scalar g j)) =
      scalarCarrier g r j false := by
  let S : labelledHilbertForm g r j →L[ℂ] Scalar g j :=
    (PiLp.proj 2 (fun _ : Option (Direction j) => Scalar g j) none).comp
      (labelledHilbertForm g r j).subtypeL
  have hscalar : SFLean.Full.Operators.scalar ''
      (labelledHilbertForm g r j : Set (HilbertJet g j)) =
      Prod.fst '' formDomain g r j univ false := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨jetEquiv g j u, hu, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨labelledLift u hu, (labelledLift u hu).property, scalar_labelledLift u hu⟩
  have hrange : Prod.fst '' formDomain g r j univ false =
      (S.range : Set (Scalar g j)) := by
    ext f
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨labelledLift u hu, scalar_labelledLift u hu⟩
    · rintro ⟨u, rfl⟩
      exact ⟨jetEquiv g j u, u.property, rfl⟩
  simp only [SFLean.Full.Operators.physicalSpace, Submodule.topologicalClosure_coe,
    hscalar, scalarCarrier, hrange, Submodule.span_eq]

end SFLean.Full.W.RESID220
