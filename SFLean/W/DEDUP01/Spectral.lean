module

public import SFLean.W.ARM03.Hilbert
public import SFLean.W.THX003.CompactEmbedding

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP01
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

theorem hilbert_compact (g : Geometry) (hg : geometryValid g) (r : ℝ) (j : ℕ) :
    SFLean.Full.Operators.HasCompactFormEmbedding
      (hilbertForm g r j : Set (HilbertJet g j)) := by
  refine ⟨hilbertForm g r j, rfl, ?_⟩
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (scalarMap g r j).toLinearMap (r := 1) zero_lt_one).mpr
  refine ⟨_, SFLean.Full.W.THX003.CompactEmbeddingStatement_holds g hg r j true, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  apply subset_closure
  refine ⟨jetEquiv g j u, ⟨u.property, ?_⟩, rfl⟩
  have hn : ‖(u : HilbertJet g j)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.norm_coe] using hu
  rw [← SFLean.Full.W.ARM03.hilbert_norm_sq]
  nlinarith [norm_nonneg (u : HilbertJet g j)]

theorem weak_basis_of_infinite (g : Geometry) (hg : geometryValid g) (r : ℝ) (j : ℕ)
    (hinf : SFLean.Full.Operators.InfiniteFormDimensionStatement
      (hilbertForm g r j : Set (HilbertJet g j)))
    (W : Point → ℝ) (hW : boundedField W) :
    ∃ (a : ℕ → ℝ) (v : ℕ → Jet g j),
      Monotone a ∧ Tendsto a atTop atTop ∧
      Orthonormal ℂ (fun k => (v k).1) ∧
      closure (Submodule.span ℂ (range (fun k => (v k).1)) :
        Set (Scalar g j)) = scalarCarrier g r j true ∧
      ∀ k, weakEigenvector g r j W (a k) (v k) := by
  let D : Set (HilbertJet g j) := hilbertForm g r j
  let q := fun u => fieldEnergy W (jetEquiv g j u)
  let b := fun v u => formPair W (jetEquiv g j v) (jetEquiv g j u)
  have hq := SFLean.Full.W.ARM03.hilbert_closed_field (g := g) (j := j) (r := r) hW
  have hb := SFLean.Full.W.THX001.hilbert_formPairLaws (g := g) (j := j) (r := r) hW
  obtain ⟨c, _, R, hR, hRc, hRs, hRi, hRp⟩ :=
    SFLean.Full.Fix2.OP.positiveShiftedResolventV2 D q b hq hb (hilbert_compact g hg r j)
  obtain ⟨s, e, he⟩ := SFLean.Full.Fix2.OP.compactBasisEnumerationV2
    SFLean.Full.Operators.compactResolution D R hinf hRc hRs hRi hRp
  obtain ⟨u, hu⟩ :=
    SFLean.Full.Operators.Fix.Reuse.OPW063.ResolventToFormEigenfamilyStatement_holds
      D q b c R s e hq hb hR he
  have hs : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he.2.2.2.2.1, Eventually.of_forall he.2.2.1⟩
  have hi : Tendsto (fun k => (s k)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hs
  refine ⟨fun k => (s k)⁻¹ - c, fun k => jetEquiv g j (u k),
    hu.2.2.2.1, ?_, hu.2.1, ?_, ?_⟩
  · simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) hi
  · have hc := congrArg (fun E : Submodule ℂ (Scalar g j) =>
      (E : Set (Scalar g j))) hu.2.2.1
    exact hc.trans (SFLean.Full.W.ARM03.hilbert_physical_carrier g r j)
  · intro k
    refine ⟨hu.1 k, ?_⟩
    intro v hv
    have hh := hu.2.2.2.2 k (liftJet v hv) (liftJet v hv).property
    change formPair W (jetEquiv g j (liftJet v hv)) _ = _ at hh
    simpa only [jetEquiv_liftJet, SFLean.Full.W.THX001.scalar_liftJet,
      SFLean.Full.W.THX001.scalar_jetEquiv] using hh

end SFLean.Full.W.DEDUP01
