module

public import SFLean.W.THX001.SpectralLower
public import SFLean.W.THW019.TorusCompact
public import SFLean.W.THW003.Identification
public import SFLean.Full.Fix2.OP.Representation

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM03
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

theorem hilbert_norm_sq (g : Geometry) (j : ℕ) (u : HilbertJet g j) :
    ‖u‖ ^ 2 = ‖(jetEquiv g j u).1‖ ^ 2 + kinetic (jetEquiv g j u) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  rfl

theorem hilbert_closed_field {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) :
    SFLean.Full.Operators.IsClosedForm (hilbertForm g r j : Set (HilbertJet g j))
      (fun u => fieldEnergy W (jetEquiv g j u)) := by
  obtain ⟨M, hM0, hM⟩ := hW.2
  refine ⟨hilbertForm_closed g r j, ⟨hilbertForm g r j, rfl⟩, ?_,
    1 + (j : ℝ) * M, 1, 1 + (j : ℝ) * M, zero_lt_one, by positivity, ?_⟩
  · intro u hu v hv he
    apply (jetEquiv g j).injective
    exact SFLean.Full.W.THX001.form_scalar_injOn g r j univ true hu hv he
  · intro u _
    have hp := SFLean.Full.W.THX001.potential_le hW (fun x => (hM x).2)
      (jetEquiv g j u)
    have hp0 : 0 ≤ potential W (jetEquiv g j u) :=
      integral_nonneg fun X => mul_nonneg
        (Finset.sum_nonneg fun i _ => (hM (X i)).1) (sq_nonneg _)
    have hk := kinetic_nonneg (jetEquiv g j u)
    have hJM : 0 ≤ (j : ℝ) * M := mul_nonneg (Nat.cast_nonneg j) hM0
    have hn := hilbert_norm_sq g j u
    change 0 ≤ fieldEnergy W (jetEquiv g j u) + _ ∧
      ‖u‖ ^ 2 ≤ 1 * (fieldEnergy W (jetEquiv g j u) + _) ∧
      fieldEnergy W (jetEquiv g j u) + _ ≤ _
    simp only [SFLean.Full.W.THX001.scalar_jetEquiv, fieldEnergy]
    constructor
    · nlinarith [sq_nonneg ‖(jetEquiv g j u).1‖]
    · constructor <;> nlinarith

theorem hilbert_compact (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ) :
    SFLean.Full.Operators.HasCompactFormEmbedding
      (hilbertForm (.torus L) r j : Set (HilbertJet (.torus L) j)) := by
  refine ⟨hilbertForm (.torus L) r j, rfl, ?_⟩
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (scalarMap (.torus L) r j).toLinearMap (r := 1) zero_lt_one).mpr
  refine ⟨_, SFLean.Full.W.THW019.torus_compactEmbedding_of_identification
    SFLean.Full.W.THW003.TorusJetIdentificationStatement_holds L r j true, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  apply subset_closure
  refine ⟨jetEquiv (.torus L) j u, ⟨u.property, ?_⟩, rfl⟩
  have hn : ‖(u : HilbertJet (.torus L) j)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.norm_coe] using hu
  rw [← hilbert_norm_sq]
  nlinarith [norm_nonneg (u : HilbertJet (.torus L) j)]

theorem hilbert_physical_carrier (g : Geometry) (r : ℝ) (j : ℕ) :
    (SFLean.Full.Operators.physicalSpace
      (hilbertForm g r j : Set (HilbertJet g j)) : Set (Scalar g j)) =
      scalarCarrier g r j true := by
  have hscalar : SFLean.Full.Operators.scalar ''
      (hilbertForm g r j : Set (HilbertJet g j)) =
      Prod.fst '' formDomain g r j univ true := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨jetEquiv g j u, hu, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨liftJet u hu, (liftJet u hu).property,
        SFLean.Full.W.THX001.scalar_liftJet u hu⟩
  have hrange : Prod.fst '' formDomain g r j univ true =
      ((scalarMap g r j).range : Set (Scalar g j)) := by
    ext f
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨liftJet u hu, congrArg Prod.fst (jetEquiv_liftJet u hu)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨jetEquiv g j u, u.property, rfl⟩
  simp only [SFLean.Full.Operators.physicalSpace, Submodule.topologicalClosure_coe,
    hscalar, scalarCarrier, hrange, Submodule.span_eq]

theorem weak_basis_of_infinite (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ)
    (hinf : SFLean.Full.Operators.InfiniteFormDimensionStatement
      (hilbertForm (.torus L) r j : Set (HilbertJet (.torus L) j)))
    (W : Point → ℝ) (hW : boundedField W) :
    ∃ (a : ℕ → ℝ) (v : ℕ → Jet (.torus L) j),
      Monotone a ∧ Tendsto a atTop atTop ∧
      Orthonormal ℂ (fun k => (v k).1) ∧
      closure (Submodule.span ℂ (range (fun k => (v k).1)) :
        Set (Scalar (.torus L) j)) = scalarCarrier (.torus L) r j true ∧
      ∀ k, weakEigenvector (.torus L) r j W (a k) (v k) := by
  let D : Set (HilbertJet (.torus L) j) := hilbertForm (.torus L) r j
  let q := fun u => fieldEnergy W (jetEquiv (.torus L) j u)
  let b := fun v u => formPair W (jetEquiv (.torus L) j v) (jetEquiv (.torus L) j u)
  have hq := hilbert_closed_field (g := .torus L) (j := j) (r := r) hW
  have hb := SFLean.Full.W.THX001.hilbert_formPairLaws
    (g := .torus L) (j := j) (r := r) hW
  obtain ⟨c, _, R, hR, hRc, hRs, hRi, hRp⟩ :=
    SFLean.Full.Fix2.OP.positiveShiftedResolventV2 D q b hq hb (hilbert_compact L r j)
  obtain ⟨s, e, he⟩ := SFLean.Full.Fix2.OP.compactBasisEnumerationV2
    SFLean.Full.Operators.compactResolution D R hinf hRc hRs hRi hRp
  obtain ⟨u, hu⟩ :=
    SFLean.Full.Operators.Fix.Reuse.OPW063.ResolventToFormEigenfamilyStatement_holds
      D q b c R s e hq hb hR he
  have hs : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he.2.2.2.2.1, Eventually.of_forall he.2.2.1⟩
  have hi : Tendsto (fun k => (s k)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hs
  refine ⟨fun k => (s k)⁻¹ - c, fun k => jetEquiv (.torus L) j (u k),
    hu.2.2.2.1, ?_, hu.2.1, ?_, ?_⟩
  · simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) hi
  · have hc := congrArg (fun E : Submodule ℂ (Scalar (.torus L) j) =>
      (E : Set (Scalar (.torus L) j))) hu.2.2.1
    exact hc.trans (hilbert_physical_carrier (.torus L) r j)
  · intro k
    refine ⟨hu.1 k, ?_⟩
    intro v hv
    have hh := hu.2.2.2.2 k (liftJet v hv) (liftJet v hv).property
    change formPair W (jetEquiv (.torus L) j (liftJet v hv)) _ = _ at hh
    simpa only [jetEquiv_liftJet, SFLean.Full.W.THX001.scalar_liftJet,
      SFLean.Full.W.THX001.scalar_jetEquiv] using hh

end SFLean.Full.W.ARM03
