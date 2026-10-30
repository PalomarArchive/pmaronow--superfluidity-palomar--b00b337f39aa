module

public import SFLean.W.CRM11.Domain

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CRM11
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

theorem distinguished_closedForm (g : Geometry) (r : ℝ) (n : ℕ) :
    SFLean.Full.Operators.IsClosedForm
      (distinguishedHilbert g r n : Set (HilbertJet g (n+1)))
      SFLean.Full.Operators.kinetic := by
  refine ⟨distinguishedHilbert_closed g r n, ⟨distinguishedHilbert g r n, rfl⟩,
    ?_, 1, 1, 1, zero_lt_one, zero_lt_one, ?_⟩
  · intro u hu v hv he
    apply (jetEquiv g (n+1)).injective
    exact THX001.form_scalar_injOn g r (n+1) univ false
      ((mem_distinguishedHilbert g r n u).mp hu).1
      ((mem_distinguishedHilbert g r n v).mp hv).1 he
  · intro u _
    have hn := SFLean.Full.Operators.jetNorm (H := Scalar g (n+1))
      (ι := Direction (n+1)) u
    have hk := SFLean.Full.Operators.kinetic_nonnegative u
    simp only [one_mul]
    constructor
    · exact add_nonneg hk (sq_nonneg _)
    · constructor <;> linarith

theorem distinguished_compact (g : Geometry) (hg : geometryValid g) (r : ℝ) (n : ℕ) :
    SFLean.Full.Operators.HasCompactFormEmbedding
      (distinguishedHilbert g r n : Set (HilbertJet g (n+1))) := by
  refine ⟨distinguishedHilbert g r n, rfl, ?_⟩
  let J : distinguishedHilbert g r n →L[ℂ] Scalar g (n+1) :=
    (PiLp.proj 2 (fun _ : Option (Direction (n+1)) => Scalar g (n+1)) none).comp
      (distinguishedHilbert g r n).subtypeL
  change IsCompactOperator J
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    J.toLinearMap (r := 1) zero_lt_one).mpr
  refine ⟨_, THX003.CompactEmbeddingStatement_holds g hg r (n+1) false, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  apply subset_closure
  refine ⟨jetEquiv g (n+1) u,
    ⟨((mem_distinguishedHilbert g r n u).mp u.property).1, ?_⟩, rfl⟩
  have hn : ‖(u : HilbertJet g (n+1))‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.norm_coe] using hu
  rw [← ARM03.hilbert_norm_sq]
  nlinarith [norm_nonneg (u : HilbertJet g (n+1))]

theorem distinguished_infinite (g : Geometry) (hg : geometryValid g) (r : ℝ)
    (n : ℕ) (hn : nonzeroSector g r (n+1)) :
    SFLean.Full.Operators.InfiniteFormDimensionStatement
      (distinguishedHilbert g r n : Set (HilbertJet g (n+1))) := by
  intro k
  obtain ⟨E, hfd, hrank, hE, hi⟩ :=
    DEDUP01.infinite_form g hg r (n+1) (Nat.succ_pos n) hn k
  refine ⟨E, hfd, hrank, ?_, hi⟩
  intro u hu
  apply (mem_distinguishedHilbert g r n u).mpr
  exact bosonic_subset_distinguished g hg r n (hE hu)

theorem distinguished_physical_carrier (g : Geometry) (r : ℝ) (n : ℕ) :
    (SFLean.Full.Operators.physicalSpace
      (distinguishedHilbert g r n : Set (HilbertJet g (n+1))) : Set (Scalar g (n+1))) =
      closure (Prod.fst '' distinguishedDomain g r n) := by
  have hscalar : SFLean.Full.Operators.scalar ''
      (distinguishedHilbert g r n : Set (HilbertJet g (n+1))) =
        Prod.fst '' distinguishedDomain g r n := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨jetEquiv g (n+1) u, (mem_distinguishedHilbert g r n u).mp hu, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨(jetEquiv g (n+1)).symm u, ?_, ?_⟩
      · apply (mem_distinguishedHilbert g r n _).mpr
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu
      · exact congrArg Prod.fst ((jetEquiv g (n+1)).apply_symm_apply u)
  let S := (distinguishedSubmodule g r n).map
    (LinearMap.fst ℂ (Scalar g (n+1)) (Direction (n+1) → Scalar g (n+1)))
  have hS : (S : Set (Scalar g (n+1))) = Prod.fst '' distinguishedDomain g r n := by
    ext f
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (mem_distinguishedSubmodule g r n u).mp hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (mem_distinguishedSubmodule g r n u).mpr hu, rfl⟩
  simp only [SFLean.Full.Operators.physicalSpace, Submodule.topologicalClosure_coe,
    hscalar, ← hS, Submodule.span_eq]

theorem distinguished_basis (g : Geometry) (hg : geometryValid g) (r : ℝ) (n : ℕ)
    (hn : nonzeroSector g r (n+1)) :
    ∃ (E : ℕ → ℝ) (v : ℕ → Jet g (n+1)),
      Monotone E ∧ Tendsto E atTop atTop ∧
      Orthonormal ℂ (fun k => (v k).1) ∧
      closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g (n+1))) =
        closure (Prod.fst '' distinguishedDomain g r n) ∧
      ∀ k, v k ∈ distinguishedDomain g r n ∧ ∀ u ∈ distinguishedDomain g r n,
        formPair (fun _ => 0) u (v k) = (E k : ℂ) * inner ℂ u.1 (v k).1 := by
  let D : Set (HilbertJet g (n+1)) := distinguishedHilbert g r n
  have hq := distinguished_closedForm g r n
  have hb := SFLean.Full.Operators.kineticPairLaws D
  obtain ⟨c, _, R, hR, hRc, hRs, hRi, hRp⟩ :=
    SFLean.Full.Fix2.OP.positiveShiftedResolventV2 D
      SFLean.Full.Operators.kinetic SFLean.Full.Operators.kineticPair hq hb
      (distinguished_compact g hg r n)
  obtain ⟨s, e, he⟩ := SFLean.Full.Fix2.OP.compactBasisEnumerationV2
    SFLean.Full.Operators.compactResolution D R (distinguished_infinite g hg r n hn)
      hRc hRs hRi hRp
  obtain ⟨u, hu⟩ :=
    SFLean.Full.Operators.Fix.Reuse.OPW063.ResolventToFormEigenfamilyStatement_holds
      D SFLean.Full.Operators.kinetic SFLean.Full.Operators.kineticPair c R s e hq hb hR he
  have hs : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he.2.2.2.2.1, Eventually.of_forall he.2.2.1⟩
  have hi : Tendsto (fun k => (s k)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hs
  refine ⟨fun k => (s k)⁻¹ - c, fun k => jetEquiv g (n+1) (u k),
    hu.2.2.2.1, ?_, hu.2.1, ?_, ?_⟩
  · simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) hi
  · have hc := congrArg (fun S : Submodule ℂ (Scalar g (n+1)) =>
        (S : Set (Scalar g (n+1)))) hu.2.2.1
    exact hc.trans (distinguished_physical_carrier g r n)
  · intro k
    refine ⟨(mem_distinguishedHilbert g r n _).mp (hu.1 k), ?_⟩
    intro v hv
    have hvD : (jetEquiv g (n+1)).symm v ∈ D := by
      apply (mem_distinguishedHilbert g r n _).mpr
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hv
    have hh := hu.2.2.2.2 k ((jetEquiv g (n+1)).symm v) hvD
    have hvback := (jetEquiv g (n+1)).apply_symm_apply v
    have hpair : formPair (fun _ => 0) v (jetEquiv g (n+1) (u k)) =
        SFLean.Full.Operators.kineticPair ((jetEquiv g (n+1)).symm v) (u k) := by
      conv_lhs => rw [← hvback]
      simp only [formPair, particleSum, Finset.sum_const_zero, Complex.ofReal_zero,
        zero_mul, integral_zero, sub_zero]
      rfl
    rw [hpair]
    simpa only [THX001.scalar_jetEquiv, hvback] using hh

theorem DistinguishedBasisStatement_holds :
    SFLean.Full.Contrib.CRM.DistinguishedBasisStatement := by
  intro p hp n hn
  exact distinguished_basis p.geometry hp.1 (radius p) n hn

end SFLean.Full.W.CRM11
