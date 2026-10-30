module

public import SFLean.Full.Contrib.CFD23.Model
public import SFLean.W.DEDUP01.Basis
public import SFLean.W.DEDUP12.Spectral
public import SFLean.W.THW039.Domain

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD23
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.CFD23
open SFLean.Full.W.THW007

theorem projectedForm_subset_labelled (g : Geometry) (r : ℝ) (n : ℕ) (b : Bool) :
    (projectedForm g r n b : Set (Jet g (n+1))) ⊆ formDomain g r (n+1) univ false := by
  cases b
  · exact fun _ hu => hu.1
  · exact bosonicDomain_subset_labelled g r (n+1) univ

theorem bosonic_subset_projectedForm (g : Geometry) (r : ℝ) (n : ℕ) (b : Bool) :
    formDomain g r (n+1) univ true ⊆ (projectedForm g r n b : Set (Jet g (n+1))) := by
  cases b
  · intro u hu
    refine ⟨bosonicDomain_subset_labelled g r (n+1) univ hu, fun π => ?_⟩
    exact (SFLean.Full.W.ARM11.oldLabel_invariant_iff _ π).mpr
      (SFLean.Full.W.THW079.scalar_permutation_invariant g r (n+1) univ u hu _)
  · exact Subset.rfl

theorem projectedForm_closed (g : Geometry) (r : ℝ) (n : ℕ) (b : Bool) :
    IsClosed (projectedForm g r n b : Set (Jet g (n+1))) := by
  cases b
  · change IsClosed (formDomain g r (n+1) univ false ∩
      {u | ∀ π : Equiv.Perm (Fin n),
        (fun Y => u.1 (Fin.cons (Y 0) (fun i => Fin.tail Y (π i)))) =ᵐ[configLaw g (n+1)] u.1})
    apply (formDomain_closed g r (n+1) univ false).inter
    simp only [SFLean.Full.W.ARM11.oldLabel_invariant_iff, ofPred_forall]
    exact isClosed_iInter fun π => isClosed_eq
      ((SFLean.Full.W.THW079.permutationCLM g
        (SFLean.Full.W.ARM.fixZero n π)).continuous.comp continuous_fst) continuous_fst
  · exact formDomain_closed g r (n+1) univ true

def projectedHilbert (g : Geometry) (r : ℝ) (n : ℕ) (b : Bool) :
    Submodule ℂ (HilbertJet g (n+1)) :=
  (projectedForm g r n b).comap (jetEquiv g (n+1)).toLinearMap

theorem projectedHilbert_closed (g : Geometry) (r : ℝ) (n : ℕ) (b : Bool) :
    IsClosed (projectedHilbert g r n b : Set (HilbertJet g (n+1))) :=
  (projectedForm_closed g r n b).preimage (jetEquiv g (n+1)).continuous

theorem projectedHilbert_infinite (g : Geometry) (hg : geometryValid g)
    (r : ℝ) (n : ℕ) (b : Bool) (hne : nonzeroSector g r (n+1)) :
    SFLean.Full.Operators.InfiniteFormDimensionStatement
      (projectedHilbert g r n b : Set (HilbertJet g (n+1))) := by
  intro k
  obtain ⟨E, hE, hdim, hsub, hinj⟩ :=
    SFLean.Full.W.DEDUP01.infinite_form g hg r (n+1) (Nat.succ_pos _) hne k
  exact ⟨E, hE, hdim, fun u hu => bosonic_subset_projectedForm g r n b (hsub hu), hinj⟩

theorem projectedHilbert_closed_field {g : Geometry} {r : ℝ} {n : ℕ} {b : Bool}
    {W : Point → ℝ} (hW : boundedField W) :
    SFLean.Full.Operators.IsClosedForm
      (projectedHilbert g r n b : Set (HilbertJet g (n+1)))
      (fun u => fieldEnergy W (jetEquiv g (n+1) u)) := by
  obtain ⟨M, hM0, hM⟩ := hW.2
  refine ⟨projectedHilbert_closed g r n b, ⟨projectedHilbert g r n b, rfl⟩, ?_,
    1 + ((n+1 : ℕ) : ℝ) * M, 1, 1 + ((n+1 : ℕ) : ℝ) * M,
    zero_lt_one, by positivity, ?_⟩
  · intro u hu v hv he
    apply (jetEquiv g (n+1)).injective
    exact SFLean.Full.W.THX001.form_scalar_injOn g r (n+1) univ false
      (projectedForm_subset_labelled g r n b hu)
      (projectedForm_subset_labelled g r n b hv) he
  · intro u _
    have hp := SFLean.Full.W.THX001.potential_le hW (fun x => (hM x).2)
      (jetEquiv g (n+1) u)
    have hp0 : 0 ≤ potential W (jetEquiv g (n+1) u) :=
      integral_nonneg fun X => mul_nonneg
        (Finset.sum_nonneg fun i _ => (hM (X i)).1) (sq_nonneg _)
    have hk := kinetic_nonneg (jetEquiv g (n+1) u)
    have hJM : 0 ≤ ((n+1 : ℕ) : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM0
    have hn := SFLean.Full.W.ARM03.hilbert_norm_sq g (n+1) u
    change 0 ≤ fieldEnergy W (jetEquiv g (n+1) u) + _ ∧
      ‖u‖ ^ 2 ≤ 1 * (fieldEnergy W (jetEquiv g (n+1) u) + _) ∧
      fieldEnergy W (jetEquiv g (n+1) u) + _ ≤ _
    simp only [SFLean.Full.W.THX001.scalar_jetEquiv, fieldEnergy]
    constructor
    · nlinarith [sq_nonneg ‖(jetEquiv g (n+1) u).1‖]
    · constructor <;> nlinarith

theorem projectedHilbert_compact (g : Geometry) (hg : geometryValid g)
    (r : ℝ) (n : ℕ) (b : Bool) :
    SFLean.Full.Operators.HasCompactFormEmbedding
      (projectedHilbert g r n b : Set (HilbertJet g (n+1))) := by
  refine ⟨projectedHilbert g r n b, rfl, ?_⟩
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction (n+1)) => Scalar g (n+1)) none).comp
      (projectedHilbert g r n b).subtypeL).toLinearMap (r := 1) zero_lt_one).mpr
  refine ⟨_, SFLean.Full.W.THX003.CompactEmbeddingStatement_holds g hg r (n+1) false, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  apply subset_closure
  refine ⟨jetEquiv g (n+1) u, ⟨projectedForm_subset_labelled g r n b u.property, ?_⟩, rfl⟩
  have hn : ‖(u : HilbertJet g (n+1))‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.norm_coe] using hu
  rw [← SFLean.Full.W.ARM03.hilbert_norm_sq]
  nlinarith [norm_nonneg (u : HilbertJet g (n+1))]

theorem projectedHilbert_carrier (g : Geometry) (r : ℝ) (n : ℕ) (b : Bool) :
    SFLean.Full.Operators.physicalSpace
      (projectedHilbert g r n b : Set (HilbertJet g (n+1))) = projectedCarrier g r n b := by
  have hs : SFLean.Full.Operators.scalar ''
      (projectedHilbert g r n b : Set (HilbertJet g (n+1))) =
      ((projectedForm g r n b).map
        (LinearMap.fst ℂ (Scalar g (n+1)) (Direction (n+1) → Scalar g (n+1))) :
        Set (Scalar g (n+1))) := by
    ext f
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨jetEquiv g (n+1) u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(jetEquiv g (n+1)).symm u, ?_, ?_⟩
      · change jetEquiv g (n+1) ((jetEquiv g (n+1)).symm u) ∈ projectedForm g r n b
        exact (jetEquiv g (n+1)).apply_symm_apply u ▸ hu
      · exact congrArg Prod.fst ((jetEquiv g (n+1)).apply_symm_apply u)
  simp only [SFLean.Full.Operators.physicalSpace, hs, Submodule.span_eq, projectedCarrier]

theorem labelled_zero_of_no_sector (g : Geometry) (hg : geometryValid g)
    (r : ℝ) (j : ℕ) (hne : ¬ nonzeroSector g r j)
    (u : Jet g j) (hu : u ∈ formDomain g r j univ false) : u = 0 := by
  have hs : u.1 = 0 := by
    by_contra hz
    obtain ⟨v, hv, hnorm, _⟩ := SFLean.Full.W.THW039.RmsSymmetrizationStatement_holds
      g hg r j u hu
    apply hne
    let c : ℂ := (‖u.1‖⁻¹ : ℝ)
    refine ⟨c • v, (SFLean.Full.W.THW005.domainSubmodule g r j univ true).smul_mem c hv, ?_⟩
    change ‖c • v.1‖ = 1
    rw [norm_smul, hnorm]
    simp [c, hz]
  exact SFLean.Full.W.THX001.form_scalar_injOn g r j univ false hu
    (SFLean.Full.W.THW005.domainSubmodule g r j univ false).zero_mem hs

end SFLean.Full.W.CFD23
