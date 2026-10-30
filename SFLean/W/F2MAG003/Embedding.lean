module

public import SFLean.Full.Fix2.MAG.ContainerNodes
public import SFLean.W.PATH013.Domains
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.F2MAG003
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Fix2.MAG

theorem compact_allowed_closure (g : Gas) (hg : ValidGas g) :
    IsCompact (closure (Paths.containerAllowed g.N g.L g.exclusion g.shape)) := by
  have hc : IsCompact (closure (Paths.dilatedContainer g.shape g.L)) := by
    apply (hg.2.2.2.1.isCompact_closure.image (by fun_prop :
      Continuous (fun x : R3 => g.L.val • x))).closure_of_subset
    exact image_mono subset_closure
  apply (isCompact_pi_infinite (fun _ : Fin g.N => hc)).closure_of_subset
  intro X hX
  exact fun i => subset_closure (hX.1 i)

theorem translated_enclosure (g : Gas) (hg : ValidGas g) :
    ∃ M offset, ContainerCellEmbedding g M offset ∧
      IsCompact (closure (translatedStart offset ''
        Paths.containerAllowed g.N g.L g.exclusion g.shape)) := by
  have hc := compact_allowed_closure g hg
  obtain ⟨C, hCpos, hC⟩ := hc.isBounded.exists_pos_norm_le
  let offset : R3 := WithLp.toLp 2 (fun _ => C + 1)
  let M : Length := ⟨2 * C + 2, by positivity⟩
  have ht : Continuous (translatedStart (N := g.N) offset) := by
    unfold translatedStart
    fun_prop
  have hcompact := hc.image ht
  have hclosed : IsClosed (translatedStart offset ''
      closure (Paths.containerAllowed g.N g.L g.exclusion g.shape)) := hcompact.isClosed
  have hsub : closure (translatedStart offset ''
      Paths.containerAllowed g.N g.L g.exclusion g.shape) ⊆
      translatedStart offset '' closure (Paths.containerAllowed g.N g.L g.exclusion g.shape) :=
    hclosed.closure_subset_iff.mpr (image_mono subset_closure)
  refine ⟨M, offset, ?_, hcompact.closure_of_subset (image_mono subset_closure)⟩
  intro Y hY
  obtain ⟨X, hX, rfl⟩ := hsub hY
  intro i c
  have hi : ‖X i‖ ≤ C := (norm_le_pi_norm X i).trans (hC X hX)
  have hcoord : |X i c| ≤ C := (PiLp.norm_apply_le (X i) c).trans hi
  change 0 < X i c + (C + 1) ∧ X i c + (C + 1) < 2 * C + 2
  constructor <;> linarith [(abs_le.mp hcoord).1, (abs_le.mp hcoord).2]

theorem project_open (N : ℕ) (M : Length) :
    IsOpenMap (Paths.projectConfiguration N M) := by
  let : Fact (0 < M.val) := ⟨M.property⟩
  have hs : Function.Surjective (fun x : ℝ => (x : AddCircle M.val)) := by
    intro x
    exact ⟨(AddCircle.equivIco M.val 0 x).val, AddCircle.coe_equivIco⟩
  have hp : IsOpenMap (fun x : R3 => Paths.project M x) :=
    (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ => hs)).comp (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isOpenMap
  have hps : Function.Surjective (Paths.project M) := by
    intro X
    exact ⟨WithLp.toLp 2 (fun c => (AddCircle.equivIco M.val 0 (X c)).val),
      funext fun _ => AddCircle.coe_equivIco⟩
  exact IsOpenMap.piMap (fun _ : Fin N => hp) (Eventually.of_forall fun _ => hps)

theorem representative_bound (N : ℕ) (M : Length) (X : Paths.Configuration N M) :
    ‖Paths.representative N M X‖ ≤ 3 * M.val := by
  let : Fact (0 < M.val) := ⟨M.property⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) M.property.le)).mpr
  intro i
  rw [EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_left (mul_nonneg (by norm_num) M.property.le)).mpr
  have hc (c : Fin 3) : ‖Paths.representative N M X i c‖ ^ 2 ≤ M.val ^ 2 := by
    have h := (AddCircle.equivIco M.val 0 (X i c)).property
    change ‖(AddCircle.equivIco M.val 0 (X i c)).val‖ ^ 2 ≤ _
    rw [Real.norm_eq_abs, sq_abs]
    simp only [mem_Ico, zero_add] at h
    nlinarith [M.property]
  calc
    ∑ c : Fin 3, ‖Paths.representative N M X i c‖ ^ 2 ≤ ∑ _ : Fin 3, M.val ^ 2 :=
      Finset.sum_le_sum (fun c _ => hc c)
    _ ≤ (3 * M.val) ^ 2 := by simp; nlinarith [sq_nonneg M.val]

theorem continuous_centrifugal (N : ℕ) (center field offset : R3) :
    Continuous (fun X : Paths.Start N =>
      centrifugalPotential center field (startAmbient (fun i => X i - offset))) := by
  unfold centrifugalPotential Paths.cross3 startAmbient Operators.position
  fun_prop

theorem embedded_potential_bound (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) : ∃ b, 0 ≤ b ∧
      Measurable (embeddedProblem g M offset center field mode b 1).potential ∧
      ∀ X, |(embeddedProblem g M offset center field mode b 1).potential X| ≤ b := by
  let f : Paths.Start g.N → ℝ := fun X =>
    centrifugalPotential center field (startAmbient (fun i => X i - offset))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Paths.Start g.N) (3 * M.val)).exists_bound_of_continuousOn
    (continuous_centrifugal g.N center field offset).continuousOn
  have hm : Measurable (Paths.representative g.N M) := by
    let : Fact (0 < M.val) := ⟨M.property⟩
    have hcircle : Measurable (AddCircle.equivIco M.val (0 : ℝ)) :=
      measurable_of_continuousOn_compl_singleton _
        (continuousOn_of_forall_continuousAt fun x hx =>
          AddCircle.continuousAt_equivIco M.val 0 hx)
    apply Measurable.of_eval
    intro i
    apply (WithLp.measurable_toLp 2 _).comp
    exact Measurable.of_eval fun c => measurable_subtype_coe.comp
      (hcircle.comp ((measurable_pi_apply c).comp (measurable_pi_apply i)))
  refine ⟨max 0 C, le_max_left _ _, ?_, ?_⟩
  · cases mode
    · exact measurable_const
    · exact (continuous_centrifugal g.N center field offset).measurable.comp hm
  · intro X
    cases mode
    · change |(0 : ℝ)| ≤ max 0 C
      simpa using (le_max_left (0 : ℝ) C)
    · change |centrifugalPotential center field
        (startAmbient (fun i => Paths.representative g.N M X i - offset))| ≤ max 0 C
      simpa only [Real.norm_eq_abs] using
        (hC _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using
          representative_bound g.N M X)).trans (le_max_right 0 C)

theorem embedded_permutationInvariant (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) :
    PermutationInvariant (embeddedProblem g M offset center field mode b R) := by
  constructor
  · intro σ X
    have hforward : ∀ (τ : Equiv.Perm (Fin g.N)) Y,
        Y ∈ translatedDomain g M offset →
        (fun i => Y (τ i)) ∈ translatedDomain g M offset := by
      rintro τ Y ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, containerAllowed_permute g τ Z hZ, rfl⟩, rfl⟩
    refine ⟨hforward σ X, ?_⟩
    intro h
    have hrev := hforward σ.symm _ h
    have hfun : (fun i => X (σ (σ.symm i))) = X := by
      funext i
      exact congrArg X (σ.apply_symm_apply i)
    exact hfun ▸ hrev
  · intro σ
    apply Eventually.of_forall
    intro X
    cases mode
    · rfl
    · change centrifugalPotential center field
          (startAmbient (fun i => Paths.representative g.N M (fun i => X (σ i)) i - offset)) = _
      simp only [embeddedProblem, Bool.true_eq, ↓reduceIte, centrifugalPotential,
        Operators.position, startAmbient, Paths.representative]
      congr 1
      exact Equiv.sum_comp σ (fun k => ‖Paths.cross3 field
        (Operators.position (startAmbient
          (fun i => Paths.representative g.N M X i - offset)) k - center)‖ ^ 2)

theorem N19EmbeddingStatementV2_holds : SFLean.Full.Fix2.MAG.N19EmbeddingStatementV2 := by
  intro g hg center field mode
  obtain ⟨M, offset, he, hc⟩ := translated_enclosure g hg
  obtain ⟨b, hb, hmeas, hbound⟩ := embedded_potential_bound g M offset center field mode
  obtain ⟨C, hCpos, hC⟩ := (compact_allowed_closure g hg).isBounded.exists_pos_norm_le
  let R := C + ‖center‖ + 1
  refine ⟨M, offset, b, R, ?_, he, embedded_permutationInvariant g M offset center field mode b R, ?_⟩
  · refine ⟨hg.1, ?_, ?_, hmeas, hb, hbound,
      add_pos (add_pos_of_pos_of_nonneg hCpos (norm_nonneg center)) zero_lt_one, ?_⟩
    · apply project_open
      exact (Homeomorph.addRight (fun _ => offset)).isOpenMap _
        (SFLean.Full.W.PATH013.isOpen_containerAllowed g.N g.L g.exclusion g.shape hg.2.2.1)
    · have hproj : Continuous (Paths.projectConfiguration g.N M) := by
        unfold Paths.projectConfiguration Paths.project
        fun_prop
      have hsub : closure (translatedDomain g M offset) ⊆
          Paths.projectConfiguration g.N M '' closure (translatedStart offset ''
            Paths.containerAllowed g.N g.L g.exclusion g.shape) :=
        (hc.image hproj).isClosed.closure_subset_iff.mpr (image_mono subset_closure)
      exact hsub.trans (image_mono he)
    · rintro Y ⟨_, ⟨X, hX, rfl⟩, rfl⟩ i
      change ‖Paths.representative g.N M
        (Paths.projectConfiguration g.N M (translatedStart offset X)) i - (center + offset)‖ ≤ R
      rw [show Paths.representative g.N M
          (Paths.projectConfiguration g.N M (translatedStart offset X)) =
          translatedStart offset X from embedded_representative g M offset he X hX]
      change ‖X i + offset - (center + offset)‖ ≤ R
      rw [add_sub_add_right_eq_sub]
      exact (norm_sub_le _ _).trans (by
        have hi := (norm_le_pi_norm X i).trans (hC X (subset_closure hX))
        dsimp [R]
        linarith)
  · obtain ⟨X, hX⟩ := hg.2.2.2.2.2
    exact ⟨_, physicalProjection_mem g M offset center field mode b R X hX⟩

end SFLean.Full.W.F2MAG003
