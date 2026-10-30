module

public import SFLean.W.CC01.CFK.CompactCutoff
public import SFLean.W.CC01.CFK.GaussianTaylor

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CC01.CFK

/-- The clearance is from the complement of the entire allowed set. -/
def containerBuffer (N : ℕ) (U : Set R3) (a : ℝ) (n : ℕ) : Set (Ambient N) :=
  {X | ‖X‖ ≤ (n : ℝ) ∧ ∀ Y, Y ∉ containerAllowed N U a → generatorTime n ≤ dist X Y}

theorem containerBuffer_compact (N : ℕ) (U : Set R3) (a : ℝ) (n : ℕ) :
    IsCompact (containerBuffer N U a n) := by
  have he : containerBuffer N U a n = Metric.closedBall 0 (n : ℝ) ∩
      ⋂ Y : Ambient N, ⋂ (_h : Y ∉ containerAllowed N U a),
        {X | generatorTime n ≤ dist X Y} := by
    ext X
    simp only [containerBuffer, mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right, mem_iInter]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (isClosed_iInter fun Y =>
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const))

theorem containerBuffer_subset (N : ℕ) (U : Set R3) (a : ℝ) (n : ℕ) :
    containerBuffer N U a n ⊆ containerAllowed N U a := by
  intro X hX
  by_contra h
  have H := hX.2 X h
  rw [dist_self] at H
  exact (not_le_of_gt (generatorTime_pos n)) H

theorem containerBuffer_ball_subset (N : ℕ) (U : Set R3) (a : ℝ) (n : ℕ)
    {X : Ambient N} (hX : X ∈ containerBuffer N U a n) :
    Metric.ball X (generatorTime n) ⊆ containerAllowed N U a := by
  intro Y hY
  by_contra h
  exact (not_lt_of_ge (hX.2 Y h)) (by simpa only [Metric.mem_ball, dist_comm] using hY)

theorem containerBuffer_invariant (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (n : ℕ) (σ : Equiv.Perm (Fin N)) (X : Ambient N)
    (hX : X ∈ containerBuffer N U a n) :
    ambientPermute σ X ∈ containerBuffer N U a n := by
  have hinv (Y : Ambient N) : ambientPermute σ (ambientPermute σ.symm Y) = Y := by
    ext p
    simp [ambientPermute]
  refine ⟨?_, ?_⟩
  · change ‖OPW010.permutation σ X‖ ≤ _
    simpa only [(OPW010.permutation σ).norm_map] using hX.1
  · intro Y hY
    have hz : ambientPermute σ.symm Y ∉ containerAllowed N U a := by
      intro h
      have H := ((containerGeometry N U a hU).2 σ (ambientPermute σ.symm Y)).mp h
      rw [hinv] at H
      exact hY H
    calc
      generatorTime n ≤ dist X (ambientPermute σ.symm Y) := hX.2 _ hz
      _ = dist (ambientPermute σ X) (ambientPermute σ (ambientPermute σ.symm Y)) :=
        ((OPW010.permutation σ).isometry.dist_eq X (ambientPermute σ.symm Y)).symm
      _ = _ := by rw [hinv]

theorem containerBuffer_eventually {N : ℕ} {U : Set R3} {a : ℝ} (hU : IsOpen U)
    {X : Ambient N} (hX : X ∈ containerAllowed N U a) :
    ∀ᶠ n in atTop, X ∈ containerBuffer N U a n := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (F2OP008.containerAllowed_isOpen N U a hU) X hX
  have hr : ∀ᶠ n in atTop, generatorTime n < ε :=
    generatorTime_tendsto.eventually (gt_mem_nhds hε)
  have hn : ∀ᶠ n : ℕ in atTop, ‖X‖ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖X‖)
  filter_upwards [hr, hn] with n hr hn
  refine ⟨hn, fun Y hY => hr.le.trans ?_⟩
  by_contra h
  exact hY (hball (by simpa only [Metric.mem_ball, dist_comm] using lt_of_not_ge h))

theorem containerBuffer_union (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U) :
    ⋃ n, containerBuffer N U a n = containerAllowed N U a := by
  apply subset_antisymm
  · exact iUnion_subset fun n => containerBuffer_subset N U a n
  · intro X hX
    obtain ⟨n, hn⟩ := (containerBuffer_eventually hU hX).exists
    exact mem_iUnion.mpr ⟨n, hn⟩

theorem containerBuffer_compact_eventually {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : IsOpen U) {K : Set (Ambient N)} (hK : IsCompact K)
    (hKΩ : K ⊆ containerAllowed N U a) :
    ∀ᶠ n in atTop, K ⊆ containerBuffer N U a n := by
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open
    (F2OP008.containerAllowed_isOpen N U a hU) hKΩ
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hr : ∀ᶠ n in atTop, generatorTime n < δ :=
    generatorTime_tendsto.eventually (gt_mem_nhds hδ)
  have hn : ∀ᶠ n : ℕ in atTop, R ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)
  filter_upwards [hr, hn] with n hr hn
  intro X hX
  refine ⟨(hR X hX).trans hn, fun Y hY => hr.le.trans ?_⟩
  by_contra h
  apply hY
  apply hKδ
  exact Metric.mem_cthickening_of_dist_le Y X δ K hX
    (by simpa only [dist_comm] using (lt_of_not_ge h).le)

theorem exists_buffer_cutoffs (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U) :
    ∃ χ : ℕ → Ambient N → ℝ, ∀ n,
      ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
      tsupport (χ n) ⊆ containerAllowed N U a ∧
      (∀ (σ : Equiv.Perm (Fin N)) X, χ n (ambientPermute σ X) = χ n X) ∧
      (∀ X, 0 ≤ χ n X ∧ χ n X ≤ 1) ∧
      ∀ X ∈ containerBuffer N U a n, χ n X = 1 := by
  choose χ hχ using fun n => compact_symmetric_cutoff hU (containerBuffer_compact N U a n)
    (containerBuffer_subset N U a n) (containerBuffer_invariant N U a hU n)
  exact ⟨χ, hχ⟩

theorem buffer_cutoffs_tendsto {N : ℕ} {U : Set R3} {a : ℝ} (hU : IsOpen U)
    (χ : ℕ → Ambient N → ℝ)
    (hχ : ∀ n X, X ∈ containerBuffer N U a n → χ n X = 1)
    {X : Ambient N} (hX : X ∈ containerAllowed N U a) :
    Tendsto (fun n => χ n X) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [containerBuffer_eventually hU hX] with n hn
  exact (hχ n X hn).symm

end SFLean.Full.W.CC01.CFK
