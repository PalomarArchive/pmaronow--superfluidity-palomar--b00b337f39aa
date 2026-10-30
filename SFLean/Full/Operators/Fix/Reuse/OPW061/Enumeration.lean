module

public import SFLean.Full.Operators.Representation
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace SFLean.Full.Operators.Fix.Reuse.OPW061

/-- A positive family with finite upper level sets has a decreasing enumeration. -/
theorem exists_sorted_enumeration {I : Type*} [Infinite I] (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hf : ∀ ε > 0, {i | ε ≤ w i}.Finite) :
    ∃ p : ℕ ≃ I, Antitone (w ∘ p) := by
  classical
  have hmax (s : Finset I) : ∃ i, i ∉ s ∧ ∀ j, j ∉ s → w j ≤ w i := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset s
    let t := {i | w a ≤ w i ∧ i ∉ s}
    have ht : t.Finite := (hf (w a) (hw a)).subset fun _ hi => hi.1
    obtain ⟨i, hi, hm⟩ := Set.exists_max_image t w ht ⟨a, le_rfl, ha⟩
    refine ⟨i, hi.2, fun j hj => ?_⟩
    by_cases h : w a ≤ w j
    · exact hm j ⟨h, hj⟩
    · exact (le_of_not_ge h).trans hi.1
  choose pick hpick hlarge using hmax
  let s : ℕ → Finset I := fun n => Nat.rec ∅ (fun _ s => insert (pick s) s) n
  have hs (n) : s (n + 1) = insert (pick (s n)) (s n) := rfl
  have hmono : Monotone s := monotone_nat_of_le_succ fun n => by
    rw [hs]
    exact Finset.subset_insert _ _
  let f : ℕ → I := fun n => pick (s n)
  have hmem {m n : ℕ} (hmn : m < n) : f m ∈ s n := by
    apply hmono (Nat.succ_le_of_lt hmn)
    rw [hs]
    exact Finset.mem_insert_self _ _
  have hne {m n : ℕ} (hmn : m < n) : f m ≠ f n := by
    intro h
    have h' : f n ∈ s n := h ▸ hmem hmn
    exact hpick (s n) h'
  have hinj : Function.Injective f := by
    intro m n h
    rcases lt_trichotomy m n with hlt | heq | hlt
    · exact False.elim (hne hlt h)
    · exact heq
    · exact False.elim (hne hlt h.symm)
  have hsurj : Function.Surjective f := by
    intro i
    by_contra hi
    have hi' : ∀ n, i ≠ f n := by simpa only [not_exists, ne_eq, eq_comm] using hi
    have hni (n) : i ∉ s n := by
      induction n with
      | zero => simp [s]
      | succ n ih => simpa [hs, f, hi' n] using ih
    have hsub : Set.range f ⊆ {j | w i ≤ w j} := by
      rintro _ ⟨n, rfl⟩
      exact hlarge (s n) i (hni n)
    exact (Set.infinite_range_of_injective hinj) ((hf (w i) (hw i)).subset hsub)
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩
  intro m n hmn
  change w (f n) ≤ w (f m)
  apply hlarge (s m)
  intro h
  exact hpick (s n) (hmono hmn h)

/-- Compactness makes every positive upper level of an orthonormal eigenfamily finite. -/
theorem compact_finite_levels {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (R : E →L[ℂ] E) (hR : IsCompactOperator R)
    (v : I → E) (hv : Orthonormal ℂ v) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (he : ∀ i, R (v i) = (w i : ℂ) • v i)
    (ε : ℝ) (hε : 0 < ε) : {i | ε ≤ w i}.Finite := by
  classical
  have hdist {i j : I} (hij : i ≠ j) : w i ≤ dist (R (v i)) (R (v j)) := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (v i) (R (v i) - R (v j))
    have hii : inner ℂ (v i) (v i) = 1 := by
      simpa using (orthonormal_iff_ite.mp hv i i)
    have hij' : inner ℂ (v i) (v j) = 0 := hv.2 hij
    simpa only [he, inner_sub_right, inner_smul_right, hii, hij', mul_one,
      mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw i),
      hv.1 i, one_mul, dist_eq_norm] using h
  have hK := hR.isCompact_closure_image_closedBall (𝕜₁ := ℂ) (𝕜₂ := ℂ) 1
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded
    (ε / 2) (by positivity)
  have hcenter (i : {i | ε ≤ w i}) : ∃ c ∈ t, dist (R (v i)) c < ε / 2 := by
    have hi : R (v i) ∈ closure (R '' Metric.closedBall 0 1) := by
      apply subset_closure
      exact ⟨v i, by simp [Metric.mem_closedBall, hv.1 i], rfl⟩
    simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using hcover hi
  choose c hc hnear using hcenter
  have hinj : Function.Injective (fun i : {i | ε ≤ w i} => (⟨c i, hc i⟩ : t)) := by
    intro i j hij
    by_contra hne
    have hne' : (i : I) ≠ j := fun h => hne (Subtype.ext h)
    have hcij : c i = c j := congrArg Subtype.val hij
    have hlt : dist (R (v i)) (R (v j)) < ε := by
      calc
        dist (R (v i)) (R (v j)) ≤ dist (R (v i)) (c i) + dist (c i) (R (v j)) :=
          dist_triangle _ _ _
        _ < ε := by
          have hi := hnear i
          rw [hcij] at hi ⊢
          rw [dist_comm (c j)]
          linarith [hnear j]
    exact (not_lt_of_ge (i.property.trans (hdist hne'))) hlt
  have : Finite t := ht
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

/-- A positive family with finite upper level sets tends to zero along injective sequences. -/
theorem finite_levels_tendsto_zero {I : Type*} (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hf : ∀ ε > 0, {i | ε ≤ w i}.Finite)
    (p : ℕ → I) (hp : Function.Injective p) : Tendsto (w ∘ p) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnot := (hp.tendsto_cofinite.eventually
    (hf ε hε).eventually_cofinite_notMem)
  rw [Nat.cofinite_eq_atTop] at hnot
  filter_upwards [hnot] with n hn
  simpa only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_pos (hw _)] using
    (lt_of_not_ge hn)

end SFLean.Full.Operators.Fix.Reuse.OPW061
