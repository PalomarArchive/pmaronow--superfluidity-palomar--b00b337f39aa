module

public import SFLean.Full.Fix2.OP.Basis

@[expose] public section

/-! Equality of real weighted spectral sums on a common closed carrier. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open SFLean.Full.Operators
open scoped Topology

namespace SFLean.Full.Fix2.OP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem rankOneSeriesCoefficient (v : ℕ → H) (hv : Orthonormal ℂ v) (w : ℕ → ℝ)
    (hs : Summable (fun k => (w k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (v k)))
    (i : ℕ) (x : H) :
    inner ℂ (v i) ((∑' k, (w k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (v k)) x) =
      (w i : ℂ) * inner ℂ (v i) x := by
  have hh := (hasSum_apply hs.hasSum x).mapL (innerSL ℂ (v i))
  simp only [innerSL_apply_apply] at hh
  rw [← hh.tsum_eq, tsum_eq_single i]
  · simp only [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv.norm_eq_one, one_pow, Complex.ofReal_one, mul_one]
    simp
  · intro j hj
    simp only [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
      hv.inner_eq_zero hj.symm, mul_zero]

theorem rankOneSeriesSymmetric (v : ℕ → H) (w : ℕ → ℝ)
    (hs : Summable (fun k => (w k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (v k))) :
    (∑' k, (w k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (v k)).IsSymmetric := by
  intro x y
  have hl := (hasSum_apply hs.hasSum x).inner (𝕜 := ℂ) (tendsto_const_nhds (x := y))
  have hr := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (hasSum_apply hs.hasSum y)
  apply tendsto_nhds_unique hl
  apply hr.congr'
  filter_upwards [] with S
  simp only [sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_left,
    inner_smul_right, map_mul, Complex.conj_ofReal]
  simp only [inner_conj_symm]
  ring

theorem rankOneSeriesMem (K : Submodule ℂ H) (hK : IsClosed (K : Set H))
    (v : ℕ → H) (hv : ∀ i, v i ∈ K) (w : ℕ → ℝ)
    (hs : Summable (fun k => (w k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (v k)))
    (x : H) :
    (∑' k, (w k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (v k)) x ∈ K := by
  apply hK.mem_of_tendsto (hasSum_apply hs.hasSum x)
  filter_upwards [] with S
  exact K.sum_mem (fun i _ => K.smul_mem _ (K.smul_mem _ (hv i)))

theorem eqOfClosedSpanCoefficients (K : Submodule ℂ H) (v : ℕ → H)
    (hspan : (Submodule.span ℂ (range v)).topologicalClosure = K)
    (x y : H) (hx : x ∈ K) (hy : y ∈ K)
    (h : ∀ i, inner ℂ (v i) x = inner ℂ (v i) y) : x = y := by
  let z := x - y
  have hz : z ∈ closure (Submodule.span ℂ (range v) : Set H) := by
    change z ∈ (Submodule.span ℂ (range v)).topologicalClosure
    rw [hspan]
    exact K.sub_mem hx hy
  have hzero : EqOn (innerSL ℂ z) (0 : H →L[ℂ] ℂ) (range v) := by
    rintro _ ⟨i, rfl⟩
    change inner ℂ z (v i) = 0
    apply inner_eq_zero_symm.mp
    simp only [z, inner_sub_right, h i, sub_self]
  have hself := ContinuousLinearMap.eqOn_closure_span hzero hz
  change inner ℂ z z = 0 at hself
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hself)

theorem rankOneFamilyComparisonV2 : RankOneFamilyComparisonStatementV2 (H := H) := by
  intro K e f levels he hf hKe hKf hcross t _ht hw
  let w := fun k => Real.exp (-t * levels k)
  have hpos : ∀ k, 0 ≤ w k := fun _ => (Real.exp_pos _).le
  have hsA := Fix.Reuse.OPW023.rankOneSeries_summable he.norm_eq_one hw hpos
  have hsB := Fix.Reuse.OPW023.rankOneSeries_summable hf.norm_eq_one hw hpos
  let A : H →L[ℂ] H := ∑' k, (w k : ℂ) • InnerProductSpace.rankOne ℂ (e k) (e k)
  let B : H →L[ℂ] H := ∑' k, (w k : ℂ) • InnerProductSpace.rankOne ℂ (f k) (f k)
  have hK : IsClosed (K : Set H) := by
    rw [← hKe]
    exact Submodule.isClosed_topologicalClosure _
  have heK (i : ℕ) : e i ∈ K := by
    rw [← hKe]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfK (i : ℕ) : f i ∈ K := by
    rw [← hKf]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  have hAmem (x : H) : A x ∈ K := rankOneSeriesMem K hK e heK w hsA x
  have hBmem (x : H) : B x ∈ K := rankOneSeriesMem K hK f hfK w hsB x
  have hAf (j : ℕ) : A (f j) = (w j : ℂ) • f j := by
    apply eqOfClosedSpanCoefficients K e hKe _ _ (hAmem _) (K.smul_mem _ (hfK j))
    intro i
    rw [rankOneSeriesCoefficient e he w hsA i, inner_smul_right]
    by_cases hij : levels i = levels j
    · simp only [w, hij]
    · rw [hcross i j hij]
      simp
  have hBf (j : ℕ) : B (f j) = (w j : ℂ) • f j :=
    Fix.Reuse.OPW023.rankOneSeries_apply hf hw hpos j
  have hAsym : A.IsSymmetric := rankOneSeriesSymmetric e w hsA
  have hBsym : B.IsSymmetric := rankOneSeriesSymmetric f w hsB
  change A = B
  ext x
  apply eqOfClosedSpanCoefficients K f hKf _ _ (hAmem _) (hBmem _)
  intro j
  have ha : inner ℂ (A (f j)) x = inner ℂ (f j) (A x) := hAsym (f j) x
  have hb : inner ℂ (B (f j)) x = inner ℂ (f j) (B x) := hBsym (f j) x
  rw [← ha, ← hb, hAf, hBf]

theorem heatBasisIndependenceV2 {ι : Type*} [Fintype ι] :
    HeatBasisIndependenceStatementV2 (H := H) (ι := ι) :=
  heatBasisIndependenceFromV2 rankOneFamilyComparisonV2

end SFLean.Full.Fix2.OP
