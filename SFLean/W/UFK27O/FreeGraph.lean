module

public import SFLean.W.UFK27O.FreeKernel
public import SFLean.W.HFKA.Geometry

@[expose] public section

/-! A bounded free heat deficit gives a jet in the whole-torus smooth core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK27O

open Operators Contrib.BHYP Contrib.HFKA

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Length}

theorem makeJet_tendsto {α : Type} {l : Filter α} {H : Type} [NormedAddCommGroup H]
    {a : α → H} {b : α → ι → H} {a₀ : H} {b₀ : ι → H}
    (ha : Tendsto a l (𝓝 a₀)) (hb : ∀ i, Tendsto (fun s => b s i) l (𝓝 (b₀ i))) :
    Tendsto (fun s => (makeJet (a s) (b s) : FormJet H ι)) l (𝓝 (makeJet a₀ b₀)) := by
  unfold makeJet
  apply (PiLp.continuous_toLp 2 (fun _ : Option ι => H)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro p
  cases p with
  | none => simpa using ha
  | some i => simpa using hb i

theorem makeJet_sum {α : Type} (S : Finset α) {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a : α → H) (b : α → ι → H) :
    (makeJet (∑ k ∈ S, a k) (fun i => ∑ k ∈ S, b k i) : FormJet H ι) =
      ∑ k ∈ S, makeJet (a k) (b k) := by
  apply PiLp.ext
  intro p
  cases p with
  | none => simp [makeJet, WithLp.ofLp_sum]
  | some i => simp [makeJet, WithLp.ofLp_sum]

theorem makeJet_smul {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] (c : ℂ)
    (a : H) (b : ι → H) :
    (makeJet (c • a) (fun i => c • b i) : FormJet H ι) = c • makeJet a b := by
  apply PiLp.ext
  intro p
  cases p with
  | none => simp [makeJet]
  | some i => simp [makeJet]

theorem frequencyFactor_norm_sq (n : ℤ) :
    ‖UFK29.frequencyFactor L n‖ ^ 2 = (2 * Real.pi * n / L.val) ^ 2 := by
  have he : UFK29.frequencyFactor L n = ((2 * Real.pi * n / L.val : ℝ) : ℂ) * Complex.I := by
    unfold UFK29.frequencyFactor
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem free_slope_tendsto (c : ℝ) :
    Tendsto (fun n : ℕ => (1 - Real.exp (-bufferTime n * c)) / bufferTime n) atTop (𝓝 c) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t * c)) (-c) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).neg.mul_const c).exp
    simpa using h
  have hs := hd.tendsto_slope_zero
  have hb : Tendsto bufferTime atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨W.HFKA.bufferTime_tendsto,
      Eventually.of_forall fun n => (W.HFKA.bufferTime_pos n).ne'⟩
  have hc := (hs.comp hb).neg
  simp only [neg_neg] at hc
  apply hc.congr
  intro n
  simp only [Function.comp_apply, zero_add, neg_zero, zero_mul, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

/-- The free graph theorem on the whole torus, from deficits along buffer times. -/
theorem free_graph (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (g : PeriodicL2 ι L) (C : ℝ)
    (hb : ∀ n : ℕ, ‖g‖ ^ 2 - (inner ℂ g (freeVec ι L κ hκ
      ⟨bufferTime n, W.HFKA.bufferTime_pos n⟩ g)).re ≤ C * bufferTime n) :
    ∃ u ∈ HFKA06.periodicCore ι L univ, scalar u = g ∧
      ∑ i, κ i * ‖gradient u i‖ ^ 2 ≤ C := by
  let c : (ι → ℤ) → ℂ := fun k => inner ℂ (charVec ι L k) g
  let w : (ι → ℤ) → ℝ := fun k => charFreq ι L κ k * ‖c k‖ ^ 2
  have hw0 : 0 ≤ w := fun k => mul_nonneg (charFreq_nonneg ι L κ hκ k) (sq_nonneg _)
  -- finite sums of the energy weights are bounded by C
  have hfin (S : Finset (ι → ℤ)) : ∑ k ∈ S, w k ≤ C := by
    have hlim : Tendsto (fun n : ℕ => ∑ k ∈ S,
        (1 - Real.exp (-bufferTime n * charFreq ι L κ k)) / bufferTime n * ‖c k‖ ^ 2)
        atTop (𝓝 (∑ k ∈ S, w k)) :=
      tendsto_finset_sum _ fun k _ => (free_slope_tendsto _).mul_const _
    apply le_of_tendsto' hlim
    intro n
    have ht := W.HFKA.bufferTime_pos n
    have hs := free_deficit_hasSum ι L κ hκ ⟨bufferTime n, ht⟩ g
    have hnn : ∀ k, 0 ≤ (1 - freeEigen ι L κ (bufferTime n) k) * ‖c k‖ ^ 2 := by
      intro k
      apply mul_nonneg _ (sq_nonneg _)
      unfold freeEigen
      have := Real.exp_le_one_iff.mpr
        (by nlinarith [charFreq_nonneg ι L κ hκ k] : -bufferTime n * charFreq ι L κ k ≤ 0)
      linarith
    have hle := sum_le_hasSum S (fun k _ => hnn k) hs
    have hle2 := hle.trans (hb n)
    have he : ∑ k ∈ S, (1 - Real.exp (-bufferTime n * charFreq ι L κ k)) / bufferTime n *
        ‖c k‖ ^ 2 = (∑ k ∈ S, (1 - freeEigen ι L κ (bufferTime n) k) * ‖c k‖ ^ 2) /
          bufferTime n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      unfold freeEigen
      ring
    rw [he, div_le_iff₀ ht]
    exact hle2
  have hsum : Summable w := summable_of_sum_le hw0 hfin
  have htsum : ∑' k, w k ≤ C := hsum.tsum_le_of_sum_le hfin
  -- gradient coefficients
  have hgrad (i : ι) : Memℓp (fun k => UFK29.frequencyFactor L (k i) * c k) 2 := by
    apply memℓp_gen
    have hc : Summable (fun k : ι → ℤ => (κ i)⁻¹ * w k) := hsum.mul_left _
    refine hc.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    rw [show ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_mul,
      mul_pow, frequencyFactor_norm_sq]
    have hle : κ i * (2 * Real.pi * (k i : ℝ) / L.val) ^ 2 ≤ charFreq ι L κ k :=
      Finset.single_le_sum (f := fun j => κ j * (2 * Real.pi * (k j : ℝ) / L.val) ^ 2)
        (fun j _ => mul_nonneg (hκ j).le (sq_nonneg _)) (Finset.mem_univ i)
    have hκi := hκ i
    simp only [w]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [le_inv_mul_iff₀ hκi]
    exact hle
  let b := charBasis ι L
  let a (i : ι) : lp (fun _ : ι → ℤ => ℂ) 2 := ⟨_, hgrad i⟩
  let grad (i : ι) : PeriodicL2 ι L := b.repr.symm (a i)
  let u : FormJet (PeriodicL2 ι L) ι := makeJet g grad
  have hbk (k : ι → ℤ) : b k = charVec ι L k := charBasis_apply ι L k
  have hrepr (k : ι → ℤ) : b.repr g k = c k := by
    rw [b.repr_apply_apply, hbk]
  have hscalar : HasSum (fun k => c k • charVec ι L k) g := by
    have h := b.hasSum_repr g
    simp only [hrepr, hbk] at h
    exact h
  have hgradSum (i : ι) : HasSum (fun k => c k • (UFK29.frequencyFactor L (k i) •
      charVec ι L k)) (grad i) := by
    have h := b.hasSum_repr_symm (a i)
    simp only [hbk] at h
    convert h using 1
    funext k
    rw [smul_smul, mul_comm]
  have hpart : Tendsto (fun S : Finset (ι → ℤ) => ∑ k ∈ S, c k • charJet ι L k) atTop
      (𝓝 u) := by
    have he (S : Finset (ι → ℤ)) : ∑ k ∈ S, c k • charJet ι L k =
        makeJet (∑ k ∈ S, c k • charVec ι L k)
          (fun i => ∑ k ∈ S, c k • (UFK29.frequencyFactor L (k i) • charVec ι L k)) := by
      rw [makeJet_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [charJet, ← makeJet_smul]
    simp_rw [he]
    exact makeJet_tendsto hscalar fun i => hgradSum i
  have hmem : u ∈ HFKA06.periodicCore ι L univ := by
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hpart
    apply Eventually.of_forall
    intro S
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (charJet_core ι L k)
  refine ⟨u, hmem, rfl, ?_⟩
  -- energy bound
  have hnorm (i : ι) : HasSum (fun k => κ i * ‖UFK29.frequencyFactor L (k i) * c k‖ ^ 2)
      (κ i * ‖gradient u i‖ ^ 2) := by
    apply HasSum.mul_left
    change HasSum _ (‖b.repr.symm (a i)‖ ^ 2)
    rw [LinearIsometryEquiv.norm_map]
    have h := (lp.hasSum_norm (p := 2) (by norm_num) (a i))
    rw [show ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) by norm_num] at h
    simp only [Real.rpow_natCast] at h
    exact h
  have htot := hasSum_sum (s := Finset.univ) fun i _ => hnorm i
  have hw : HasSum w (∑ i, κ i * ‖gradient u i‖ ^ 2) := by
    convert htot using 1
    funext k
    simp only [w, charFreq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_mul, mul_pow, frequencyFactor_norm_sq]
    ring
  rw [← hw.tsum_eq]
  exact htsum

end SFLean.Full.W.UFK27O
