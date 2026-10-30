module

public import SFLean.Full.Operators.Fix.Reuse.OPW046.HeatSeries

@[expose] public section

/-! The heat semigroup conclusion under ambient completeness. -/

noncomputable section

open Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW046

open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

theorem heat_local_bound (D : Set (FormJet H ι)) q b
    (hu : ∃ u, IsMinmaxEigenfamily D q b u) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hf : heatSum scalar D q t ≠ ⊤) (f : H) :
    ‖heatOperator D q b t f‖ ≤
      Real.exp |(minmax scalar D q 0).toReal| * ‖f‖ := by
  have hspec := spectralJets_spec D q b hu
  refine orthonormal_multiplier_bound hspec.2.2.1
    (fun k => (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ))
    (Real.exp |(minmax scalar D q 0).toReal|) (Real.exp_nonneg _) ?_ f _
    (heat_hasSum_apply D q b hu t hf f)
  intro k
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hmono := hspec.2.2.2.2.1 (Nat.zero_le k)
  calc
    -t * (minmax scalar D q k).toReal ≤ -t * (minmax scalar D q 0).toReal :=
      mul_le_mul_of_nonpos_left hmono (neg_nonpos.mpr ht)
    _ ≤ t * |(minmax scalar D q 0).toReal| := by
      nlinarith [neg_le_abs (minmax scalar D q 0).toReal]
    _ ≤ |(minmax scalar D q 0).toReal| := by
      nlinarith [abs_nonneg (minmax scalar D q 0).toReal]

theorem heat_tendsto_eigenvector (D : Set (FormJet H ι)) q b
    (hu : ∃ u, IsMinmaxEigenfamily D q b u)
    (hf : ∀ t : ℝ, 0 < t → heatSum scalar D q t ≠ ⊤) (k : ℕ) :
    Tendsto (fun t : ℝ => heatOperator D q b t (scalar (spectralJets D q b k)))
      (𝓝[>] 0) (𝓝 (scalar (spectralJets D q b k))) := by
  have he : Tendsto (fun t : ℝ =>
      (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) • scalar (spectralJets D q b k))
      (𝓝[>] 0) (𝓝 (scalar (spectralJets D q b k))) := by
    have hc : Continuous (fun t : ℝ =>
        (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) • scalar (spectralJets D q b k)) := by
      fun_prop
    simpa only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_smul] using
      (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heat_spectral_action D q b hu t (hf t ht) k).symm

theorem heat_tendsto_span (D : Set (FormJet H ι)) q b
    (hu : ∃ u, IsMinmaxEigenfamily D q b u)
    (hf : ∀ t : ℝ, 0 < t → heatSum scalar D q t ≠ ⊤) (f : H)
    (hmem : f ∈ Submodule.span ℂ (Set.range (fun k => scalar (spectralJets D q b k)))) :
    Tendsto (fun t : ℝ => heatOperator D q b t f) (𝓝[>] 0) (𝓝 f) := by
  induction hmem using Submodule.span_induction with
  | mem f hfmem =>
      obtain ⟨k, rfl⟩ := hfmem
      exact heat_tendsto_eigenvector D q b hu hf k
  | zero => simpa only [map_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : H)) (𝓝[>] 0) (𝓝 0))
  | add f g hfmem hgmem hf hg =>
      simpa only [map_add] using hf.add hg
  | smul c f hfmem hf =>
      simpa only [map_smul] using tendsto_const_nhds.smul hf

theorem heat_tendsto_zero (D : Set (FormJet H ι)) q b
    (hu : ∃ u, IsMinmaxEigenfamily D q b u)
    (hf : ∀ t : ℝ, 0 < t → heatSum scalar D q t ≠ ⊤) (f : physicalSpace D) :
    Tendsto (fun t : ℝ => heatOperator D q b t (f : H)) (𝓝[>] 0) (𝓝 (f : H)) := by
  have hspec := spectralJets_spec D q b hu
  have hcl : (f : H) ∈ closure
      (Submodule.span ℂ (Set.range (fun k => scalar (spectralJets D q b k))) : Set H) := by
    change (f : H) ∈ (Submodule.span ℂ
      (Set.range (fun k => scalar (spectralJets D q b k)))).topologicalClosure
    rw [hspec.2.2.2.1]
    exact f.property
  let C := Real.exp |(minmax scalar D q 0).toReal|
  have hC : 0 < C := Real.exp_pos _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hcl
    (ε / (2 * (C + 1))) (by positivity)
  have hgconv := Metric.tendsto_nhds.mp (heat_tendsto_span D q b hu hf g hg)
    (ε / 2) (by positivity)
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hgconv, self_mem_nhdsWithin, ht1] with t htg ht htone
  rw [dist_eq_norm] at hfg htg ⊢
  have hb := heat_local_bound D q b hu t (le_of_lt ht) (le_of_lt htone) (hf t ht) ((f : H) - g)
  change ‖heatOperator D q b t ((f : H) - g)‖ ≤ C * ‖(f : H) - g‖ at hb
  have heq : heatOperator D q b t (f : H) - (f : H) =
      heatOperator D q b t ((f : H) - g) + (heatOperator D q b t g - g) + (g - (f : H)) := by
    rw [map_sub]
    abel
  rw [heq]
  have htriangle := norm_add_le
    (heatOperator D q b t ((f : H) - g) + (heatOperator D q b t g - g)) (g - (f : H))
  have htriangle' := norm_add_le
    (heatOperator D q b t ((f : H) - g)) (heatOperator D q b t g - g)
  have happ : (C + 1) * ‖(f : H) - g‖ < ε / 2 := by
    have hfg' := (lt_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hfg
    nlinarith
  rw [norm_sub_rev g (f : H)] at htriangle
  nlinarith

theorem heatSemigroup_of_complete :
    SFLean.Full.Operators.HeatSemigroupStatement (H := H) (ι := ι) := by
  intro D q b hu hf
  exact ⟨heat_comp D q b hu hf, heat_tendsto_zero D q b hu hf⟩

end SFLean.Full.Operators.Fix.Reuse.OPW046
