module

public import SFLean.Full.Operators.Fix.Reuse.OPW042.HeatSeries
public import SFLean.Full.Operators.Fix.Reuse.OPW042.Jets

@[expose] public section

noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW042
open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

theorem HeatEvolutionStatement_holds : HeatEvolutionStatement (H := H) (ι := ι) := by
  intro D q b hc hp hex hw f t ht
  let u := spectralJets D q b
  let ev := fun k => (minmax scalar D q k).toReal
  let e := fun k => scalar (u k)
  let P := fun k => InnerProductSpace.rankOne ℂ (e k) (e k)
  have he : IsMinmaxEigenfamily D q b u := selected_family D q b hex
  have hen : ∀ k, ‖e k‖ = 1 := he.2.2.1.norm_eq_one
  have hPn : ∀ k, ‖P k‖ ≤ 1 := by
    intro k
    simp only [P, InnerProductSpace.norm_rankOne, hen, one_mul, le_refl]
  have h0 : ∀ s : ℝ, 0 < s → Summable (fun k => Real.exp (-s * ev k)) := by
    intro s hs
    simpa only [pow_zero, one_mul] using weighted_summable D q he.1 0 s (hw 0 s hs)
  have h1 : ∀ s : ℝ, 0 < s → Summable (fun k => |ev k| * Real.exp (-s * ev k)) := by
    intro s hs
    simpa only [pow_one] using weighted_summable D q he.1 1 s (hw 1 s hs)
  have hPt := exp_series_summable ev P hPn t (h0 t ht)
  have hDt := exp_deriv_series_summable ev P hPn t (h1 t ht)
  let G := ∑' k, ((-ev k * Real.exp (-t * ev k) : ℝ) : ℂ) • P k
  have hder : HasDerivAt (fun s => heatOperator D q b s) G t :=
    exp_series_hasDerivAt ev P hPn h0 h1 t ht
  let evaluation := ContinuousLinearMap.apply ℂ H (f : H)
  let a := fun k => inner ℂ (e k) (f : H)
  let r := fun k => (Real.exp (-t * ev k) : ℂ) * a k
  let d := fun k => ((-ev k * Real.exp (-t * ev k) : ℝ) : ℂ) * a k
  have hval : heatOperator D q b t (f : H) = ∑' k, r k • e k := by
    change evaluation (∑' k, (Real.exp (-t * ev k) : ℂ) • P k) = _
    rw [evaluation.map_tsum hPt]
    simp only [evaluation, map_smul, ContinuousLinearMap.apply_apply,
      InnerProductSpace.rankOne_apply, smul_smul, P, r, a]
  have hgval : G (f : H) = ∑' k, d k • e k := by
    change evaluation (∑' k, ((-ev k * Real.exp (-t * ev k) : ℝ) : ℂ) • P k) = _
    rw [evaluation.map_tsum hDt]
    simp only [evaluation, map_smul, ContinuousLinearMap.apply_apply,
      InnerProductSpace.rankOne_apply, smul_smul, P, d, a]
  have hgs : Summable (fun k => d k • e k) := by
    simpa only [evaluation, map_smul, ContinuousLinearMap.apply_apply,
      InnerProductSpace.rankOne_apply, smul_smul, P, d, a] using evaluation.summable hDt
  have hem : ∀ k, e k ∈ physicalSpace D := by
    intro k
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_image_of_mem scalar (he.2.1 k)))
  have hgm : (∑' k, d k • e k) ∈ physicalSpace D :=
    tsum_mem (Submodule.span ℂ (scalar '' D)).isClosed_topologicalClosure
      (fun k => (physicalSpace D).smul_mem (d k) (hem k))
  let g : physicalSpace D := ⟨∑' k, d k • e k, hgm⟩
  refine ⟨g, ?_, ?_⟩
  · have hd := ((evaluation.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t hder
    change HasDerivAt (fun s => heatOperator D q b s (f : H)) (G (f : H)) t at hd
    rw [hgval] at hd
    exact hd
  · obtain ⟨Q, hQ⟩ := hc.2.1
    have hQclosed : IsClosed (Q : Set (FormJet H ι)) := hQ.symm ▸ hc.1
    letI : CompleteSpace Q := hQclosed.completeSpace_coe
    let uQ : ℕ → Q := fun k => ⟨u k, by change u k ∈ (Q : Set _); rw [hQ]; exact he.2.1 k⟩
    obtain ⟨C, hC, huC⟩ := eigenjet_bound D q b u hc hp he
    have ha : ∀ k, ‖a k‖ ≤ ‖(f : H)‖ := by
      intro k
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hen k, one_mul])
    have hjs : Summable (fun k => r k • uQ k) :=
      jet_series_summable ev uQ C hC.le huC a ‖(f : H)‖ (norm_nonneg _) ha t (h0 t ht) (h1 t ht)
    let U : Q := ∑' k, r k • uQ k
    have hUs : scalar (U : FormJet H ι) = heatOperator D q b t (f : H) := by
      change (scalarMap.comp Q.subtypeL) U = _
      rw [(scalarMap.comp Q.subtypeL).map_tsum hjs, hval]
      apply tsum_congr
      intro k
      simp only [map_smul]
      rfl
    have hUD : (U : FormJet H ι) ∈ D := by rw [← hQ]; exact U.property
    have hUm : scalar (U : FormJet H ι) ∈ physicalSpace D :=
      Submodule.le_topologicalClosure _
        (Submodule.subset_span (mem_image_of_mem scalar hUD))
    let h : physicalSpace D := ⟨scalar (U : FormJet H ι), hUm⟩
    refine ⟨h, hUs, (U : FormJet H ι), hUD, rfl, ?_⟩
    intro v hv
    let vQ : Q := ⟨v, by change v ∈ (Q : Set _); rwa [hQ]⟩
    obtain ⟨c, A, B, hA, hB, hbound⟩ := hc.2.2.2
    let F := pairMap Q q b (hQ.symm ▸ hp) c B hB
      (fun z hz => (hbound z (hQ ▸ hz)).1)
      (fun z hz => (hbound z (hQ ▸ hz)).2.2) vQ
    change F U = inner ℂ (scalar v) (-(g : H))
    rw [F.map_tsum hjs, inner_neg_right]
    change _ = -(innerSL ℂ (scalar v)) (∑' k, d k • e k)
    rw [(innerSL ℂ (scalar v)).map_tsum hgs, ← tsum_neg]
    apply tsum_congr
    intro k
    change b v (r k • u k) = -inner ℂ (scalar v) (d k • e k)
    rw [hp.2.2.2 _ _ hv _ (he.2.1 k), he.2.2.2.2.2 k v hv, inner_smul_right]
    dsimp [r, d, ev, e]
    push_cast
    ring

end SFLean.Full.Operators.Fix.Reuse.OPW042
