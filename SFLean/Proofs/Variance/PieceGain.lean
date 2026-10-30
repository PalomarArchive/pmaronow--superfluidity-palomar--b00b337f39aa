module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Lemma 5.5: fibrewise gain and integration

Source: `04-variance.tex:142–154`, Lemma 5.5 (`lem:var-slabs`).
Writer B: apply the general gain identity on the fibres, then integrate.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

variable {C F : Type} [MeasurableSpace C] [MeasurableSpace F]

lemma piece_integrable_integral (ρ : Measure C) [SFinite ρ]
    (ν : Kernel C F) [IsSFiniteKernel ν] {f : C × F → ℝ}
    (hf : Integrable f (ρ ⊗ₘ ν)) :
    Integrable (fun c => ∫ s, f (c, s) ∂ν c) ρ := by
  have hn := (Measure.integrable_compProd_iff hf.1).mp hf |>.2
  exact hn.mono
    (hf.1.integral_kernel_compProd)
    (Filter.Eventually.of_forall fun c =>
      (norm_integral_le_integral_norm _).trans_eq
        (Real.norm_of_nonneg (integral_nonneg fun s => norm_nonneg _)).symm)

lemma piece_ae_memLp (ρ : Measure C) [SFinite ρ]
    (ν : Kernel C F) [IsSFiniteKernel ν] {f : C × F → ℝ}
    (hf : MemLp f 2 (ρ ⊗ₘ ν)) :
    ∀ᵐ c ∂ρ, MemLp (fun s => f (c, s)) 2 (ν c) := by
  have hs := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  filter_upwards [(Measure.integrable_compProd_iff hs.1).mp hs |>.1,
    hf.aestronglyMeasurable.compProd_mk_left] with c hc hm
  exact (memLp_two_iff_integrable_sq hm).mpr hc

lemma piece_mean_memLp (hCS : CauchySchwarzStatement)
    (ρ : Measure C) [IsProbabilityMeasure ρ]
    (ν : Kernel C F) [IsMarkovKernel ν] (O : C × F → ℝ)
    (hO : Measurable O) (hO2 : MemLp O 2 (ρ ⊗ₘ ν)) :
    MemLp (fun z : C × F => conditionalMean ν O z.1) 2 (ρ ⊗ₘ ν) := by
  have hm : StronglyMeasurable (conditionalMean ν O) :=
    hO.stronglyMeasurable.integral_kernel_prod_right'
  have hs := (memLp_two_iff_integrable_sq hO2.aestronglyMeasurable).mp hO2
  have hi := piece_integrable_integral ρ ν hs
  have hb : ∀ᵐ c ∂ρ, (conditionalMean ν O c) ^ 2 ≤ ∫ s, O (c, s) ^ 2 ∂ν c := by
    filter_upwards [piece_ae_memLp ρ ν hO2] with c hc
    have hx := (hCS (ν c) (fun s => O (c, s)) (fun _ => 1) hc (memLp_const 1)).2.2.2
    simpa [conditionalMean] using hx
  have hmean : MemLp (conditionalMean ν O) 2 ρ := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    apply hi.mono' (hm.pow 2).aestronglyMeasurable
    filter_upwards [hb] with c hc
    change |conditionalMean ν O c ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hc
  exact hmean.comp_measurePreserving
    ⟨measurable_fst, Measure.fst_compProd ρ ν⟩

lemma piece_move_integrable (hComp : IntegralCompStatement)
    (ρ : Measure C) [IsProbabilityMeasure ρ]
    (ν : Kernel C F) [IsMarkovKernel ν]
    (Q : Kernel (C × F) F) [IsMarkovKernel Q]
    (O : C × F → ℝ) (L : C → F → ℝ≥0∞)
    (hO : Measurable O) (hL : Measurable (Function.uncurry L))
    (hd : ∀ᵐ c ∂ρ, Q.sectR c ∘ₘ ν c = (ν c).withDensity (L c))
    (ht : ∀ᵐ c ∂ρ, ∀ᵐ s ∂ν c, L c s < ∞)
    (hp : Integrable (fun z : C × F => O z * (L z.1 z.2).toReal) (ρ ⊗ₘ ν)) :
    (∀ᵐ z ∂(ρ ⊗ₘ ν), Integrable (fun s' => O (z.1, s')) (Q z)) ∧
    Integrable (fun z : C × F => ∫ s', O (z.1, s') ∂Q z) (ρ ⊗ₘ ν) := by
  have hsm : StronglyMeasurable (fun p : (C × F) × F => O (p.1.1, p.2)) :=
    (hO.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
  let K : C × F → ℝ := fun z => ∫ s', ‖O (z.1, s')‖ ∂Q z
  have hK : StronglyMeasurable K := hsm.norm.integral_kernel_prod_right'
  have hJ := hsm.integral_kernel_prod_right' (κ := Q)
  have hpN : Integrable (fun z : C × F => ‖O z‖ * (L z.1 z.2).toReal) (ρ ⊗ₘ ν) := by
    refine hp.norm.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have houter := piece_integrable_integral ρ ν hpN
  have hfib : ∀ᵐ c ∂ρ,
      Integrable (fun s => O (c, s)) (Q.sectR c ∘ₘ ν c) := by
    filter_upwards [hd, ht, (Measure.integrable_compProd_iff hp.1).mp hp |>.1]
      with c hc htc hpc
    rw [hc]
    exact (integrable_withDensity_iff (hL.comp measurable_prodMk_left) htc).mpr hpc
  have hnorm : ∀ᵐ c ∂ρ,
      (∀ᵐ s ∂ν c, Integrable (fun s' => O (c, s')) (Q (c, s))) ∧
      Integrable (fun s => K (c, s)) (ν c) ∧
      (∫ s, K (c, s) ∂ν c) = ∫ s, ‖O (c, s)‖ * (L c s).toReal ∂ν c := by
    filter_upwards [hfib, hd, ht] with c hc hdc htc
    have hbase := hComp (ν c) (Q.sectR c) (fun s' => O (c, s')) hc
    have hn := hComp (ν c) (Q.sectR c) (fun s' => ‖O (c, s')‖) hc.norm
    refine ⟨hbase.1, hn.2.1, ?_⟩
    change (∫ s, ∫ s', ‖O (c, s')‖ ∂Q.sectR c s ∂ν c) = _
    rw [← hn.2.2, hdc,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable (L c) from hL.comp measurable_prodMk_left) htc]
    simp only [smul_eq_mul, mul_comm]
  have hKi : Integrable K (ρ ⊗ₘ ν) := by
    apply (Measure.integrable_compProd_iff hK.aestronglyMeasurable).mpr
    refine ⟨hnorm.mono (fun c hc => hc.2.1), houter.congr ?_⟩
    filter_upwards [hnorm] with c hc
    rw [← hc.2.2]
    apply integral_congr_ae
    filter_upwards with s
    exact (Real.norm_of_nonneg (integral_nonneg fun s' => norm_nonneg _)).symm
  refine ⟨Measure.ae_compProd_of_ae_ae (measurableSet_kernel_integrable hsm)
    (hnorm.mono fun c hc => hc.1), ?_⟩
  exact hKi.mono' hJ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => norm_integral_le_integral_norm _)

lemma piece_fibre_gain (hComp : IntegralCompStatement) (hGain : GeneralGainStatement)
    (μ : Measure F) [IsProbabilityMeasure μ] (Q : Kernel F F) [IsMarkovKernel Q]
    (O : F → ℝ) (L : F → ℝ≥0∞) (hL : Measurable L)
    (hd : Q ∘ₘ μ = μ.withDensity L) (hO2 : MemLp O 2 μ)
    (hL2 : MemLp (fun s => (L s).toReal) 2 μ) :
    Integrable (fun s => (∫ s', O s' ∂Q s) - O s) μ ∧
    (∫ s, (∫ s', O s' ∂Q s) - O s ∂μ) =
      ∫ s, (O s - ∫ s', O s' ∂μ) * ((L s).toReal - 1) ∂μ := by
  have hac : Q ∘ₘ μ ≪ μ := by
    rw [hd]
    exact withDensity_absolutelyContinuous μ L
  have hrn : (Q ∘ₘ μ).rnDeriv μ =ᵐ[μ] L := by
    rw [hd]
    exact Measure.rnDeriv_withDensity μ hL
  have hr : (fun s => ((Q ∘ₘ μ).rnDeriv μ s).toReal) =ᵐ[μ]
      (fun s => (L s).toReal) := hrn.fun_comp ENNReal.toReal
  have hg := hGain μ Q O hac hO2 ((memLp_congr_ae hr).mpr hL2)
  have hc := hComp μ Q O hg.2.1
  refine ⟨hc.2.1.sub hg.1, ?_⟩
  calc
    (∫ s, (∫ s', O s' ∂Q s) - O s ∂μ) = meanGain μ Q O := by
      rw [integral_sub hc.2.1 hg.1, ← hc.2.2]
      rfl
    _ = ∫ s, (O s - ∫ s', O s' ∂μ) * (((Q ∘ₘ μ).rnDeriv μ s).toReal - 1) ∂μ :=
      hg.2.2.2
    _ = _ := integral_congr_ae (hr.mono fun s hs => by dsimp at hs ⊢; rw [hs])

/-- N13: the frozen integrated gain identity, proved by integrating fibrewise gains. -/
theorem node_piece_gain : NodePieceGainStatement := by
  intro hChi hComp hCS hGain Ω CSpace RSpace _ _ _ m E _ A hreg hObs B hB j
  rcases hreg with ⟨hP, hC, hS, hR, hν, hlaw, hO, hOR⟩
  let : IsProbabilityMeasure A.P := hP
  let : IsMarkovKernel (A.ν j) := hν j
  let : IsMarkovKernel (B.Q j) := (hB j).1
  let ρ := A.P.map A.C
  let ν := A.ν j
  let O := A.O j
  let L := B.L j
  let Q := B.Q j
  have hpair : Measurable (fun ω => (A.C ω, A.S j ω)) := hC.prodMk (hS j)
  have hO2 : MemLp O 2 (ρ ⊗ₘ ν) := by
    rw [← hlaw j]
    exact (memLp_map_measure_iff (hO j).aestronglyMeasurable hpair.aemeasurable).mpr
      (hObs.1 j)
  have hL : Measurable (Function.uncurry L) := (hB j).2.1
  have hd : ∀ᵐ c ∂ρ, Q.sectR c ∘ₘ ν c = (ν c).withDensity (L c) := (hB j).2.2.1
  have ht : ∀ᵐ c ∂ρ, ∀ᵐ s ∂ν c, L c s < ∞ := by
    filter_upwards [hd] with c hc
    exact (hChi.2.2 (Q.sectR c ∘ₘ ν c) (ν c) (L c)
      (hL.comp measurable_prodMk_left) hc).1
  have hn : ∀ᵐ c ∂ρ, (∫⁻ s, L c s ∂ν c) = 1 := by
    filter_upwards [hd] with c hc
    have hm := congrArg (fun μ : Measure (E j) => μ Set.univ) hc
    simpa only [measure_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] using hm.symm
  have hLs : Measurable (fun z : CSpace × E j => (L z.1 z.2).toReal - 1) :=
    hL.ennreal_toReal.sub measurable_const
  have hLs2 : MemLp (fun z : CSpace × E j => (L z.1 z.2).toReal - 1) 2 (ρ ⊗ₘ ν) := by
    apply (memLp_two_iff_integrable_sq hLs.aestronglyMeasurable).mpr
    refine ⟨(hLs.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => sq_nonneg _)).mpr ?_⟩
    rw [Measure.lintegral_compProd (hLs.pow_const 2).ennreal_ofReal]
    exact (hB j).2.2.2
  have hLL2 : MemLp (fun z : CSpace × E j => (L z.1 z.2).toReal) 2 (ρ ⊗ₘ ν) := by
    apply (hLs2.add (memLp_const (1 : ℝ))).ae_eq
    filter_upwards with z
    exact sub_add_cancel _ _
  have hp := (hCS (ρ ⊗ₘ ν) O (fun z => (L z.1 z.2).toReal) hO2 hLL2).1
  obtain ⟨hae, hi⟩ := piece_move_integrable hComp ρ ν Q O L (hO j) hL hd ht hp
  have hdiff := hi.sub (hO2.integrable (by norm_num))
  have hres := hO2.sub (piece_mean_memLp hCS ρ ν O (hO j) hO2)
  have hprod := (hCS (ρ ⊗ₘ ν)
    (fun z => O z - conditionalMean ν O z.1)
    (fun z => (L z.1 z.2).toReal - 1) hres hLs2).1
  have hfibre : ∀ᵐ c ∂ρ,
      (∫ s, (∫ s', O (c, s') ∂Q (c, s)) - O (c, s) ∂ν c) =
        ∫ s, (O (c, s) - conditionalMean ν O c) * ((L c s).toReal - 1) ∂ν c := by
    filter_upwards [hd, piece_ae_memLp ρ ν hO2, piece_ae_memLp ρ ν hLL2]
      with c hc hoc hlc
    exact (piece_fibre_gain hComp hGain (ν c) (Q.sectR c) (fun s => O (c, s))
      (L c) (hL.comp measurable_prodMk_left) hc hoc hlc).2
  have haemap : ∀ᵐ z ∂(A.P.map (fun ω => (A.C ω, A.S j ω))),
      Integrable (fun s' => O (z.1, s')) (Q z) := by
    rw [hlaw j]
    exact hae
  have hidiff : Integrable
      (fun z : CSpace × E j => (∫ s', O (z.1, s') ∂Q z) - O z)
      (A.P.map (fun ω => (A.C ω, A.S j ω))) := by
    rw [hlaw j]
    exact hdiff
  refine ⟨hn, hLs2, ae_of_ae_map hpair.aemeasurable haemap,
    (integrable_map_measure hidiff.1 hpair.aemeasurable).mp hidiff, hprod, ?_⟩
  change (∫ ω, (∫ s', O (A.C ω, s') ∂Q (A.C ω, A.S j ω)) -
    O (A.C ω, A.S j ω) ∂A.P) = _
  rw [← integral_map hpair.aemeasurable hidiff.1, hlaw j]
  exact (Measure.integral_compProd hdiff).trans
    ((integral_congr_ae hfibre).trans (Measure.integral_compProd hprod).symm)

end SFLean.Variance
