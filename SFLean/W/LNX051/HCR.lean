module

public import SFLean.Full.NCRI.MarkedData
public import SFLean.Proofs.Variance.Final

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LNX051

open SFLean.Full.NCRI

/-- A finite positive upper bound for divergence gives the usual real HCR quotient. -/
theorem hcr_lower_bound {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q : Kernel X X) [IsMarkovKernel Q]
    (O : X → ℝ) (hAC : μ.bind Q ≪ μ) (hO : MemLp O 2 μ)
    (hD : MemLp (fun x => ((μ.bind Q).rnDeriv μ x).toReal) 2 μ)
    (g h : ℝ) (hg : 0 < g) (hh : 0 < h) (hgain : g ≤ SFLean.Variance.meanGain μ Q O)
    (hchi : SFLean.Variance.chiSq (μ.bind Q) μ ≤ ENNReal.ofReal h) :
    g^2/h ≤ variance O μ := by
  have hcore := SFLean.Variance.general_hcr_final μ Q O hAC hO hD
  have hdiv : (SFLean.Variance.chiSq (μ.bind Q) μ).toReal ≤ h :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hchi).trans_eq
      (ENNReal.toReal_ofReal hh.le)
  apply (div_le_iff₀ hh).mpr
  have hsq : g^2 ≤ SFLean.Variance.meanGain μ Q O ^ 2 :=
    (sq_le_sq₀ hg.le (hg.le.trans hgain)).mpr hgain
  exact hsq.trans (hcore.2.2.1.trans
    (mul_le_mul_of_nonneg_left hdiv (variance_nonneg _ _)))

/-- A scalar preserved by the joint move has equal source and target means. -/
theorem invariant_integral {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q : Kernel X X) [IsMarkovKernel Q]
    (f : X → ℝ) (hf : Integrable f μ) (hfQ : Integrable f (μ.bind Q))
    (hinv : ∀ᵐ p ∂μ.compProd Q, f p.1 = f p.2) :
    (∫ x, f x ∂μ.bind Q) = ∫ x, f x ∂μ := by
  have hsnd : (∫ p : X × X, f p.2 ∂μ.compProd Q) = ∫ x, f x ∂μ.bind Q := by
    have hmap : (μ.compProd Q).map Prod.snd = μ.bind Q := Measure.snd_compProd μ Q
    have hm : AEStronglyMeasurable f ((μ.compProd Q).map Prod.snd) :=
      hmap.symm ▸ hfQ.aestronglyMeasurable
    exact ((integral_map measurable_snd.aemeasurable hm).symm).trans
      (congrArg (fun ν : Measure X => ∫ x, f x ∂ν) hmap)
  have hfst : (∫ p : X × X, f p.1 ∂μ.compProd Q) = ∫ x, f x ∂μ := by
    have hmap : (μ.compProd Q).map Prod.fst = μ := Measure.fst_compProd μ Q
    have hm : AEStronglyMeasurable f ((μ.compProd Q).map Prod.fst) :=
      hmap.symm ▸ hf.aestronglyMeasurable
    exact ((integral_map measurable_fst.aemeasurable hm).symm).trans
      (congrArg (fun ν : Measure X => ∫ x, f x ∂ν) hmap)
  have heq : (fun p : X × X => f p.1) =ᵐ[μ.compProd Q] (fun p => f p.2) := hinv
  exact hsnd.symm.trans ((integral_congr_ae heq.symm).trans hfst)

/-- Subtracting a preserved square-integrable scalar retains the same HCR gain. -/
theorem invariant_residual_hcr {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q : Kernel X X) [IsMarkovKernel Q]
    (O f : X → ℝ) (hAC : μ.bind Q ≪ μ) (hO : MemLp O 2 μ) (hf : MemLp f 2 μ)
    (hD : MemLp (fun x => ((μ.bind Q).rnDeriv μ x).toReal) 2 μ)
    (hinv : ∀ᵐ p ∂μ.compProd Q, f p.1 = f p.2)
    (g h : ℝ) (hg : 0 < g) (hh : 0 < h) (hgain : g ≤ SFLean.Variance.meanGain μ Q O)
    (hchi : SFLean.Variance.chiSq (μ.bind Q) μ ≤ ENNReal.ofReal h) :
    g^2/h ≤ variance (fun x => O x - f x) μ := by
  have hCO := (SFLean.Variance.general_hcr_final μ Q O hAC hO hD).1
  have hCf := (SFLean.Variance.general_hcr_final μ Q f hAC hf hD).1
  have heq := invariant_integral μ Q f hCf.1 hCf.2.1 hinv
  have hres : SFLean.Variance.meanGain μ Q (fun x => O x - f x) =
      SFLean.Variance.meanGain μ Q O := by
    unfold SFLean.Variance.meanGain
    rw [integral_sub hCO.2.1 hCf.2.1, integral_sub hCO.1 hCf.1, heq]
    ring
  exact hcr_lower_bound μ Q _ hAC (hO.sub hf) hD g h hg hh
    (hres.symm ▸ hgain) hchi

/-- The marked-law hypotheses already yield HCR for the marked slab observable. -/
theorem marked_hcr {N : ℕ} (W : MarkedSlab N) (Ω : Set R3) (L : Length)
    (r : ℝ) (T : Temperature) (δ : Duration)
    (hW : markedPhysical W Ω L r T δ)
    (hAC : W.model.μ.bind W.model.Q ≪ W.model.μ)
    (hD : MemLp (fun x => ((W.model.μ.bind W.model.Q).rnDeriv W.model.μ x).toReal)
      2 W.model.μ)
    (g h : ℝ) (hg : 0 < g) (hh : 0 < h) (hgain : g ≤ markedGain W)
    (hchi : SFLean.Variance.chiSq (W.model.μ.bind W.model.Q) W.model.μ ≤
      ENNReal.ofReal h) :
    g^2/h ≤ variance (markedObservable W) W.model.μ := by
  let := hW.1
  let := hW.2.1
  exact hcr_lower_bound W.model.μ W.model.Q (markedObservable W) hAC hW.2.2.2.2.1
    hD g h hg hh hgain hchi

end SFLean.Full.W.LNX051
