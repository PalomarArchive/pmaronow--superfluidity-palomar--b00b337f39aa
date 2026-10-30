module

public import SFLean.W.RESID329.SmoothProducts

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Classical MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal ContDiff

namespace SFLean.Full.W.RESID329

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071 SFLean.Full.W.AFD27 SFLean.Full.W.ACAL40

theorem pointProduct_tendsto {i : ℕ} {a : ℕ → Point → ℝ} {f : Point → ℝ}
    (hl : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x))) (X : Config i) :
    Tendsto (fun n => pointProduct (a n) X) atTop (𝓝 (pointProduct f X)) := by
  simp_rw [pointProduct_eq]
  exact tendsto_finsetProd _ fun b _ => hl (X b)

theorem pointProductDerivative_tendsto {g : Geometry} {i : ℕ}
    {a : ℕ → Point → ℝ} {f : Point → ℝ}
    (hl : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x)))
    (hd : ∀ᵐ x ∂euclideanLaw,
      Tendsto (fun n => fderiv ℝ (a n) x) atTop (𝓝 (fderiv ℝ f x)))
    (p : Direction i) :
    ∀ᵐ X ∂configLaw g i,
      Tendsto (fun n => pointProductDerivative (a n) p X) atTop
        (𝓝 (pointProductDerivative f p X)) := by
  let : SigmaFinite euclideanLaw := pointLaw_sigmaFinite (.container univ)
  have hc : ∀ᵐ X ∂configurationLaw i,
      Tendsto (fun n => fderiv ℝ (a n) (X p.1)) atTop (𝓝 (fderiv ℝ f (X p.1))) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin i => euclideanLaw) p.1).ae hd
  filter_upwards [(configLaw_absolutelyContinuous g i).ae_le hc] with X hX
  simp_rw [pointProductDerivative_eq]
  apply Tendsto.mul
  · exact tendsto_finsetProd _ fun b _ => hl (X b)
  · exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single p.2 (1 : ℝ))).continuous.tendsto _).comp hX

theorem pointProductJet_tendsto {g : Geometry} {i : ℕ} {a : ℕ → Point → ℝ}
    {f : Point → ℝ} {K K₀ : NNReal}
    (ha : ∀ n, LipschitzWith K (a n)) (hb : ∀ n x, |a n x| ≤ 1)
    (hf : LipschitzWith K₀ f) (hfb : ∀ x, |f x| ≤ 1)
    (hl : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x)))
    (hd : ∀ᵐ x ∂euclideanLaw,
      Tendsto (fun n => fderiv ℝ (a n) x) atTop (𝓝 (fderiv ℝ f x))) (u : Jet g i) :
    Tendsto (fun n => pointProductJet (ha n) (hb n) u) atTop
      (𝓝 (pointProductJet hf hfb u)) := by
  have hs (v : Scalar g i) : Tendsto
      (fun n => OAI.L2Multiplier.clm _ (pointProduct_memLp (ha n).continuous (hb n)) v)
      atTop (𝓝 (OAI.L2Multiplier.clm _ (pointProduct_memLp hf.continuous hfb) v)) := by
    apply bounded_multiplier_tendsto _ _ (C := 1) zero_le_one _ _ v
    · intro n
      exact Eventually.of_forall fun X => by simpa using pointProduct_bound (hb n) X
    · exact Eventually.of_forall fun X =>
        (Complex.continuous_ofReal.tendsto _).comp (pointProduct_tendsto hl X)
  have hD (p : Direction i) (v : Scalar g i) : Tendsto
      (fun n => OAI.L2Multiplier.clm _ (pointProductDerivative_memLp (ha n) (hb n) p) v)
      atTop (𝓝 (OAI.L2Multiplier.clm _ (pointProductDerivative_memLp hf hfb p) v)) := by
    apply bounded_multiplier_tendsto _ _ (C := K) K.coe_nonneg _ _ v
    · intro n
      exact Eventually.of_forall fun X => by
        simpa using pointProductDerivative_bound (ha n) (hb n) p X
    · filter_upwards [pointProductDerivative_tendsto hl hd p] with X hX
      exact (Complex.continuous_ofReal.tendsto _).comp hX
  apply Tendsto.prodMk_nhds
  · exact hs u.1
  · apply tendsto_pi_nhds.mpr
    intro p
    exact (hs (u.2 p)).add (hD p u.1)

end SFLean.Full.W.RESID329
