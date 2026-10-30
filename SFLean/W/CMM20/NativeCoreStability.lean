module

public import SFLean.W.CMM20.SmoothCore

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology ContDiff

namespace SFLean.Full.W.CMM20

open SFLean.Full.Contrib SFLean.Full.Contrib.CMM SFLean.Full.Contrib.CMM20
open SFLean.Full.Thermal.Sandwich SFLean.Full.Fix2.SAND
open SFLean.Full.Defs.Paths (R3 Start)

theorem smoothMixed_Lp_tendsto (a : Application) (ha : a.Valid) (hb : DerivativeBound a)
    (t : ℝ) (σ : Assignment a.q.N (a.nstar + 1)) (p : Fin a.q.N × Fin 3)
    (u : SectorSpace a.geometry σ) :
    Tendsto (fun n => SDX005.l2Multiplier
      (a.geometry.law.restrict (colorAllowed a.geometry σ))
      (smoothFactor a t n * smoothDLog a n p)
      ((smoothFactor_memLp a ha t σ n).mul (smoothDLog_memLp a ha σ n p)) u)
      atTop (𝓝 (multiplier (CMM20.sectorLog a ha σ) t (derivativeMultiplier a hb σ p u))) := by
  obtain ⟨M, _, hM⟩ := colorLog_bounded a ha
  obtain ⟨L, hL⟩ := CMM20.colorLog_lipschitz a ha
  let C := Real.exp (|t| * ((a.q.N : ℝ) * M))
  have hC : 0 ≤ C := (Real.exp_pos _).le
  apply dominated_Lp_tendsto
    (hf := fun n => ((smoothFactor_memLp a ha t σ n).mul (r := ∞)
      (smoothDLog_memLp a ha σ n p)).mul (Lp.memLp u))
    (hb := (Lp.memLp u).const_smul (C * L))
    (hv := fun n => SDX005.l2Multiplier_formula _ _ _ _)
  · intro n
    exact .of_forall fun X => by
      simp only [Pi.mul_apply, Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hC L.coe_nonneg), abs_of_nonneg hC,
        abs_of_nonneg L.coe_nonneg]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul (smoothFactor_bound a ha hM t n X) _ (norm_nonneg _) hC
      simpa only [smoothDLog, Complex.norm_real, Real.norm_eq_abs] using
        smoothLog_derivative_bound a hL n p.2 (X p.1)
  · filter_upwards [smoothLog_derivative_tendsto_sector a ha σ,
      CMM20.sectorExponential_formula a ha σ t (derivativeMultiplier a hb σ p u),
      SDX005.l2Multiplier_formula _ _ (hb σ p) u] with X hdiff he hd
    change derivativeMultiplier a hb σ p u X = _ at hd
    rw [he, hd]
    have hl : Tendsto (fun n => smoothDLog a n p X) atTop
        (𝓝 (coordinateDerivative a (X p.1) p.2 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hdiff p)
    simpa only [Pi.mul_apply, mul_assoc] using
      ((smoothFactor_tendsto a ha t X).mul hl).mul_const (u X)

theorem smoothJet_tendsto (a : Application) (ha : a.Valid) (hb : DerivativeBound a)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : ℝ)
    (z : SectorJet (d := 3) a.geometry σ) :
    Tendsto (fun n => smoothJet a ha σ t n z) atTop
      (𝓝 (jetMultiplier a hb (CMM20.sectorLog a ha) σ t z)) := by
  apply ((PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Option (Fin a.q.N × Fin 3) => SectorSpace a.geometry σ)).toHomeomorph.isEmbedding.tendsto_nhds_iff).mpr
  apply tendsto_pi_nhds.mpr
  intro p
  cases p with
  | none => exact smoothFactor_Lp_tendsto a ha t σ (z none)
  | some p =>
    change Tendsto (fun n =>
      SDX005.l2Multiplier _ _ (smoothFactor_memLp a ha t σ n) (z (some p)) +
        (t : ℂ) • SDX005.l2Multiplier _ _
          ((smoothFactor_memLp a ha t σ n).mul (smoothDLog_memLp a ha σ n p)) (z none))
      atTop (𝓝 (multiplier (CMM20.sectorLog a ha σ) t
        (z (some p) + (t : ℂ) • derivativeMultiplier a hb σ p (z none))))
    rw [map_add, map_smul]
    exact (smoothFactor_Lp_tendsto a ha t σ (z (some p))).add
      ((smoothMixed_Lp_tendsto a ha hb t σ p (z none)).const_smul (t : ℂ))

theorem native_core_stability (a : Application) (ha : a.Valid)
    (hb : DerivativeBound a)
    (A : ∀ σ, SectorSpace a.geometry σ →L[ℂ] SectorSpace a.geometry σ)
    (hA : ∀ σ f, ∀ᵐ X ∂a.geometry.law.restrict (colorAllowed a.geometry σ),
      A σ f X = (totalColorLog a.geometry X : ℂ) * f X)
    (σ : Assignment a.q.N (a.nstar + 1)) (t : ℝ) (z : SectorJet (d := 3) a.geometry σ)
    (hz : z ∈ sectorSmoothCore a.geometry (pathCharts a) σ) :
    jetMultiplier a hb A σ t z ∈ closure (sectorSmoothCore a.geometry (pathCharts a) σ) := by
  have hAeq : A = CMM20.sectorLog a ha := by
    funext τ
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [hA τ f, CMM20.sectorLog_formula a ha τ f] with X h1 h2
    exact h1.trans h2.symm
  rw [hAeq]
  apply isClosed_closure.mem_of_tendsto (smoothJet_tendsto a ha hb σ t z)
  exact .of_forall fun n => subset_closure (smoothJet_mem_core a ha σ t n z hz)

end SFLean.Full.W.CMM20
