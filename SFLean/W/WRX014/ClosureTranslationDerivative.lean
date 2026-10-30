module

public import SFLean.Full.Response.MomentumNodes
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.Sequences

@[expose] public section

/-! Passage of the strong translation derivative through the Hilbert jet closure. -/

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology BigOperators

namespace SFLean.Full.W.WRX014

open SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Response

lemma coordinateVector_add (b : Fin 3) (s t : ℝ) :
    coordinateVector b (s + t) = coordinateVector b s + coordinateVector b t := by
  ext c
  change (if c = b then s + t else 0) =
    (if c = b then s else 0) + (if c = b then t else 0)
  split_ifs <;> simp

lemma continuous_scalar {N : ℕ} {L : Length} :
    Continuous (scalar : TorusJet N L → TorusL2 N L) := by
  exact PiLp.continuous_apply 2 (fun _ : Option (Direction N) => TorusL2 N L) none

lemma continuous_gradient {N : ℕ} {L : Length} (p : Direction N) :
    Continuous (fun u : TorusJet N L => gradient u p) := by
  exact PiLp.continuous_apply 2 (fun _ : Option (Direction N) => TorusL2 N L) (some p)

/-- A derivative at zero propagates to all times by the group law. -/
lemma translate_deriv_at {N : ℕ} {L : Length}
    (U : ℝ → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L)
    (hadd : ∀ s t f, U (s + t) f = U s (U t f))
    {f d : TorusL2 N L} (hd : HasDerivAt (fun s => U s f) d 0) (t : ℝ) :
    HasDerivAt (fun s => U s f) (U t d) t := by
  let A := ((U t).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
  have h : HasDerivAt (fun s => A (U s f)) (A d) (t - t) := by
    simpa only [sub_self, Function.comp_def] using A.hasFDerivAt.comp_hasDerivAt 0 hd
  have hshift := h.comp_sub_const t t
  convert hshift using 1
  · funext s
    change U s f = U t (U (s - t) f)
    rw [← hadd, ← add_sub_assoc, add_sub_cancel_left]
  · rfl

/-- Unitary transport makes the derivatives converge uniformly along a smooth jet sequence. -/
theorem ClosureTranslationDerivativeStatement_holds :
    SFLean.Full.Response.ClosureTranslationDerivativeStatement := by
  intro hsmooth _hbound N L a U hU u hu b
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  let V : ℝ → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L :=
    fun s => U (coordinateVector b s)
  have hadd : ∀ s t f, V (s + t) f = V s (V t f) := by
    intro s t f
    change U (coordinateVector b (s + t)) f =
      U (coordinateVector b s) (U (coordinateVector b t) f)
    rw [coordinateVector_add]
    exact hU.2.2.1 _ _ f
  have hscalar : Tendsto (fun n => scalar (v n)) atTop (𝓝 (scalar u)) :=
    continuous_scalar.continuousAt.tendsto.comp hlim
  have hgradient : Tendsto (fun n => -∑ j : Fin N, gradient (v n) (j, b))
      atTop (𝓝 (-∑ j : Fin N, gradient u (j, b))) := by
    exact (tendsto_finsetSum Finset.univ
      (fun j _ => (continuous_gradient (j, b)).continuousAt.tendsto.comp hlim)).neg
  have hunif : TendstoUniformly
      (fun n s => V s (-∑ j : Fin N, gradient (v n) (j, b)))
      (fun s => V s (-∑ j : Fin N, gradient u (j, b))) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hgradient ε hε] with n hn s
    simpa only [LinearIsometryEquiv.dist_map, dist_comm] using hn
  have hresult := hasDerivAt_of_tendstoUniformly hunif
    (Eventually.of_forall (fun n s =>
      translate_deriv_at V hadd (hsmooth N L a U hU (v n) (hv n) b) s))
    (fun s => (V s).continuous.continuousAt.tendsto.comp hscalar) 0
  have hzero : coordinateVector b 0 = 0 := by
    ext c
    simp [coordinateVector]
  simpa only [V, hzero, hU.2.1] using hresult

end SFLean.Full.W.WRX014
