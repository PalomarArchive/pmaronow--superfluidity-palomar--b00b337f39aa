module

public import SFLean.W.F2OP016.HeatKernel

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2OP016

open SFLean.Full.Operators SFLean.Full.Defs SFLean.Full.Response

attribute [local irreducible] Paths.euclideanBridge Paths.torusBridge Paths.killedKernel
  Paths.symmetrizedKernel Winding.halfKernel

theorem HeatKernelExpansionStatementV2_holds :
    SFLean.Full.Fix2.OP.HeatKernelExpansionStatementV2 := by
  intro hFK hspec hheat _hbasis N hN L a β ha hne B hB hL2
  let := FOX002.torusLaw_finite N L
  let e := fun i : Σ k, Fin (B.size k) => scalar (B.vector i.1 i.2)
  let v := fun i => separated (e i) (e i)
  let w := fun i : Σ k, Fin (B.size k) => Real.exp (-β.val * B.energy i.1 / 2)
  have hv : Orthonormal ℂ v := separated_orthonormal e hB.2.2.2.1
  have hfinite (t : ℝ) (ht : 0 < t) :
      heatSum scalar (torusFormDomain N L a) kinetic t ≠ ⊤ := by
    simpa only [twisted_zero] using (hheat N hN L a ha hne 0 t ht).2.1
  have hspectrum : ∃ u, IsMinmaxEigenfamily (torusFormDomain N L a) kinetic kineticPair u := by
    simpa only [twisted_zero, twistedPair_zero] using hspec N hN L a ha hne 0
  have ht : 0 < β.val / 2 := div_pos β.property (by norm_num)
  have hw : Summable w := by
    convert block_heat_summable B hB (β.val / 2) (hfinite _ ht) using 1
    funext i
    dsimp only [w]
    congr 1
    ring
  have hs : Summable (fun i => (w i : ℂ) • v i) := by
    apply hw.of_norm_bounded
    intro i
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, hv.norm_eq_one, mul_one]
    exact (abs_of_pos (Real.exp_pos _)).le
  let S := ∑' i, (w i : ℂ) • v i
  let K : Lp ℂ 2 ((torusLaw N L).prod (torusLaw N L)) :=
    hL2.2.toLp (fun z : Configuration N L × Configuration N L =>
      ((Winding.halfKernel N L a β z.1 z.2).toReal : ℂ))
  have hK : (fun z => K z) =ᵐ[(torusLaw N L).prod (torusLaw N L)]
      fun z => ((Winding.halfKernel N L a β z.1 z.2).toReal : ℂ) := hL2.2.coeFn_toLp
  have hc (i : Σ k, Fin (B.size k)) : inner ℂ (v i) K = (w i : ℂ) :=
    halfKernel_coefficient hFK N hN L a β ha hne B hB hspectrum (hfinite _ ht) K hK i
  have hn : inner ℂ K K = ∑' i, ((w i : ℂ) ^ 2) := by
    rw [halfKernel_inner_self hFK N hN L a β ha hne K hK,
      block_heat_sum_real B hB β.val (hfinite _ β.property), Complex.ofReal_tsum]
    apply tsum_congr
    intro i
    have he : w i ^ 2 = Real.exp (-β.val * B.energy i.1) := by
      dsimp only [w]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    exact_mod_cast he.symm
  have heq : S = K := sum_eq_of_inner_data v hv w S K hs.hasSum hc hn
  refine ⟨K, (fun i => (w i : ℂ) • v i), hK, ?_, ?_⟩
  · intro i
    filter_upwards [Lp.coeFn_smul (w i : ℂ) (v i), separated_ae (e i) (e i)] with z hz hz'
    change ((w i : ℂ) • v i) z = _ at hz
    change v i z = _ at hz'
    rw [hz, Pi.smul_apply, smul_eq_mul, hz']
    dsimp only [kernelRankOne, e, w]
    ring
  · exact heq ▸ hs.hasSum

end SFLean.Full.W.F2OP016
