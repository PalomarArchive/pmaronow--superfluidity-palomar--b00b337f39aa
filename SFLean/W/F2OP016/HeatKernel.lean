module

public import SFLean.W.F2OP016.KernelTools
public import SFLean.W.F2OP016.Spectral
public import SFLean.W.FOX002.TorusDiagonal

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2OP016

open SFLean.Full.Operators SFLean.Full.Defs SFLean.Full.Response

theorem halfKernel_inner_self (hFK : Fix2.OP.TorusBoseTraceIdentityStatementV2)
    (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ) (β : Paths.Duration)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty)
    (K : Lp ℂ 2 ((torusLaw N L).prod (torusLaw N L)))
    (hK : (fun z => K z) =ᵐ[(torusLaw N L).prod (torusLaw N L)]
      fun z => ((Winding.halfKernel N L a β z.1 z.2).toReal : ℂ)) :
    inner ℂ K K = ((heatSum scalar (torusFormDomain N L a) kinetic β.val).toReal : ℂ) := by
  let := FOX002.torusLaw_finite N L
  let μ := (torusLaw N L).prod (torusLaw N L)
  let f := fun z : Configuration N L × Configuration N L =>
    Winding.halfKernel N L a β z.1 z.2 ^ 2
  have hm : Measurable f :=
    (FOX002.symmetrizedKernel_measurable N L a (Paths.halfDuration β)).pow_const 2
  have ht : ∀ᵐ z ∂μ, f z < ⊤ := Eventually.of_forall fun z =>
    lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (hFK.1 N L a (Paths.halfDuration β) z.1 z.2))
  have hi : (∫⁻ z, f z ∂μ) = Paths.partition N L a β := by
    rw [lintegral_prod _ hm.aemeasurable]
    exact (FOX002.diagonal_integral_eq_half_square N L a β).symm.trans
      (FOX002.diagonal_eq_pathPartition N L a β)
  have he : (fun z => inner ℂ (K z) (K z)) =ᵐ[μ]
      fun z => ((f z).toReal : ℂ) := by
    filter_upwards [hK] with z hz
    simp [hz, f, pow_two]
  let T : Temperature := ⟨β.val⁻¹, inv_pos.mpr β.property⟩
  have hb : inverseTemperature T = β := by
    apply Subtype.ext
    simp [inverseTemperature, T]
  have hmass : heatSum scalar (torusFormDomain N L a) kinetic β.val =
      Paths.partition N L a β := by
    have h := Fix2.OP.responsePhysicalMassIdentityFromV2 hFK N hN L a T ha hne
    rw [hb] at h
    simpa only [torusPartition, partition, twisted_zero, T, inv_inv] using h
  rw [L2.inner_def, integral_congr_ae he, integral_complex_ofReal,
    integral_toReal hm.aemeasurable ht, hi, ← hmass]

theorem halfKernel_coefficient (hFK : Fix2.OP.TorusBoseTraceIdentityStatementV2)
    (N : ℕ) (hN : 0 < N) (L : Length) [SFinite (torusLaw N L)] (a : ℝ) (β : Paths.Duration)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty)
    (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (hspec : ∃ u, IsMinmaxEigenfamily (torusFormDomain N L a) kinetic kineticPair u)
    (hf : heatSum scalar (torusFormDomain N L a) kinetic (β.val / 2) ≠ ⊤)
    (K : Lp ℂ 2 ((torusLaw N L).prod (torusLaw N L)))
    (hK : (fun z => K z) =ᵐ[(torusLaw N L).prod (torusLaw N L)]
      fun z => ((Winding.halfKernel N L a β z.1 z.2).toReal : ℂ))
    (i : Σ k, Fin (B.size k)) :
    inner ℂ (separated (scalar (B.vector i.1 i.2)) (scalar (B.vector i.1 i.2))) K =
      (Real.exp (-β.val * B.energy i.1 / 2) : ℂ) := by
  let := FOX002.torusLaw_finite N L
  let e := scalar (B.vector i.1 i.2)
  let f : torusSpace N L a := ⟨e, block_vector_physical B hB i⟩
  have hp := (hFK.2.1 N hN L a ha hne (β.val / 2)
    (div_pos β.property (by norm_num)) f f).2
  have he : inner ℂ e
      (heatOperator (torusFormDomain N L a) kinetic kineticPair (β.val / 2) e) =
      (Real.exp (-β.val * B.energy i.1 / 2) : ℂ) := by
    rw [block_heat_action B hB hspec _ hf i, inner_smul_right]
    have hn : inner ℂ e e = 1 := by
      simpa using orthonormal_iff_ite.mp hB.2.2.2.1 i i
    change (Real.exp (-(β.val / 2) * B.energy i.1) : ℂ) * inner ℂ e e = _
    rw [hn, mul_one]
    congr 2
    ring
  change inner ℂ (separated e e) K = _
  rw [L2.inner_def]
  calc
    _ = ∫ z, star (e z.1) * Fix2.OP.torusKernel N L a (β.val / 2) z.1 z.2 * e z.2
        ∂((torusLaw N L).prod (torusLaw N L)) := by
      apply integral_congr_ae
      filter_upwards [separated_ae e e, hK] with z hz hz'
      simp only [hz, hz', RCLike.inner_apply, starRingEnd_apply, star_mul, star_star]
      have hk : Fix2.OP.torusKernel N L a (β.val / 2) z.1 z.2 =
          ((Winding.halfKernel N L a β z.1 z.2).toReal : ℂ) := by
        have ht : 0 < β.val / 2 := div_pos β.property (by norm_num)
        simp only [Fix2.OP.torusKernel, dite_eq_left ht, Winding.halfKernel, Paths.halfDuration]
      rw [hk]
      ring
    _ = _ := hp.symm.trans he

end SFLean.Full.W.F2OP016
