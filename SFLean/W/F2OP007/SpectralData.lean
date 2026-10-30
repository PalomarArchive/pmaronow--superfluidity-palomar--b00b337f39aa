module

public import SFLean.W.F2OP007.DiagonalSeries
public import SFLean.Full.Fix2.OP.Representation
public import SFLean.W.OPW019.TorusCompact

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.F2OP007

open SFLean.Full.Operators

theorem minmax_tendsto_atTop {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]
    (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ)
    (hq : IsClosedForm D q) (hb : FormPairLaws D b q)
    (hK : HasCompactFormEmbedding D) (hinf : InfiniteFormDimensionStatement D) :
    Tendsto (fun k => (minmax scalar D q k).toReal) atTop atTop := by
  obtain ⟨c, _, R, hR, hRc, hRs, hRi, hRp⟩ :=
    SFLean.Full.Fix2.OP.positiveShiftedResolventV2 D q b hq hb hK
  obtain ⟨r, e, he⟩ := SFLean.Full.Fix2.OP.compactBasisEnumerationV2
    compactResolution D R hinf hRc hRs hRi hRp
  obtain ⟨u, hu⟩ := Fix.Reuse.OPW063.ResolventToFormEigenfamilyStatement_holds
    D q b c R r e hq hb hR he
  have hm := Fix.Reuse.OPW064.MinmaxCharacterizationStatement_holds D q b _ u hq hb hu
  have hr : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he.2.2.2.2.1, Filter.Eventually.of_forall he.2.2.1⟩
  have hi : Tendsto (fun k => (r k)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hr
  simpa only [hm, EReal.toReal_coe, sub_eq_add_neg] using
    tendsto_atTop_add_const_right atTop (-c) hi

theorem torus_kinetic_closed (N : ℕ) (L : Length) (a : ℝ) :
    IsClosedForm (torusFormDomain N L a) kinetic :=
  kineticClosedTransfer _ (SFLean.Full.Fix2.OP.testLinearityV2.1 N L a)
    (SFLean.Full.Fix2.OP.scalarInjectiveV2.1 N L a)

theorem torus_minmax_exists (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) :
    ∃ u, IsMinmaxEigenfamily (torusFormDomain N L a) kinetic kineticPair u :=
  SFLean.Full.Fix2.OP.minmaxSpectrumV2 _ _ _ (torus_kinetic_closed N L a)
    (kineticPairLaws _) (OPW019.TorusCompactEmbeddingStatement_holds N L a ha)
    (SFLean.Full.Fix2.OP.infiniteFormDimensionV2.1 N hN L a ha hne)

theorem torus_minmax_tendsto (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) :
    Tendsto (fun k => (minmax scalar (torusFormDomain N L a) kinetic k).toReal)
      atTop atTop :=
  minmax_tendsto_atTop _ _ kineticPair (torus_kinetic_closed N L a) (kineticPairLaws _)
    (OPW019.TorusCompactEmbeddingStatement_holds N L a ha)
    (SFLean.Full.Fix2.OP.infiniteFormDimensionV2.1 N hN L a ha hne)

theorem torus_heat_series_summable (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) (t : ℝ) (ht : 0 < t) :
    Summable (fun k : ℕ =>
      (Real.exp (-t * (minmax scalar (torusFormDomain N L a) kinetic k).toReal) : ℂ) •
        InnerProductSpace.rankOne ℂ
          (scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair k))
          (scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair k))) := by
  have hu := spectralJets_spec _ _ _ (torus_minmax_exists N hN L a ha hne)
  apply diagonal_series_summable _ hu.2.2.1
  have hm := torus_minmax_tendsto N hN L a ha hne
  have hr := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ht)).mpr hm)
  exact Complex.continuous_ofReal.tendsto 0 |>.comp hr

end SFLean.Full.W.F2OP007
