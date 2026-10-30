module

public import SFLean.W.CC01.HalfTrace.SpectralTrace
public import SFLean.W.CC01.OldLabel.Parseval
public import SFLean.W.OPW040.HeatRankOne
public import SFLean.W.OPW033.Enumeration
public import SFLean.W.OPW036.TorusHeatMajorant
public import SFLean.W.OPW035.GaussianLatticeHeat
public import SFLean.W.OPX003.FreeLevels
public import SFLean.W.SDX036.Spectral

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP202
open SFLean.Full.Operators

def torusBasis (N : ℕ) (hN : 0 < N) (L : Length) (r : ℝ)
    (hr : 0 < r) (hne : (torusAllowed N L r).Nonempty) :
    HilbertBasis ℕ ℂ (torusSpace N L r) :=
  Classical.choose (CC01.OldLabel.spectral_basis _ _ _
    (F2OP007.torus_minmax_exists N hN L r hr hne))

theorem torusBasis_coe (N : ℕ) (hN : 0 < N) (L : Length) (r : ℝ)
    (hr : 0 < r) (hne : (torusAllowed N L r).Nonempty) (i : ℕ) :
    (torusBasis N hN L r hr hne i : TorusL2 N L) =
      scalar (spectralJets (torusFormDomain N L r) kinetic kineticPair i) :=
  Classical.choose_spec (CC01.OldLabel.spectral_basis _ _ _
    (F2OP007.torus_minmax_exists N hN L r hr hne)) i

def torusHamiltonian (N : ℕ) (hN : 0 < N) (L : Length) (r : ℝ)
    (hr : 0 < r) (hne : (torusAllowed N L r).Nonempty) :
    SFLean.Full.Thermal.Sandwich.Hamiltonian (torusSpace N L r) ℕ :=
  ⟨torusBasis N hN L r hr hne,
    fun i => (minmax scalar (torusFormDomain N L r) kinetic i).toReal⟩

theorem torusHamiltonian_regular (N : ℕ) (hN : 0 < N) (L : Length) (r : ℝ)
    (hr : 0 < r) (hne : (torusAllowed N L r).Nonempty) :
    SFLean.Full.Thermal.Sandwich.HeatRegular (torusHamiltonian N hN L r hr hne) := by
  refine ⟨⟨0, ?_⟩, fun t ht => ?_⟩
  · exact eigenfamily_lowerBound _ kinetic kineticPair _ _ 0 (kineticPairLaws _)
      (spectralJets_spec _ _ _ (F2OP007.torus_minmax_exists N hN L r hr hne)).2
      (fun v _ => by simpa only [zero_mul] using kinetic_nonnegative v)
  · apply OPW040.summable_exp_minmax_of_heatSum_ne_top _ _ t
      (spectralJets_spec _ _ _ (F2OP007.torus_minmax_exists N hN L r hr hne)).1
    exact ne_top_of_le_ne_top (OPW035.GaussianLatticeHeatStatement_holds.1 N L t ht)
      (OPW036.TorusHeatMajorantStatement_holds OPW033.FreeTorusEnumerationStatement_holds
        OPX003.TorusFreeLevelComparisonStatement_holds N hN L r t ht)

theorem torus_heat_extended (N : ℕ) (hN : 0 < N) (L : Length) (r : ℝ)
    (hr : 0 < r) (hne : (torusAllowed N L r).Nonempty) (t : ℝ) (ht : 0 < t) :
    (torusSpace N L r).subtypeL.comp
      ((SFLean.Full.Thermal.Sandwich.heat (torusHamiltonian N hN L r hr hne) t).comp
        (torusSpace N L r).subtypeL.adjoint) =
      heatOperator (torusFormDomain N L r) kinetic kineticPair t := by
  let i := (torusSpace N L r).subtypeL
  apply ContinuousLinearMap.ext
  intro f
  have hs := SDX036.heat_hasSum _ (torusHamiltonian_regular N hN L r hr hne)
    t ht (i.adjoint f)
  apply HasSum.unique (hs.mapL i)
  convert (F2OP007.torus_heat_series_summable N hN L r hr hne t ht).hasSum.mapL
    (ContinuousLinearMap.apply ℂ _ f) using 1
  · funext k
    simp [i, torusHamiltonian, torusBasis_coe, ContinuousLinearMap.adjoint_inner_right,
      InnerProductSpace.rankOne_apply, smul_smul]
  · rfl

end SFLean.Full.W.DEDUP202
