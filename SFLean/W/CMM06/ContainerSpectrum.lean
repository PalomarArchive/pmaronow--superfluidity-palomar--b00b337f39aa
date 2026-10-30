module

public import SFLean.W.CC01.CDT.Spectrum
public import SFLean.W.CC01.OldLabel.Parseval
public import SFLean.W.OPW040.HeatRankOne
public import SFLean.W.MGX122.ContainerSpectrum
public import SFLean.W.SDX036.Spectral

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CMM06.Container
open SFLean.Full.Operators
open SFLean.Full.W.OPW020 (coordinateCount)
open SFLean.Full.Thermal.Sandwich

theorem heat_finite (N : ℕ) (hN : 0 < N) (U : Set R3) (r : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hr : 0 < r)
    (hne : (containerAllowed N U r).Nonempty) (t : ℝ) (ht : 0 < t) :
    heatSum scalar (containerFormDomain N U r) kinetic t ≠ ⊤ := by
  have hs := spectralJets_spec _ _ _ (CC01.CDT.minmax_exists N hN U r hU hb hr hne)
  obtain ⟨R, hR, hUR⟩ := containingCube U hb
  have hDE := containerDomainMonotonicity N U (cube R) r hUR
  have hpower (n : ℕ) (hn : 0 < n) : (n : ℝ) ^ 2 / (4 * R ^ 2) ≤
      (minmax scalar (containerFormDomain N U r) kinetic
        (n ^ coordinateCount N)).toReal := by
    have hh := (MGX122.minmax_cube_power_bound hN hR r hn).trans
      (MGX122.minmax_domain_mono _ _ hDE _)
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hh (EReal.coe_ne_bot _) (hs.1 _).2
  have hd : 0 < coordinateCount N := by
    simp [coordinateCount, Direction]
    omega
  have hf := MGX122.heat_finite_of_power_bound
    (fun k => (minmax scalar (containerFormDomain N U r) kinetic k).toReal)
    hs.2.2.2.2.1 hd (show 0 < 4 * R ^ 2 by positivity) hpower ht
  have hw (k : ℕ) : heatWeight t (minmax scalar (containerFormDomain N U r) kinetic k) =
      ENNReal.ofReal (Real.exp (-t *
        (minmax scalar (containerFormDomain N U r) kinetic k).toReal)) := by
    simp only [heatWeight, ite_eq_right (hs.1 k).2, ite_eq_right (hs.1 k).1]
  simpa only [heatSum, hw] using hf

def containerBasis (N : ℕ) (hN : 0 < N) (U : Set R3) (r : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hr : 0 < r)
    (hne : (containerAllowed N U r).Nonempty) :
    HilbertBasis ℕ ℂ (containerSpace N U r) :=
  Classical.choose (CC01.OldLabel.spectral_basis _ _ _
    (CC01.CDT.minmax_exists N hN U r hU hb hr hne))

theorem containerBasis_coe (N : ℕ) (hN : 0 < N) (U : Set R3) (r : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hr : 0 < r)
    (hne : (containerAllowed N U r).Nonempty) (i : ℕ) :
    (containerBasis N hN U r hU hb hr hne i : ContainerL2 N) =
      scalar (spectralJets (containerFormDomain N U r) kinetic kineticPair i) :=
  Classical.choose_spec (CC01.OldLabel.spectral_basis _ _ _
    (CC01.CDT.minmax_exists N hN U r hU hb hr hne)) i

def containerHamiltonian (N : ℕ) (hN : 0 < N) (U : Set R3) (r : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hr : 0 < r)
    (hne : (containerAllowed N U r).Nonempty) :
    Hamiltonian (containerSpace N U r) ℕ :=
  ⟨containerBasis N hN U r hU hb hr hne,
    fun i => (minmax scalar (containerFormDomain N U r) kinetic i).toReal⟩

theorem containerHamiltonian_regular (N : ℕ) (hN : 0 < N) (U : Set R3) (r : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hr : 0 < r)
    (hne : (containerAllowed N U r).Nonempty) :
    HeatRegular (containerHamiltonian N hN U r hU hb hr hne) := by
  refine ⟨⟨0, ?_⟩, fun t ht => ?_⟩
  · exact eigenfamily_lowerBound _ kinetic kineticPair _ _ 0 (kineticPairLaws _)
      (spectralJets_spec _ _ _ (CC01.CDT.minmax_exists N hN U r hU hb hr hne)).2
      (fun v _ => by simpa only [zero_mul] using kinetic_nonnegative v)
  · exact OPW040.summable_exp_minmax_of_heatSum_ne_top _ _ t
      (spectralJets_spec _ _ _ (CC01.CDT.minmax_exists N hN U r hU hb hr hne)).1
      (heat_finite N hN U r hU hb hr hne t ht)

end SFLean.Full.W.CMM06.Container
