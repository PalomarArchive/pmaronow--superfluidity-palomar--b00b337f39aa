module

public import SFLean.Full.Contrib.ACAL.Close
public import SFLean.W.THW025.RetainedMarginal
public import SFLean.W.THX013.Isometry
public import SFLean.W.THX001.Minmax

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.ACAL
open SFLean.Full.Contrib.ACAL
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem MinmaxIdentificationStatement_holds : SFLean.Full.Contrib.ACAL.MinmaxIdentificationStatement :=
  SFLean.Full.W.THX001.MinmaxIdentificationStatement_holds

theorem basis_of_leaves (hweak : WeakBasisStatement)
    (hmin : SFLean.Full.Contrib.ACAL.MinmaxIdentificationStatement) :
    ∀ p, SFLean.Full.Fix2.THM1.MinmaxBasisStatementV2 p := by
  intro p hp
  obtain ⟨e, he⟩ := hweak p hp
  let d : ThermalData p.geometry := ⟨fun j W k =>
    if hj : j = 0 then hj.symm ▸ SFLean.Full.W.THW025.vacuumJet p.geometry else e.vector j W k⟩
  refine ⟨d, ?_, ?_⟩
  · intro j hj hn W hW
    have hj0 := Nat.ne_of_gt hj
    have hh := he j hj hn W hW
    have hlevel := hmin p e he j hj hn W hW
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      rw [hlevel k]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
    · intro k
      simpa only [d, dite_eq_right hj0, hlevel k, EReal.toReal_coe] using hh.2.2.2.2 k
    · simpa only [d, dite_eq_right hj0] using hh.2.2.1
    · simpa only [d, dite_eq_right hj0] using hh.2.2.2.1
  · intro W _
    simp only [d]
    exact ⟨SFLean.Full.W.THW025.vacuumJet_formDomain p.geometry (radius p) univ true,
      SFLean.Full.W.THW025.vacuumJet_norm p.geometry, by simp [kinetic, Direction]⟩

theorem FillingSpectrumStatement_holds : FillingSpectrumStatement := by
  intro hmap p A k psi
  exact SFLean.Full.W.THX013.fillingIsometry_of_fillingMap p A k psi (hmap p A k psi)

theorem TwoColorStatement_holds : SFLean.Full.Contrib.ACAL.TwoColorStatement := by
  intro hke hs hd he hent hssa p hp
  exact SFLean.Full.Fix2.THM1.twoColor_assembly_v2 p hp (hs p hp) (hd hke p) (he p hp) (hent hssa p hp)

theorem WeakProductStatement_holds : WeakProductStatement := by
  intro hdomain p hp G hG e u hu
  have hfirst := hdomain p hp G hG u hu.1
  exact SFLean.Full.W.THW076.weak_product_of_domain hG hu hfirst
    (hdomain p hp G hG _ hfirst)

theorem tiltConstruction_of_leaves (hstates : TiltStatesStatement)
    (hdomains : TiltFiniteEnergyStatement) (hke : KineticEntropyStatement)
    (hmultiplier : MultiplierDomainStatement) :
    SFLean.Full.Contrib.ACAL.TiltConstructionStatement := by
  intro p d hp hd hhalf G hG
  obtain ⟨hi, hm, sigma, tau, hsigma, htau, hrel, hcomp⟩ :=
    hstates hmultiplier p d hp hd hhalf G hG
  obtain ⟨hk, hS, hk', hS', hGint, hgrad⟩ :=
    hdomains hke p d hp hd hhalf G hG hi hm sigma tau hsigma htau hrel hcomp
  exact ⟨hi, hm, sigma, tau, hsigma, hk, hS, htau, hk', hS', hrel, hcomp, hGint, hgrad⟩

end SFLean.Full.W.ACAL
