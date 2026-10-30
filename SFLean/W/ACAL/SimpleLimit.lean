module

public import SFLean.Full.Contrib.ACAL.Quantum
public import SFLean.W.ACAL.Energy
public import SFLean.W.THW078.ClassicalApproximation

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SFLean.Full.W.ACAL
open SFLean.Full.Contrib.ACAL
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem SimpleApproximationStatement_holds : SFLean.Full.Contrib.ACAL.SimpleApproximationStatement := by
  intro hstates hsc hposition hke p d hsimple hp hd hhalf G hG sigma tau
    hsigma _ _ htau hktau hStau htilt hcomp hpos
  obtain ⟨F, tauSeq, hbound, hFn, hlim, hcost⟩ :=
    hstates hke p d hp hd hhalf G hG hpos tau htau hktau hStau hcomp
  obtain ⟨M, hM⟩ := hbound
  have hb (n : ℕ) : functional p (fun _ => 0) (tauSeq n)-freeEnergy p p.N (fun _ => 0) ≤
      p.T*(2*classicalTiltMean p d (F n)-Real.log (tiltMoment p d (F n))) := by
    obtain ⟨hmeas, hsym, hfin, _, _, _, hv, hk, hS, hcompn⟩ := hFn n
    exact (hsimple hp hd hhalf (F n) hmeas hsym hfin ⟨M, hM n⟩
      (tauSeq n) hv hk hS hcompn).2.2
  have hlower := hsc p d hp hd hhalf G hG hpos tau F tauSeq htau hktau hStau hcomp
    ⟨M, hM⟩ (fun n => by
      obtain ⟨hmeas, _, _, _, _, hm, hv, hk, hS, hcompn⟩ := hFn n
      exact ⟨hmeas, hm, hv, hk, hS, hcompn⟩) hlim
  have hgap : functional p (fun _ => 0) tau-freeEnergy p p.N (fun _ => 0) ≤
      p.T*(2*classicalTiltMean p d G-Real.log (tiltMoment p d G)) := by
    apply le_of_forall_pos_le_add
    intro eps heps
    obtain ⟨n0, hn0⟩ := hlower eps heps
    apply ge_of_tendsto ((hcost.const_mul p.T).add_const eps)
    filter_upwards [eventually_ge_atTop n0] with n hn
    linarith [hn0 n hn, hb n]
  let _ : IsProbabilityMeasure (equilibriumLaw p d) := equilibrium_probability p d hd
  obtain ⟨L, hL⟩ := hG.2.2.1
  obtain ⟨C, hC⟩ := hG.2.2.2
  have hmeas : Measurable G := hL.continuous.measurable
  have hi := (SFLean.Full.W.THW078.bounded_tilt_integrable (equilibriumLaw p d) G hmeas C hC).1
  have hlaw := hposition p d hp hd hhalf G hG hi hpos sigma hsigma htilt
  have hmean := (SFLean.Full.W.THW078.expect_eq_classicalTiltMean_of_positionLaw
    p d G sigma hmeas C hC hpos hlaw).2
  rw [hmean]
  exact hgap

end SFLean.Full.W.ACAL
