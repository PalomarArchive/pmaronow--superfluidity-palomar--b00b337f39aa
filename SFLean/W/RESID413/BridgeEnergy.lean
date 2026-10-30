module

public import SFLean.Full.Contrib.RESID413.BridgeEnergy
public import SFLean.W.RESID4.Energy

@[expose] public section

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID413
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID321 SFLean.Full.Contrib.RESID413
open SFLean.Full.W.RESID320 SFLean.Full.W.THW007

 theorem LocalBridgeWeakActionStatement_of_energy_representation
    (hrep : LocalBridgeEnergyRepresentationStatement) :
    SFLean.Full.Contrib.RESID4.LocalBridgeWeakActionStatement := by
  intro g hg O hO hfinite a v hv hweak s
  obtain ⟨P, M, hP, hrow⟩ := hrep g hg O hO hfinite
  let D := SFLean.Full.W.THW005.domainSubmodule g 0 1 O true
  let u : localHilbertForm g O := SFLean.Full.W.ARM11.liftTo D v hv
  have hu : (u : HilbertJet g 1) ∈ (localHilbertForm g O : Set (HilbertJet g 1)) := u.property
  have hscalar : SFLean.Full.Operators.scalar (u : HilbertJet g 1) = v.1 :=
    SFLean.Full.W.ARM11.scalar_liftTo D v hv
  have hmem : v.1 ∈ SFLean.Full.Operators.physicalSpace (H := Scalar g 1) (ι := Direction 1) (localHilbertForm g O : Set (HilbertJet g 1)) := by
    rw [← hscalar]
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨u, hu, rfl⟩
  let f : SFLean.Full.Operators.physicalSpace (H := Scalar g 1) (ι := Direction 1) (localHilbertForm g O : Set (HilbertJet g 1)) := ⟨v.1, hmem⟩
  have hb : SFLean.Full.Operators.FormPairLaws (localHilbertForm g O : Set (HilbertJet g 1))
      (fun x y => formPair (fun _ => 0) (jetEquiv g 1 x) (jetEquiv g 1 y))
      (fun x => kinetic (jetEquiv g 1 x)) := by
    simpa only [localHilbertForm, fieldEnergy, potential, particleSum,
      Finset.sum_const_zero, zero_mul, integral_zero, sub_zero] using
      SFLean.Full.W.ARM11.pairLaws D
  have he : ∀ w ∈ (localHilbertForm g O : Set (HilbertJet g 1)),
      formPair (fun _ => 0) (jetEquiv g 1 w) (jetEquiv g 1 u) =
        (a : ℂ) * inner ℂ (SFLean.Full.Operators.scalar w)
          (SFLean.Full.Operators.scalar (u : HilbertJet g 1)) := by
    intro w hw
    rw [SFLean.Full.W.ARM11.jetEquiv_liftTo, hscalar]
    have hw' : jetEquiv g 1 w ∈ formDomain g 0 1 O true := hw
    have hh := hweak (jetEquiv g 1 w) hw'
    simpa [formPair, particleSum, SFLean.Full.W.THX001.scalar_jetEquiv] using hh
  have hact := SFLean.Full.W.RESID4.WeakEnergyActionStatement_holds
    (Scalar g 1) (Direction 1) (localHilbertForm g O : Set (HilbertJet g 1))
    (fun x => kinetic (jetEquiv g 1 x))
    (fun x y => formPair (fun _ => 0) (jetEquiv g 1 x) (jetEquiv g 1 y))
    P M ⟨localHilbertForm g O, rfl⟩ hb hP u hu a he f hscalar
    (s.val / 2) (half_pos s.property).le
  have hval : ((P (s.val / 2) f : SFLean.Full.Operators.physicalSpace (H := Scalar g 1) (ι := Direction 1)
      (localHilbertForm g O : Set (HilbertJet g 1))) : Scalar g 1) =
      (Real.exp (-(s.val / 2) * a) : ℂ) • v.1 :=
    congrArg Subtype.val hact
  filter_upwards [hrow s f, Lp.coeFn_smul (Real.exp (-(s.val / 2) * a) : ℂ) v.1]
    with X hX hsmul
  intro hr
  rw [hX hr, hval]
  simpa only [Pi.smul_apply, smul_eq_mul] using hsmul

end SFLean.Full.W.RESID413
