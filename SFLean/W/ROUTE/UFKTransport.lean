module

public import SFLean.W.CLOSE3.Imports
public import SFLean.W.UFK.Port.W_CFD23_Kernel
public import SFLean.W.UFK.Port.W_RESID402_Transport

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.ROUTE
open Thermal.Energy Contrib Contrib.RESID303 Contrib.CFD23 RESID402S

theorem ufkLabelledFamily (hfk : Contrib.UFK.BasisStatement) (q : SUPC.Job)
    (hp : parametersValid (CFD.energy q)) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) :
    ∃ (M : ℝ) (P : ℝ →
        energyCarrier (labelledForm (CFD.energy q).geometry (radius (CFD.energy q)) j) →L[ℂ]
        energyCarrier (labelledForm (CFD.energy q).geometry (radius (CFD.energy q)) j)),
      0 ≤ M ∧ FormEnergyFamily
        (labelledForm (CFD.energy q).geometry (radius (CFD.energy q)) j) W P M ∧
      ∀ t, 0 < t → ∀ f,
        ∀ᵐ X ∂configLaw (CFD.energy q).geometry j,
          ((P t f : energyCarrier
            (labelledForm (CFD.energy q).geometry (radius (CFD.energy q)) j)) :
              Scalar (CFD.energy q).geometry j) X =
            ∫ Y, labelledKernel q (radius (CFD.energy q)) j W t X Y *
              (f : Scalar (CFD.energy q).geometry j) Y
                ∂configLaw (CFD.energy q).geometry j := by
  obtain ⟨M, hM, hcoord⟩ := UFK.P_W_CFD23_coordinateKernel_energy hfk q hp (radius (CFD.energy q)) j W hW
  have he := labelled_energy q j W hW M hcoord
  rw [← hilbert_labelled_eq] at he
  obtain ⟨P, hP, hpair⟩ := family_of_kernelEnergy _ W _ M he
  exact ⟨M, P, hM, hP, labelled_action_of_pairings q hp _ j W hW P hpair⟩

theorem ufkProjectedTransport_holds :
    SFLean.Full.Contrib.UFK.P_Contrib_RESID4_ProjectedContainerTransportStatement := by
  intro hfk _hcore q hp n _hn _hne b W hW
  obtain ⟨M, P, hM, hP, hact⟩ := ufkLabelledFamily hfk q hp (n+1) W hW
  let D := labelledForm (CFD.energy q).geometry (radius (CFD.energy q)) (n+1)
  let E := projectedForm (CFD.energy q).geometry (radius (CFD.energy q)) n b
  have hED : E ≤ D := projected_le_labelled _ _ n b
  have hcar : energyCarrier E ≤ energyCarrier D := carrier_mono hED
  let i := carrierInclusion hcar
  have hinv (t : ℝ) (ht : 0 ≤ t) (f : energyCarrier E) :
      (P t (i f) : Scalar (CFD.energy q).geometry (n+1)) ∈ energyCarrier E := by
    by_cases ht0 : t = 0
    · rw [ht0, hP.1]
      exact f.property
    have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    apply invariant_mem_projected _ _ n b (P t (i f)).property
    have hf := projected_invariant _ _ n b f.property
    have ha := hact t ht' (i f)
    cases b
    · intro π
      exact action_invariant q hp _ (n+1) W hW t ht' (ARM.fixZero n π)
        (f : Scalar (CFD.energy q).geometry (n+1))
        (P t (i f) : Scalar (CFD.energy q).geometry (n+1)) (hf π) ha
    · intro π
      exact action_invariant q hp _ (n+1) W hW t ht' π
        (f : Scalar (CFD.energy q).geometry (n+1))
        (P t (i f) : Scalar (CFD.energy q).geometry (n+1)) (hf π) ha
  obtain ⟨Q, hQ, hQa⟩ := family_restrict D E hED hcar W P M hP hinv
    (projected_scalar_lift _ _ n b)
  refine ⟨M, Q, hM, hQ, ?_⟩
  intro _hrow f
  have ht : 0 < (CFD.energy q).T⁻¹/2 := div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)
  have he : (Q ((CFD.energy q).T⁻¹/2) f : Scalar (CFD.energy q).geometry (n+1)) =
      (P ((CFD.energy q).T⁻¹/2) (i f) : Scalar (CFD.energy q).geometry (n+1)) :=
    congrArg Subtype.val (hQa _ ht.le f)
  rw [he]
  filter_upwards [hact _ ht (i f)] with X hX
  exact hX.trans (projected_action_eq_labelled q hp n b W hW f X).symm

end SFLean.Full.W.ROUTE
