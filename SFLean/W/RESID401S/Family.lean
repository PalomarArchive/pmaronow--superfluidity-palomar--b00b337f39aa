module

public import SFLean.W.RESID401S.Restriction
public import SFLean.W.RESID401S.Average
public import SFLean.W.RESID401S.AbstractFamily

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID401S
open Operators Contrib.BHYP Contrib.RESID301

theorem symmetric_family_of_source {N : ℕ} (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (v : ContainerJet N → ℝ)
    (K : Defs.Paths.Duration → Ambient N → Ambient N → ℂ) (M : ℝ)
    (hk : ∀ t, Measurable (Function.uncurry (K t)))
    (hbound : ∀ t, ∃ B : ℝ, ∀ X Y, ‖K t X Y‖ ≤ B)
    (hl : ∀ t X Y, X ∉ containerAllowed N U a → K t X Y = 0)
    (hr : ∀ t X Y, Y ∉ containerAllowed N U a → K t X Y = 0)
    (hc : ∀ t (σ : Equiv.Perm (Fin N)) X Y,
      K t (ambientPermute σ X) (ambientPermute σ Y) = K t X Y)
    (hsource : KernelEnergyStatement (ambientLaw N)
      (euclideanFormDomain (Direction N) (containerAllowed N U a)) v K M) :
    ∃ Q : ℝ → containerSpace N U a →L[ℂ] containerSpace N U a,
      FormEnergyFamily (containerFormDomain N U a) v Q M ∧
      ∀ t : Defs.Paths.Duration, ∀ f : containerSpace N U a,
        ∀ᵐ X ∂ambientLaw N,
          Integrable (fun Y => permutationAverage (K t) X Y * (f : ContainerL2 N) Y)
            (ambientLaw N) ∧
          (Q t.val f : ContainerL2 N) X =
            ∫ Y, permutationAverage (K t) X Y * (f : ContainerL2 N) Y ∂ambientLaw N := by
  let : SigmaFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  choose B hB using hbound
  obtain ⟨Q, hQ, hrow⟩ := kernel_family_restrict (ambientLaw N)
    (euclideanFormDomain (Direction N) (containerAllowed N U a))
    (containerFormDomain N U a) (HFKA07.container_domain_le_labelled U a)
    (HFKA07.container_carrier_le_labelled U a) v K M
    (containerAllowed N U a) ((containerGeometry N U a hU).1.measurableSet)
    (F2OP008.containerAllowed_measure_lt_top N U a hb).ne hk B hB hl hr
    (fun t f => symmetric_action_mem_space U a hU hb (K t) (hk t) (B t) (hB t)
      (hl t) (hr t) (hc t) f)
    (HFKA07.scalar_lift_iff U a hU) hsource
  refine ⟨Q, hQ, ?_⟩
  intro t f
  filter_upwards [hrow t f] with X hX
  have hav := permutationAverage_action U a hU (K t) f X hX.1
  exact ⟨hav.1, hX.2.trans hav.2.symm⟩

end SFLean.Full.W.RESID401S
