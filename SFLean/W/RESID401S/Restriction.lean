module

public import SFLean.W.RESID401.Restriction
public import SFLean.W.RESID315.BoundedAction
public import SFLean.W.HFKA07.Energy
public import SFLean.W.OPW010.CarrierDensity
public import SFLean.W.RESID401S.Inclusion
public import SFLean.W.RESID401S.Identification

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID401S
open Operators Contrib.BHYP Contrib.RESID301

variable {N : ℕ} (U : Set R3) (a : ℝ) (hU : IsOpen U)
  (hb : Bornology.IsBounded U)

def labelledInclusion : containerSpace N U a →ₗᵢ[ℂ]
    physicalSpace (H := ContainerL2 N)
      (euclideanFormDomain (Direction N) (containerAllowed N U a)) :=
  inclusionIsometry (H := ContainerL2 N) (containerSpace N U a)
    (physicalSpace (H := ContainerL2 N)
      (euclideanFormDomain (Direction N) (containerAllowed N U a)))
    (HFKA07.container_carrier_le_labelled U a)

variable (k : Ambient N → Ambient N → ℂ)
  (hk : Measurable (Function.uncurry k)) (B : ℝ)
  (hB : ∀ X Y, ‖k X Y‖ ≤ B)
  (hl : ∀ X Y, X ∉ containerAllowed N U a → k X Y = 0)
  (hr : ∀ X Y, Y ∉ containerAllowed N U a → k X Y = 0)
  (hc : ∀ (σ : Equiv.Perm (Fin N)) X Y,
    k (ambientPermute σ X) (ambientPermute σ Y) = k X Y)

include hU hb hk hB hl hr

theorem symmetric_action_memLp (f : ContainerL2 N) :
    MemLp (fun X => ∫ Y, k X Y * f Y ∂ambientLaw N) 2 (ambientLaw N) := by
  let : SigmaFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  exact RESID315.supported_kernel_action_memLp (ambientLaw N)
    (containerAllowed N U a) ((containerGeometry N U a hU).1.measurableSet)
    (F2OP008.containerAllowed_measure_lt_top N U a hb).ne
    k hk B hB hl hr f

include hc

theorem symmetric_action_mem_space (f : containerSpace N U a) :
    (symmetric_action_memLp U a hU hb k hk B hB hl hr f).toLp _ ∈
      containerSpace N U a := by
  change _ ∈ (containerSpace N U a : Set (ContainerL2 N))
  rw [OPW010.ContainerCarrierDensityStatement_holds N U a hU]
  constructor
  · filter_upwards [(symmetric_action_memLp U a hU hb k hk B hB hl hr f).coeFn_toLp]
      with X hX
    intro hout
    rw [hX]
    simp only [hl X _ hout, zero_mul, integral_zero]
  · intro σ
    filter_upwards [(symmetric_action_memLp U a hU hb k hk B hB hl hr f).coeFn_toLp,
      (OPW010.permutation_preserves σ).quasiMeasurePreserving.ae_eq_comp
        (symmetric_action_memLp U a hU hb k hk B hB hl hr f).coeFn_toLp] with X hX hp
    dsimp only [Function.comp_def] at hp
    rw [hp, hX]
    calc
      _ = ∫ Y, k (ambientPermute σ X) (ambientPermute σ Y) *
          (f : ContainerL2 N) (ambientPermute σ Y) ∂ambientLaw N :=
        ((OPW010.permutation_preserves σ).integral_comp
          (OPW010.permutation σ).toHomeomorph.measurableEmbedding
          (fun Y => k (ambientPermute σ X) Y * (f : ContainerL2 N) Y)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [(OPW010.carrier_subset_physical N U a hU f.property).2 σ]
          with Y hY
        rw [hc, hY]

end SFLean.Full.W.RESID401S
