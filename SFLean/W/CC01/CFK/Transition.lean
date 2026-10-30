module

public import SFLean.W.CC01.CDT.Rows
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.CC01.CFK

def action (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (f : containerSpace N U a) : containerSpace N U a :=
  ⟨(CDT.action_memLp N U a hU hb t ht f).toLp _,
    CDT.action_mem_space N U a hU hb t ht f⟩

theorem action_ae (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (f : containerSpace N U a) :
    ∀ᵐ X ∂ambientLaw N, (action N U a hU hb t ht f : ContainerL2 N) X =
      ∫ Y, Fix2.OP.containerKernel N U a t X Y * (f : ContainerL2 N) Y ∂ambientLaw N :=
  (CDT.action_memLp N U a hU hb t ht f).coeFn_toLp

theorem action_add (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (f g : containerSpace N U a) :
    action N U a hU hb t ht (f + g) =
      action N U a hU hb t ht f + action N U a hU hb t ht g := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [action_ae N U a hU hb t ht (f + g),
    action_ae N U a hU hb t ht f, action_ae N U a hU hb t ht g,
    Lp.coeFn_add (action N U a hU hb t ht f : ContainerL2 N)
      (action N U a hU hb t ht g : ContainerL2 N)] with X hfg hf hg hadd
  change (action N U a hU hb t ht (f + g) : ContainerL2 N) X =
    ((action N U a hU hb t ht f : ContainerL2 N) +
      (action N U a hU hb t ht g : ContainerL2 N)) X
  rw [hadd, hfg]
  simp only [Pi.add_apply]
  rw [hf, hg, ← integral_add
    (CDT.kernel_mul_integrable N U a hU hb t ht f X)
    (CDT.kernel_mul_integrable N U a hU hb t ht g X)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (f : ContainerL2 N) (g : ContainerL2 N)] with Y hY
  change Fix2.OP.containerKernel N U a t X Y * ((f : ContainerL2 N) + g) Y = _
  rw [hY]
  simp only [Pi.add_apply, mul_add]

theorem action_smul (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (c : ℂ) (f : containerSpace N U a) :
    action N U a hU hb t ht (c • f) = c • action N U a hU hb t ht f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [action_ae N U a hU hb t ht (c • f),
    action_ae N U a hU hb t ht f,
    Lp.coeFn_smul c (action N U a hU hb t ht f : ContainerL2 N)] with X hcf hf hc
  change (action N U a hU hb t ht (c • f) : ContainerL2 N) X =
    (c • (action N U a hU hb t ht f : ContainerL2 N)) X
  rw [hc, hcf]
  simp only [Pi.smul_apply]
  rw [hf, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c (f : ContainerL2 N)] with Y hY
  change Fix2.OP.containerKernel N U a t X Y * (c • (f : ContainerL2 N)) Y = _
  rw [hY]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

def actionLinearMap (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t) :
    containerSpace N U a →ₗ[ℂ] containerSpace N U a where
  toFun := action N U a hU hb t ht
  map_add' := action_add N U a hU hb t ht
  map_smul' := action_smul N U a hU hb t ht

theorem actionLinearMap_symmetric (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t) :
    (actionLinearMap N U a hU hb t ht).IsSymmetric := by
  intro f g
  exact (CDT.action_symmetric N U a hU hb t ht g f).symm

/-- The nonpositive-time value is the identity on the physical carrier. -/
def transition (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) :
    containerSpace N U a →L[ℂ] containerSpace N U a :=
  if ht : 0 < t then
    (actionLinearMap_symmetric N U a hU hb t ht).toSelfAdjoint.val else 1

theorem transition_pos (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (f : containerSpace N U a) :
    transition N U a hU hb t f = action N U a hU hb t ht f := by
  simp only [transition, dite_eq_left ht]
  rfl

theorem transition_zero (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) : transition N U a hU hb 0 = 1 := by
  simp [transition]

theorem transition_selfAdjoint (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) : IsSelfAdjoint (transition N U a hU hb t) := by
  unfold transition
  split_ifs with ht
  · exact (actionLinearMap_symmetric N U a hU hb t ht).toSelfAdjoint.property
  · exact IsSelfAdjoint.one (containerSpace N U a →L[ℂ] containerSpace N U a)

theorem transition_pairing (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (f g : containerSpace N U a) :
    inner ℂ g (transition N U a hU hb t f) =
      ∫ z, star ((g : ContainerL2 N) z.1) * Fix2.OP.containerKernel N U a t z.1 z.2 *
        (f : ContainerL2 N) z.2 ∂((ambientLaw N).prod (ambientLaw N)) := by
  rw [transition_pos N U a hU hb t ht]
  exact CDT.action_pairing N U a hU hb t ht f g

end SFLean.Full.W.CC01.CFK
