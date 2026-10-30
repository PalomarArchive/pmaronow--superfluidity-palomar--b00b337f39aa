module

public import SFLean.W.MGX042.Torus

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate

namespace SFLean.Full.W.MGX042
open SFLean.Full.Defs SFLean.Full.Operators

def liftedCoefficient (p : Magnetic.Problem) (d : Direction p.N) (Y : Lift p.N) : ℂ :=
  ((1/2 : ℝ) * Paths.cross3 p.field
    (WithLp.toLp 2 (Y d.1) - p.center) d.2 : ℝ)

theorem liftedCoefficient_continuous (p : Magnetic.Problem) (d : Direction p.N) :
    Continuous (liftedCoefficient p d) := by
  rcases d with ⟨i, c⟩
  change Continuous (fun Y => liftedCoefficient p (i, c) Y)
  fin_cases c <;>
    simp only [liftedCoefficient, Paths.cross3, crossProduct, LinearMap.mk₂_apply,
      WithLp.ofLp_toLp, PiLp.sub_apply] <;> fun_prop

theorem coefficient_measurable (p : Magnetic.Problem) (d : Direction p.N) :
    Measurable (fun X => (Magnetic.coefficient p X d : ℂ)) := by
  have hr : Measurable (representative p.N p.M) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro c
    exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco p.M.val 0).measurable.comp
      ((measurable_pi_apply c).comp (measurable_pi_apply i)))
  change Measurable (liftedCoefficient p d ∘ representative p.N p.M)
  exact (liftedCoefficient_continuous p d).measurable.comp hr

theorem coefficient_bounded (p : Magnetic.Problem) (d : Direction p.N) :
    ∃ B : ℝ, ∀ X, ‖(Magnetic.coefficient p X d : ℂ)‖ ≤ B := by
  change ∃ B : ℝ, ∀ X, ‖liftedCoefficient p d (representative p.N p.M X)‖ ≤ B
  obtain ⟨B, hB⟩ := ((isCompact_Icc : IsCompact
    (Icc (0 : Lift p.N) (fun _ _ => p.M.val))).image
      (liftedCoefficient_continuous p d)).isBounded.exists_norm_le
  refine ⟨B, fun X => hB _ ⟨representative p.N p.M X, ?_, rfl⟩⟩
  constructor
  · intro i c
    exact (AddCircle.equivIco p.M.val 0 (X i c)).property.1
  · intro i c
    exact (show (AddCircle.equivIco p.M.val 0 (X i c)).val < p.M.val by
      simpa using (AddCircle.equivIco p.M.val 0 (X i c)).property.2).le

theorem coefficient_top (p : Magnetic.Problem) (d : Direction p.N) :
    MemLp (fun X => (Magnetic.coefficient p X d : ℂ)) ∞ (torusLaw p.N p.M) := by
  obtain ⟨B, hB⟩ := coefficient_bounded p d
  exact memLp_top_of_bound (coefficient_measurable p d).aestronglyMeasurable B
    (Eventually.of_forall hB)

theorem coefficient_line (p : Magnetic.Problem) (d : Direction p.N)
    (X : Magnetic.State p) (t : AddCircle p.M.val) :
    Magnetic.coefficient p (OAI.HardSphere.coordinateLine X d t) d =
      Magnetic.coefficient p X d := by
  rcases d with ⟨i, c⟩
  fin_cases c <;>
    simp [Magnetic.coefficient, Paths.cross3, crossProduct, Paths.representative,
      OAI.HardSphere.coordinateLine, PiLp.sub_apply]

def coefficientMul (p : Magnetic.Problem) (d : Direction p.N) :
    Magnetic.Hilbert p →L[ℂ] Magnetic.Hilbert p :=
  OAI.L2Multiplier.clm _ (coefficient_top p d)

theorem coefficientMul_coe (p : Magnetic.Problem) (d : Direction p.N)
    (u : Magnetic.Hilbert p) :
    coefficientMul p d u =ᵐ[torusLaw p.N p.M] fun X =>
      (Magnetic.coefficient p X d : ℂ) * u X :=
  OAI.L2Multiplier.coe_clm _ (coefficient_top p d) u

theorem coefficientMul_inner (p : Magnetic.Problem) (d : Direction p.N)
    (u v : Magnetic.Hilbert p) :
    inner ℂ u (coefficientMul p d v) = inner ℂ (coefficientMul p d u) v := by
  simpa only [coefficientMul, Complex.conj_ofReal] using
    OAI.L2Multiplier.inner_clm_right (fun X => (Magnetic.coefficient p X d : ℂ))
      (coefficient_top p d) u v

end SFLean.Full.W.MGX042
