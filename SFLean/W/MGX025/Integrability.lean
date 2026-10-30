module

public import SFLean.Full.Magnetic.CompletionNodes
public import SFLean.W.OPW015.AngularIntegrability

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX025

open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Magnetic hiding R3

theorem container_bounded (g : Gas) (hg : ValidGas g) :
    Bornology.IsBounded (container g) := by
  have hc : Continuous (fun x : R3 => g.L.val • x) :=
    (continuous_id : Continuous (fun x : R3 => x)).const_smul g.L.val
  exact (hg.2.2.2.1.isCompact_closure.image hc).isBounded.subset
      (Set.image_mono subset_closure)

theorem coefficient_scalar_memLp {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : Bornology.IsBounded U) (center field : R3) (u : ContainerJet N)
    (hu : u ∈ containerFormDomain N U a) (p : Direction N) :
    MemLp (fun X => (containerCoefficient center field X p : ℂ) * scalar u X)
      2 (ambientLaw N) := by
  obtain ⟨C, hC⟩ := OPW015.cross3_component_bound hU field center p.2
  have hc : Continuous (fun X : Ambient N =>
      (cross3 field (position X p.1 - center) p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((OPW015.continuous_cross3_component field center p.2).comp
        (OPW015.continuous_position p.1))
  have hm : MemLp (fun X : Ambient N =>
      (cross3 field (position X p.1 - center) p.2 : ℂ) * scalar u X)
      2 (ambientLaw N) := by
    apply (Lp.memLp (scalar u)).of_le_mul (c := C)
      (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (scalar u)))
    filter_upwards [OPW015.domain_scalar_support hu] with X hX
    change ‖(cross3 field (position X p.1 - center) p.2 : ℂ) * scalar u X‖ ≤
      C * ‖scalar u X‖
    by_cases hx : X ∈ containerAllowed N U a
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _ (hx.1 p.1)) (norm_nonneg _)
    · simp [hX hx]
  convert hm.const_mul (1 / 2 : ℂ) using 1
  funext X
  simp only [containerCoefficient, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  exact mul_assoc _ _ _

theorem covariant_gradient_memLp {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : Bornology.IsBounded U) (center field : R3) (u : ContainerJet N)
    (hu : u ∈ containerFormDomain N U a) (p : Direction N) :
    MemLp (fun X => -Complex.I * gradient u p X -
      (containerCoefficient center field X p : ℂ) * scalar u X)
      2 (ambientLaw N) :=
  ((Lp.memLp (gradient u p)).const_mul (-Complex.I)).sub
    (coefficient_scalar_memLp hU center field u hu p)

theorem magnetic_integrable {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : Bornology.IsBounded U) (center field : R3) (v u : ContainerJet N)
    (hv : v ∈ containerFormDomain N U a) (hu : u ∈ containerFormDomain N U a) :
    Integrable (containerMagneticIntegrand center field v u) (ambientLaw N) := by
  apply integrable_finsetSum
  intro p _
  exact ((covariant_gradient_memLp hU center field v hv p).star).integrable_mul
    (covariant_gradient_memLp hU center field u hu p)

theorem N20AngularIntegrabilityStatement_holds :
    SFLean.Full.Magnetic.N20AngularIntegrabilityStatement := by
  intro g hg center field v hv u hu
  exact ⟨OPW015.angular_integrable (container_bounded g hg) field center u v hv,
    magnetic_integrable (container_bounded g hg) center field v u hv hu⟩

end SFLean.Full.W.MGX025
