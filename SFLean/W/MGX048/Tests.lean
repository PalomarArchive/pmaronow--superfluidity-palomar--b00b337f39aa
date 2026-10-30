module

public import SFLean.Full.Magnetic.GeneratorNodes
public import SFLean.W.OPW001.NamedLaw
public import OAI.Analysis.HardSphere.Conditioning.PartialAlgebra

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX048
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem test_continuous {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    Continuous f :=
  OAI.HardSphere.continuous_of_continuous_lift hf.1.continuous

theorem test_memLp {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    MemLp f 2 (Operators.torusLaw p.N p.M) := by
  rw [SFLean.Full.W.OPW001.OAINamedLawStatement_holds]
  exact (test_continuous hf).memLp_of_hasCompactSupport hf.2.1

def asSmooth {p : Problem} {f : State p → ℂ} (hf : Test p f) :
    OAI.HardSphere.smoothAlgebra p.N p.M :=
  ⟨⟨f, test_continuous hf⟩, hf.1⟩

theorem derivative_smooth {p : Problem} {f : State p → ℂ} (hf : Test p f)
    (d : Paths.Direction p.N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift p.N =>
        Operators.torusDerivative p.N p.M f d (Operators.project p.N p.M Y)) :=
  OAI.HardSphere.smoothPartial_smooth (asSmooth hf) d

theorem derivative_memLp {p : Problem} {f : State p → ℂ} (hf : Test p f)
    (d : Paths.Direction p.N) :
    MemLp (Operators.torusDerivative p.N p.M f d) 2 (Operators.torusLaw p.N p.M) := by
  rw [SFLean.Full.W.OPW001.OAINamedLawStatement_holds]
  exact (OAI.HardSphere.continuous_coordDerivative hf.1 d).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem second_derivative_memLp {p : Problem} {f : State p → ℂ} (hf : Test p f)
    (d e : Paths.Direction p.N) :
    MemLp (Operators.torusDerivative p.N p.M
      (Operators.torusDerivative p.N p.M f d) e) 2 (Operators.torusLaw p.N p.M) := by
  rw [SFLean.Full.W.OPW001.OAINamedLawStatement_holds]
  exact (OAI.HardSphere.continuous_coordDerivative (derivative_smooth hf d) e
    ).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def liftedCoefficient (p : Problem) (d : Paths.Direction p.N)
    (Y : Operators.Lift p.N) : ℝ :=
  (1/2 : ℝ) * Paths.cross3 p.field (WithLp.toLp 2 (Y d.1) - p.center) d.2

theorem liftedCoefficient_continuous (p : Problem) (d : Paths.Direction p.N) :
    Continuous (liftedCoefficient p d) := by
  rcases d with ⟨i, c⟩
  change Continuous (fun Y : Operators.Lift p.N => liftedCoefficient p (i,c) Y)
  fin_cases c <;> dsimp [liftedCoefficient, Paths.cross3, crossProduct] <;> fun_prop

theorem representative_measurable (p : Problem) :
    Measurable (Operators.representative p.N p.M) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro c
  exact (measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco p.M.val 0).measurable).comp
      ((measurable_pi_apply c).comp (measurable_pi_apply i))

theorem coefficient_lift (p : Problem) (d : Paths.Direction p.N) (X : State p) :
    coefficient p X d = liftedCoefficient p d (Operators.representative p.N p.M X) := rfl

theorem coefficient_measurable (p : Problem) (d : Paths.Direction p.N) :
    Measurable (fun X => coefficient p X d) := by
  simp_rw [coefficient_lift]
  exact (liftedCoefficient_continuous p d).measurable.comp (representative_measurable p)

theorem coefficient_bounded (p : Problem) (d : Paths.Direction p.N) :
    ∃ C : ℝ, ∀ X : State p, ‖coefficient p X d‖ ≤ C := by
  let upper : Operators.Lift p.N := fun _ _ => p.M.val
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : Operators.Lift p.N) upper)
    ).bddAbove_image (liftedCoefficient_continuous p d).norm.continuousOn
  refine ⟨C, fun X => hC ?_⟩
  refine ⟨Operators.representative p.N p.M X, ?_, rfl⟩
  constructor
  · intro i c
    exact (AddCircle.equivIco p.M.val 0 (X i c)).property.1
  · intro i c
    exact le_of_lt (by simpa only [Operators.representative, upper, zero_add] using
      (AddCircle.equivIco p.M.val 0 (X i c)).property.2)

theorem coefficient_memLp_top (p : Problem) (d : Paths.Direction p.N) :
    MemLp (fun X => (coefficient p X d : ℂ)) ∞ (Operators.torusLaw p.N p.M) := by
  obtain ⟨C, hC⟩ := coefficient_bounded p d
  apply memLp_top_of_bound
    (Complex.measurable_ofReal.comp (coefficient_measurable p d)).aestronglyMeasurable C
  exact Eventually.of_forall fun X => by
    simpa only [Function.comp_apply, Complex.norm_real] using hC X

theorem testHamiltonian_memLp {p : Problem} {f : State p → ℂ}
    (hp : Regular p) (hf : Test p f) :
    MemLp (testHamiltonian p f) 2 (Operators.torusLaw p.N p.M) := by
  classical
  have hV : MemLp (fun X => (p.potential X : ℂ)) ∞ (Operators.torusLaw p.N p.M) := by
    apply memLp_top_of_bound (Complex.measurable_ofReal.comp hp.2.measurable
      ).aestronglyMeasurable p.bound
    exact Eventually.of_forall fun X => by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using
        hp.1.2.2.2.2.2.1 X
  have hC (d : Paths.Direction p.N) :
      MemLp (fun X => (coefficient p X d : ℂ) ^ 2) ∞ (Operators.torusLaw p.N p.M) := by
    simpa only [pow_two] using
      (coefficient_memLp_top p d).fun_mul (coefficient_memLp_top p d)
  have hL := (memLp_finsetSum Finset.univ
    (fun d _ => second_derivative_memLp hf d d)).neg
  have hCD (d : Paths.Direction p.N) :
      MemLp (fun X => (coefficient p X d : ℂ) * Operators.torusDerivative p.N p.M f d X)
        2 (Operators.torusLaw p.N p.M) :=
    (coefficient_memLp_top p d).fun_mul (derivative_memLp hf d)
  have hD := (memLp_finsetSum Finset.univ (fun d _ => hCD d)).const_mul (2 * Complex.I)
  have hQ : MemLp (fun X => ((∑ d, (coefficient p X d : ℂ) ^ 2) + (p.potential X : ℂ)) * f X)
      2 (Operators.torusLaw p.N p.M) :=
    ((memLp_finsetSum Finset.univ (fun d _ => hC d)).add hV).fun_mul (test_memLp hf)
  convert (hL.add hD).add hQ using 1
  funext X
  simp [testHamiltonian]

end SFLean.Full.W.MGX048
