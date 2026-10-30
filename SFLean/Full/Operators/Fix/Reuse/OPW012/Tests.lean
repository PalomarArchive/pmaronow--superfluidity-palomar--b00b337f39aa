module

public import SFLean.Full.Operators.Foundation
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.Operators.Fix.Reuse.OPW012
open SFLean.Full.Operators

def testFunctions (N : ℕ) (U : Set R3) (a : ℝ) :
    Submodule ℂ (Ambient N → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ containerAllowed N U a ∧
    ∀ (σ : Equiv.Perm (Fin N)) X, f (ambientPermute σ X) = f X}
  zero_mem' := by
    refine ⟨contDiff_const, ?_, ?_, ?_⟩
    · simp [HasCompactSupport]
    · simp
    · intros; rfl
  add_mem' := by
    rintro f g ⟨hf, hfc, hfs, hfi⟩ ⟨hg, hgc, hgs, hgi⟩
    refine ⟨hf.add hg, hfc.add hgc, ?_, ?_⟩
    · exact (tsupport_add f g).trans (union_subset hfs hgs)
    · intro σ X
      simp only [Pi.add_apply, hfi σ X, hgi σ X]
  smul_mem' := by
    rintro c f ⟨hf, hfc, hfs, hfi⟩
    refine ⟨hf.const_smul c, hfc.smul_left, ?_, ?_⟩
    · exact (tsupport_smul_subset_right (fun _ => c) f).trans hfs
    · intro σ X
      simp only [Pi.smul_apply, hfi σ X]

theorem test_memLp {N : ℕ} {U : Set R3} {a : ℝ} (f : testFunctions N U a) :
    MemLp (f : Ambient N → ℂ) 2 (ambientLaw N) := by
  change MemLp _ _ (EuclideanSpace.basisFun (Direction N) ℝ).toBasis.addHaar
  exact f.property.1.continuous.memLp_of_hasCompactSupport f.property.2.1

theorem test_derivative_memLp {N : ℕ} {U : Set R3} {a : ℝ}
    (f : testFunctions N U a) (p : Direction N) :
    MemLp (ambientDerivative N f p) 2 (ambientLaw N) := by
  change MemLp _ _ (EuclideanSpace.basisFun (Direction N) ℝ).toBasis.addHaar
  apply Continuous.memLp_of_hasCompactSupport
  · exact (f.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact f.property.2.1.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.basisFun (Direction N) ℝ p)

def testScalar (N : ℕ) (U : Set R3) (a : ℝ) :
    testFunctions N U a →ₗ[ℂ] ContainerL2 N where
  toFun f := (test_memLp f).toLp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem testScalar_injective (N : ℕ) (U : Set R3) (a : ℝ) :
    Function.Injective (testScalar N U a) := by
  intro f g h
  apply Subtype.ext
  exact Measure.eq_of_ae_eq (μ := (EuclideanSpace.basisFun (Direction N) ℝ).toBasis.addHaar)
    ((MemLp.toLp_eq_toLp_iff (test_memLp f) (test_memLp g)).mp h)
    f.property.1.continuous g.property.1.continuous

def testJet (N : ℕ) (U : Set R3) (a : ℝ) :
    testFunctions N U a →ₗ[ℂ] ContainerJet N where
  toFun f := makeJet (testScalar N U a f)
    (fun p => (test_derivative_memLp f p).toLp (ambientDerivative N f p))
  map_add' f g := by
    apply PiLp.ext
    intro p
    cases p with
    | none => rfl
    | some p =>
      change (test_derivative_memLp (f + g) p).toLp _ =
        (test_derivative_memLp f p).toLp _ + (test_derivative_memLp g p).toLp _
      rw [← MemLp.toLp_add]
      apply MemLp.toLp_congr
      apply Filter.Eventually.of_forall
      intro X
      simp only [ambientDerivative, Submodule.coe_add, fderiv_add
        (f.property.1.differentiable (by simp) X)
        (g.property.1.differentiable (by simp) X), add_apply, Pi.add_apply]
  map_smul' c f := by
    apply PiLp.ext
    intro p
    cases p with
    | none => rfl
    | some p =>
      change (test_derivative_memLp (c • f) p).toLp _ =
        c • (test_derivative_memLp f p).toLp _
      rw [← MemLp.toLp_const_smul]
      apply MemLp.toLp_congr
      apply Filter.Eventually.of_forall
      intro X
      simp only [ambientDerivative, Submodule.coe_smul_of_tower, fderiv_const_smul
        (f.property.1.differentiable (by simp) X), smul_apply,
        Pi.smul_apply]

theorem scalar_testJet {N : ℕ} {U : Set R3} {a : ℝ} (f : testFunctions N U a) :
    scalar (testJet N U a f) = testScalar N U a f := rfl

theorem testJet_mem {N : ℕ} {U : Set R3} {a : ℝ} (f : testFunctions N U a) :
    testJet N U a f ∈ containerSmoothJets N U a :=
  ⟨f, f.property.1, f.property.2.1, f.property.2.2.1, f.property.2.2.2,
    test_memLp f, test_derivative_memLp f, rfl⟩

theorem testJet_injective (N : ℕ) (U : Set R3) (a : ℝ) :
    Function.Injective (testJet N U a) := by
  intro f g h
  exact testScalar_injective N U a (congrArg scalar h)

end SFLean.Full.Operators.Fix.Reuse.OPW012
