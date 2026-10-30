module

public import SFLean.Full.Operators.Foundation
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.W.OPW020
open SFLean.Full.Operators

lemma ambientDerivative_zero (N : ℕ) (p : Direction N) :
    ambientDerivative N (0 : Ambient N → ℂ) p = 0 := by
  funext X
  simp [ambientDerivative, fderiv_zero]

lemma smoothJets_zero (N : ℕ) (U : Set R3) (a : ℝ) :
    (0 : ContainerJet N) ∈ containerSmoothJets N U a := by
  refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_, MemLp.zero, ?_, ?_⟩
  · simp
  · intro σ X
    rfl
  · intro p
    rw [ambientDerivative_zero]
    exact MemLp.zero
  · apply PiLp.ext
    intro p
    cases p <;> simp [makeJet, ambientDerivative_zero]

lemma smoothJets_add {N : ℕ} {U : Set R3} {a : ℝ} {u v : ContainerJet N}
    (hu : u ∈ containerSmoothJets N U a) (hv : v ∈ containerSmoothJets N U a) :
    u + v ∈ containerSmoothJets N U a := by
  rcases hu with ⟨f, hfd, hfc, hfs, hsymf, hf, hdf, rfl⟩
  rcases hv with ⟨g, hgd, hgc, hgs, hsymg, hg, hdg, rfl⟩
  have hd (p : Direction N) : ambientDerivative N (f + g) p =
      ambientDerivative N f p + ambientDerivative N g p := by
    funext X
    simp only [ambientDerivative, fderiv_add (hfd.differentiable (by simp) X)
      (hgd.differentiable (by simp) X), add_apply, Pi.add_apply]
  have hfg (p : Direction N) : MemLp (ambientDerivative N (f + g) p) 2 (ambientLaw N) := by
    rw [hd]
    exact (hdf p).add (hdg p)
  refine ⟨f + g, hfd.add hgd, hfc.add hgc, ?_, ?_, hf.add hg, hfg, ?_⟩
  · exact (tsupport_add f g).trans (union_subset hfs hgs)
  · intro σ X
    simp only [Pi.add_apply, hsymf, hsymg]
  · apply PiLp.ext
    intro p
    cases p with
    | none => rfl
    | some p =>
      change (hdf p).toLp _ + (hdg p).toLp _ = (hfg p).toLp (ambientDerivative N (f + g) p)
      exact MemLp.toLp_congr ((hdf p).add (hdg p)) (hfg p)
        (Filter.Eventually.of_forall (fun X => congrFun (hd p).symm X))

lemma smoothJets_smul {N : ℕ} {U : Set R3} {a : ℝ} {u : ContainerJet N}
    (c : ℂ) (hu : u ∈ containerSmoothJets N U a) :
    c • u ∈ containerSmoothJets N U a := by
  rcases hu with ⟨f, hfd, hfc, hfs, hsym, hf, hdf, rfl⟩
  have hd (p : Direction N) : ambientDerivative N (c • f) p =
      c • ambientDerivative N f p := by
    funext X
    simp only [ambientDerivative, fderiv_const_smul (hfd.differentiable (by simp) X) c,
      smul_apply, Pi.smul_apply]
  have hcf (p : Direction N) : MemLp (ambientDerivative N (c • f) p) 2 (ambientLaw N) := by
    rw [hd]
    exact (hdf p).const_smul c
  refine ⟨c • f, hfd.const_smul c, hfc.smul_left, ?_, ?_, hf.const_smul c, hcf, ?_⟩
  · exact (tsupport_smul_subset_right (fun _ => c) f).trans hfs
  · intro σ X
    simp only [Pi.smul_apply, hsym]
  · apply PiLp.ext
    intro p
    cases p with
    | none => exact (MemLp.toLp_const_smul c hf).symm
    | some p =>
      change c • (hdf p).toLp _ = (hcf p).toLp (ambientDerivative N (c • f) p)
      exact MemLp.toLp_congr ((hdf p).const_smul c) (hcf p)
        (Filter.Eventually.of_forall (fun X => congrFun (hd p).symm X))

/-- The smooth symmetric graph is a complex linear subspace. -/
def smoothJetSubmodule (N : ℕ) (U : Set R3) (a : ℝ) : Submodule ℂ (ContainerJet N) where
  carrier := containerSmoothJets N U a
  zero_mem' := smoothJets_zero N U a
  add_mem' := smoothJets_add
  smul_mem' := fun c _ hu => smoothJets_smul c hu

/-- The exact closure appearing in the frozen form domain. -/
def closedJetSubmodule (N : ℕ) (U : Set R3) (a : ℝ) : Submodule ℂ (ContainerJet N) :=
  (smoothJetSubmodule N U a).topologicalClosure

lemma closedJetSubmodule_carrier (N : ℕ) (U : Set R3) (a : ℝ) :
    (closedJetSubmodule N U a : Set (ContainerJet N)) = containerFormDomain N U a := by
  rw [closedJetSubmodule, Submodule.topologicalClosure_coe]
  rfl

end SFLean.Full.W.OPW020
