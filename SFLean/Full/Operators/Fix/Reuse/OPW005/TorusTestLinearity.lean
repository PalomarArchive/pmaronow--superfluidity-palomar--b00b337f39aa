module

public import SFLean.Full.Operators.Foundation
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Algebra.Support

@[expose] public section

/-! Linearity of symmetric smooth torus jets with the named configuration law. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Operators.Fix.Reuse.OPW005

open SFLean.Full.Operators

lemma torusDerivative_zero (N : ℕ) (L : Length) (p : Direction N) :
    torusDerivative N L 0 p = 0 := by
  funext X
  simp [torusDerivative]

lemma torusDerivative_add {N : ℕ} {L : Length}
    {f g : Configuration N L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => f (project N L Y)))
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => g (project N L Y))) (p : Direction N) :
    torusDerivative N L (f + g) p = torusDerivative N L f p + torusDerivative N L g p := by
  funext X
  simp only [torusDerivative, Pi.add_apply]
  rw [fderiv_fun_add (hf.differentiable (by simp)).differentiableAt
    (hg.differentiable (by simp)).differentiableAt]
  rfl

lemma torusDerivative_smul {N : ℕ} {L : Length}
    {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => f (project N L Y))) (c : ℂ) (p : Direction N) :
    torusDerivative N L (c • f) p = c • torusDerivative N L f p := by
  funext X
  simp only [torusDerivative, Pi.smul_apply]
  rw [fderiv_fun_const_smul (hf.differentiable (by simp)).differentiableAt c]
  rfl

lemma makeJet_zero {H ι : Type*} [AddCommGroup H] :
    makeJet (0 : H) (0 : ι → H) = 0 := by
  apply PiLp.ext
  intro p
  cases p <;> rfl

lemma zero_mem_torusSmoothJets (N : ℕ) (L : Length) (a : ℝ) :
    (0 : TorusJet N L) ∈ torusSmoothJets N L a := by
  have hg : ∀ p : Direction N, MemLp (torusDerivative N L 0 p) 2 (torusLaw N L) := by
    intro p
    rw [torusDerivative_zero]
    exact MemLp.zero
  refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_, MemLp.zero, hg, ?_⟩
  · simp
  · intro σ X
    rfl
  · simp only [torusDerivative_zero, MemLp.toLp_zero]
    exact (makeJet_zero (H := TorusL2 N L) (ι := Direction N)).symm

lemma add_mem_torusSmoothJets {N : ℕ} {L : Length} {a : ℝ} {u v : TorusJet N L}
    (hu : u ∈ torusSmoothJets N L a) (hv : v ∈ torusSmoothJets N L a) :
    u + v ∈ torusSmoothJets N L a := by
  rcases hu with ⟨f, hfs, hfc, hfa, hfy, hf, hfg, rfl⟩
  rcases hv with ⟨g, hgs, hgc, hga, hgy, hg, hgg, rfl⟩
  have hgrad : ∀ p : Direction N,
      MemLp (torusDerivative N L (f + g) p) 2 (torusLaw N L) := by
    intro p
    rw [torusDerivative_add hfs hgs]
    exact (hfg p).add (hgg p)
  refine ⟨f + g, hfs.add hgs, hfc.add hgc,
    (tsupport_add _ _).trans (union_subset hfa hga), ?_, hf.add hg, hgrad, ?_⟩
  · intro σ X
    change f (torusPermute σ X) + g (torusPermute σ X) = f X + g X
    rw [hfy σ X, hgy σ X]
  · apply PiLp.ext
    intro p
    cases p with
    | none => rfl
    | some p =>
      change (hfg p).toLp _ + (hgg p).toLp _ = (hgrad p).toLp _
      rw [← MemLp.toLp_add]
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (congrFun (torusDerivative_add hfs hgs p).symm)

lemma smul_mem_torusSmoothJets {N : ℕ} {L : Length} {a : ℝ} {u : TorusJet N L}
    (c : ℂ) (hu : u ∈ torusSmoothJets N L a) :
    c • u ∈ torusSmoothJets N L a := by
  rcases hu with ⟨f, hfs, hfc, hfa, hfy, hf, hfg, rfl⟩
  have hgrad : ∀ p : Direction N,
      MemLp (torusDerivative N L (c • f) p) 2 (torusLaw N L) := by
    intro p
    rw [torusDerivative_smul hfs]
    exact (hfg p).const_smul c
  refine ⟨c • f, hfs.const_smul c, hfc.smul_left,
    (tsupport_smul_subset_right (fun _ => c) f).trans hfa, ?_,
    hf.const_smul c, hgrad, ?_⟩
  · intro σ X
    change c • f (torusPermute σ X) = c • f X
    rw [hfy σ X]
  · apply PiLp.ext
    intro p
    cases p with
    | none => rfl
    | some p =>
      change c • (hfg p).toLp _ = (hgrad p).toLp _
      rw [← MemLp.toLp_const_smul]
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (congrFun (torusDerivative_smul hfs c p).symm)

def torusSmoothSubmodule (N : ℕ) (L : Length) (a : ℝ) : Submodule ℂ (TorusJet N L) where
  carrier := torusSmoothJets N L a
  zero_mem' := zero_mem_torusSmoothJets N L a
  add_mem' := add_mem_torusSmoothJets
  smul_mem' := fun c _ hu => smul_mem_torusSmoothJets c hu

theorem TorusTestLinearityStatement_holds : SFLean.Full.Operators.TorusTestLinearityStatement := by
  intro N L a
  exact ⟨torusSmoothSubmodule N L a, rfl⟩

end SFLean.Full.Operators.Fix.Reuse.OPW005
