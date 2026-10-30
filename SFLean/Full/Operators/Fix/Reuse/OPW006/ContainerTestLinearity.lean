module

public import SFLean.Full.Operators.Foundation
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

/-! Linearity of symmetric compactly supported smooth Euclidean jets. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Operators.Fix.Reuse.OPW006

open SFLean.Full.Operators

lemma ambientDerivative_zero (N : ℕ) (p : Direction N) :
    ambientDerivative N 0 p = 0 := by
  funext X
  simp [ambientDerivative]

lemma ambientDerivative_add {N : ℕ} {f g : Ambient N → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (p : Direction N) :
    ambientDerivative N (f + g) p = ambientDerivative N f p + ambientDerivative N g p := by
  funext X
  simp only [ambientDerivative, Pi.add_apply]
  rw [fderiv_add (hf.differentiable (by simp)).differentiableAt
    (hg.differentiable (by simp)).differentiableAt]
  rfl

lemma ambientDerivative_smul {N : ℕ} {f : Ambient N → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (c : ℂ) (p : Direction N) :
    ambientDerivative N (c • f) p = c • ambientDerivative N f p := by
  funext X
  simp only [ambientDerivative, Pi.smul_apply]
  rw [fderiv_const_smul (hf.differentiable (by simp)).differentiableAt c]
  rfl

lemma makeJet_zero {H ι : Type*} [AddCommGroup H] :
    makeJet (0 : H) (0 : ι → H) = (0 : FormJet H ι) := by
  apply PiLp.ext
  intro p
  cases p <;> rfl

lemma makeJet_add {H ι : Type*} [AddCommGroup H] (f g : H) (df dg : ι → H) :
    makeJet (f + g) (df + dg) = makeJet f df + makeJet g dg := by
  apply PiLp.ext
  intro p
  cases p <;> rfl

lemma makeJet_smul {H ι : Type*} [SMul ℂ H] (c : ℂ) (f : H) (df : ι → H) :
    makeJet (c • f) (c • df) = c • makeJet f df := by
  apply PiLp.ext
  intro p
  cases p <;> rfl

lemma containerSmoothJets_zero (N : ℕ) (U : Set R3) (a : ℝ) :
    (0 : ContainerJet N) ∈ containerSmoothJets N U a := by
  have hd : ∀ p, MemLp (ambientDerivative N 0 p) 2 (ambientLaw N) := by
    intro p
    rw [ambientDerivative_zero]
    exact MemLp.zero
  refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_, MemLp.zero, hd, ?_⟩
  · simp
  · intro σ X
    rfl
  · apply PiLp.ext
    intro p
    cases p <;> simp [makeJet, ambientDerivative_zero]

lemma containerSmoothJets_add {N : ℕ} {U : Set R3} {a : ℝ} {u v : ContainerJet N}
    (hu : u ∈ containerSmoothJets N U a) (hv : v ∈ containerSmoothJets N U a) :
    u + v ∈ containerSmoothJets N U a := by
  rcases hu with ⟨f, hfs, hfc, hfa, hfp, hf, hdf, rfl⟩
  rcases hv with ⟨g, hgs, hgc, hga, hgp, hg, hdg, rfl⟩
  have hd : ∀ p, MemLp (ambientDerivative N (f + g) p) 2 (ambientLaw N) := by
    intro p
    rw [ambientDerivative_add hfs hgs]
    exact (hdf p).add (hdg p)
  refine ⟨f + g, hfs.add hgs, hfc.add hgc,
    (tsupport_add f g).trans (union_subset hfa hga), ?_, hf.add hg, hd, ?_⟩
  · intro σ X
    simp only [Pi.add_apply, hfp, hgp]
  · rw [← makeJet_add]
    congr 1
    funext p
    simp only [Pi.add_apply]
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr ((hdf p).add (hdg p)) (hd p)
      (Filter.Eventually.of_forall fun X => (congrFun (ambientDerivative_add hfs hgs p) X).symm)

lemma containerSmoothJets_smul {N : ℕ} {U : Set R3} {a : ℝ} {u : ContainerJet N}
    (c : ℂ) (hu : u ∈ containerSmoothJets N U a) :
    c • u ∈ containerSmoothJets N U a := by
  rcases hu with ⟨f, hfs, hfc, hfa, hfp, hf, hdf, rfl⟩
  have hd : ∀ p, MemLp (ambientDerivative N (c • f) p) 2 (ambientLaw N) := by
    intro p
    rw [ambientDerivative_smul hfs]
    exact (hdf p).const_smul c
  refine ⟨c • f, hfs.const_smul c, hfc.smul_left,
    (tsupport_smul_subset_right (fun _ => c) f).trans hfa, ?_, hf.const_smul c, hd, ?_⟩
  · intro σ X
    simp only [Pi.smul_apply, hfp]
  · rw [← makeJet_smul]
    congr 1
    funext p
    simp only [Pi.smul_apply]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr ((hdf p).const_smul c) (hd p)
      (Filter.Eventually.of_forall fun X => (congrFun (ambientDerivative_smul hfs c p) X).symm)

/-- The smooth container jet set with its inherited complex linear operations. -/
def containerSmoothJetSubmodule (N : ℕ) (U : Set R3) (a : ℝ) :
    Submodule ℂ (ContainerJet N) where
  carrier := containerSmoothJets N U a
  zero_mem' := containerSmoothJets_zero N U a
  add_mem' := containerSmoothJets_add
  smul_mem' := by
    intro c u hu
    exact containerSmoothJets_smul c hu

theorem ContainerTestLinearityStatement_holds :
    SFLean.Full.Operators.ContainerTestLinearityStatement := by
  intro N U a
  exact ⟨containerSmoothJetSubmodule N U a, rfl⟩

end SFLean.Full.Operators.Fix.Reuse.OPW006
