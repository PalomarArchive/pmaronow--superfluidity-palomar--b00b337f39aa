module

public import SFLean.W.HFKA01.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter ProbabilityTheory
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA01

lemma euclideanDerivative_zero (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι) :
    euclideanDerivative ι (0 : Euclidean ι → ℂ) p = 0 := by
  funext X
  simp [euclideanDerivative, fderiv_zero]

lemma smoothJets_zero (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)) :
    (0 : Jet ι) ∈ euclideanSmoothJets ι G := by
  refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, MemLp.zero, ?_, ?_⟩
  · simp
  · intro p
    rw [euclideanDerivative_zero]
    exact MemLp.zero
  · apply PiLp.ext
    intro p
    cases p <;> simp [makeJet, euclideanDerivative_zero]

lemma smoothJets_add {ι : Type} [Fintype ι] [DecidableEq ι] {G : Set (Euclidean ι)} {u v : Jet ι}
    (hu : u ∈ euclideanSmoothJets ι G) (hv : v ∈ euclideanSmoothJets ι G) :
    u + v ∈ euclideanSmoothJets ι G := by
  rcases hu with ⟨f, hfd, hfc, hfs, hf, hdf, rfl⟩
  rcases hv with ⟨g, hgd, hgc, hgs, hg, hdg, rfl⟩
  have hd (p : ι) : euclideanDerivative ι (f + g) p =
      euclideanDerivative ι f p + euclideanDerivative ι g p := by
    funext X
    simp only [euclideanDerivative, fderiv_add (hfd.differentiable (by simp) X)
      (hgd.differentiable (by simp) X), add_apply, Pi.add_apply]
  have hfg (p : ι) : MemLp (euclideanDerivative ι (f + g) p) 2 (euclideanLaw ι) := by
    rw [hd]
    exact (hdf p).add (hdg p)
  refine ⟨f + g, hfd.add hgd, hfc.add hgc, ?_, hf.add hg, hfg, ?_⟩
  · exact (tsupport_add f g).trans (union_subset hfs hgs)
  · apply PiLp.ext
    intro p
    cases p with
    | none => rfl
    | some p =>
      change (hdf p).toLp _ + (hdg p).toLp _ = (hfg p).toLp (euclideanDerivative ι (f + g) p)
      exact MemLp.toLp_congr ((hdf p).add (hdg p)) (hfg p)
        (Filter.Eventually.of_forall (fun X => congrFun (hd p).symm X))

lemma smoothJets_smul {ι : Type} [Fintype ι] [DecidableEq ι] {G : Set (Euclidean ι)} {u : Jet ι}
    (c : ℂ) (hu : u ∈ euclideanSmoothJets ι G) :
    c • u ∈ euclideanSmoothJets ι G := by
  rcases hu with ⟨f, hfd, hfc, hfs, hf, hdf, rfl⟩
  have hd (p : ι) : euclideanDerivative ι (c • f) p =
      c • euclideanDerivative ι f p := by
    funext X
    simp only [euclideanDerivative, fderiv_const_smul (hfd.differentiable (by simp) X) c,
      smul_apply, Pi.smul_apply]
  have hcf (p : ι) : MemLp (euclideanDerivative ι (c • f) p) 2 (euclideanLaw ι) := by
    rw [hd]
    exact (hdf p).const_smul c
  refine ⟨c • f, hfd.const_smul c, hfc.smul_left, ?_, hf.const_smul c, hcf, ?_⟩
  · exact (tsupport_smul_subset_right (fun _ => c) f).trans hfs
  · apply PiLp.ext
    intro p
    cases p with
    | none => exact (MemLp.toLp_const_smul c hf).symm
    | some p =>
      change c • (hdf p).toLp _ = (hcf p).toLp (euclideanDerivative ι (c • f) p)
      exact MemLp.toLp_congr ((hdf p).const_smul c) (hcf p)
        (Filter.Eventually.of_forall (fun X => congrFun (hd p).symm X))

/-- The labelled compact smooth jets form a complex linear subspace. -/
def smoothJetSubmodule (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)) :
    Submodule ℂ (Jet ι) where
  carrier := euclideanSmoothJets ι G
  zero_mem' := smoothJets_zero ι G
  add_mem' := smoothJets_add
  smul_mem' := fun c _ hu => smoothJets_smul c hu

def formSubmodule (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)) :
    Submodule ℂ (Jet ι) := (smoothJetSubmodule ι G).topologicalClosure

theorem formSubmodule_eq (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)) :
    (formSubmodule ι G : Set (Jet ι)) = euclideanFormDomain ι G := by
  rw [formSubmodule, Submodule.topologicalClosure_coe]
  rfl

end SFLean.Full.W.HFKA01
