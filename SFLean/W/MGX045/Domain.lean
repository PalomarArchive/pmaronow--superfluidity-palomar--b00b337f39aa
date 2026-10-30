module

public import SFLean.Full.Magnetic.FormNodes
public import SFLean.W.OPW005.TorusTestLinearity

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace SFLean.Full.W.MGX045

open SFLean.Full.Magnetic
open SFLean.Full.Defs

theorem smoothJets_zero (p : Problem) : (0 : Jet p) ∈ smoothJets p := by
  have hg : ∀ d : Paths.Direction p.N,
      MemLp (Operators.torusDerivative p.N p.M 0 d) 2 (Operators.torusLaw p.N p.M) := by
    intro d
    rw [OPW005.torusDerivative_zero]
    exact MemLp.zero
  refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, MemLp.zero, hg, ?_⟩
  · simp
  · simp only [OPW005.torusDerivative_zero, MemLp.toLp_zero]
    exact (OPW005.makeJet_zero (H := Hilbert p) (ι := Paths.Direction p.N)).symm

theorem smoothJets_add {p : Problem} {u v : Jet p}
    (hu : u ∈ smoothJets p) (hv : v ∈ smoothJets p) : u + v ∈ smoothJets p := by
  rcases hu with ⟨f, hfs, hfc, hfd, hf, hfg, rfl⟩
  rcases hv with ⟨g, hgs, hgc, hgd, hg, hgg, rfl⟩
  have hgrad : ∀ d : Paths.Direction p.N,
      MemLp (Operators.torusDerivative p.N p.M (f + g) d) 2
        (Operators.torusLaw p.N p.M) := by
    intro d
    rw [OPW005.torusDerivative_add hfs hgs]
    exact (hfg d).add (hgg d)
  refine ⟨f + g, hfs.add hgs, hfc.add hgc,
    (tsupport_add _ _).trans (union_subset hfd hgd), hf.add hg, hgrad, ?_⟩
  apply PiLp.ext
  intro d
  cases d with
  | none => rfl
  | some d =>
    change (hfg d).toLp _ + (hgg d).toLp _ = (hgrad d).toLp _
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall
      (congrFun (OPW005.torusDerivative_add hfs hgs d).symm)

theorem smoothJets_smul {p : Problem} {u : Jet p} (c : ℂ)
    (hu : u ∈ smoothJets p) : c • u ∈ smoothJets p := by
  rcases hu with ⟨f, hfs, hfc, hfd, hf, hfg, rfl⟩
  have hgrad : ∀ d : Paths.Direction p.N,
      MemLp (Operators.torusDerivative p.N p.M (c • f) d) 2
        (Operators.torusLaw p.N p.M) := by
    intro d
    rw [OPW005.torusDerivative_smul hfs]
    exact (hfg d).const_smul c
  refine ⟨c • f, hfs.const_smul c, hfc.smul_left,
    (tsupport_smul_subset_right (fun _ => c) f).trans hfd,
    hf.const_smul c, hgrad, ?_⟩
  apply PiLp.ext
  intro d
  cases d with
  | none => rfl
  | some d =>
    change c • (hfg d).toLp _ = (hgrad d).toLp _
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall
      (congrFun (OPW005.torusDerivative_smul hfs c d).symm)

def smoothSubmodule (p : Problem) : Submodule ℂ (Jet p) where
  carrier := smoothJets p
  zero_mem' := smoothJets_zero p
  add_mem' := smoothJets_add
  smul_mem' := fun c _ hu => smoothJets_smul c hu

def domainSubmodule (p : Problem) : Submodule ℂ (Jet p) :=
  (smoothSubmodule p).topologicalClosure

theorem domainSubmodule_carrier (p : Problem) :
    (domainSubmodule p : Set (Jet p)) = formDomain p := rfl

theorem smoothJet_eq_testJet {p : Problem} {v : Jet p} (hv : v ∈ smoothJets p) :
    ∃ g, Test p g ∧ v = testJet p g := by
  rcases hv with ⟨g, hs, hc, hd, hf, hg, rfl⟩
  refine ⟨g, ⟨hs, hc, hd⟩, ?_⟩
  simp only [testJet, toL2, dite_eq_left hf, dite_eq_left (hg _)]

end SFLean.Full.W.MGX045
