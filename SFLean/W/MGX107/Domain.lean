module

public import SFLean.Full.Magnetic.SpectralNodes
public import SFLean.W.OPW005.TorusTestLinearity
public import SFLean.W.OPW007.TorusInjective

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX107
open SFLean.Full.Magnetic SFLean.Full.Operators

theorem testJet_eq (p : Problem) (f : State p → ℂ)
    (hf : MemLp f 2 (torusLaw p.N p.M))
    (hg : ∀ d, MemLp (torusDerivative p.N p.M f d) 2 (torusLaw p.N p.M)) :
    testJet p f = makeJet (hf.toLp f) (fun d => (hg d).toLp _) := by
  simp only [testJet, toL2, dite_eq_left hf, dite_eq_left (hg _)]

theorem testJet_zero (p : Problem) : testJet p 0 = 0 := by
  have hg : ∀ d : Direction p.N,
      MemLp (torusDerivative p.N p.M 0 d) 2 (torusLaw p.N p.M) := by
    intro d
    rw [OPW005.torusDerivative_zero]
    exact MemLp.zero
  rw [testJet_eq p 0 MemLp.zero hg]
  simp only [OPW005.torusDerivative_zero, MemLp.toLp_zero]
  exact OPW005.makeJet_zero

theorem testJet_add (p : Problem) {f g : State p → ℂ}
    (hf : Test p f) (hg : Test p g)
    (hf0 : MemLp f 2 (torusLaw p.N p.M)) (hg0 : MemLp g 2 (torusLaw p.N p.M))
    (hf1 : ∀ d, MemLp (torusDerivative p.N p.M f d) 2 (torusLaw p.N p.M))
    (hg1 : ∀ d, MemLp (torusDerivative p.N p.M g d) 2 (torusLaw p.N p.M)) :
    testJet p (f + g) = testJet p f + testJet p g := by
  have hfg : ∀ d, MemLp (torusDerivative p.N p.M (f + g) d) 2
      (torusLaw p.N p.M) := by
    intro d
    rw [OPW005.torusDerivative_add hf.1 hg.1]
    exact (hf1 d).add (hg1 d)
  rw [testJet_eq p _ (hf0.add hg0) hfg, testJet_eq p _ hf0 hf1,
    testJet_eq p _ hg0 hg1]
  apply PiLp.ext
  intro d
  cases d with
  | none => rfl
  | some d =>
    change (hfg d).toLp _ = (hf1 d).toLp _ + (hg1 d).toLp _
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (congrFun (OPW005.torusDerivative_add hf.1 hg.1 d))

theorem testJet_smul (p : Problem) {f : State p → ℂ} (hf : Test p f)
    (hf0 : MemLp f 2 (torusLaw p.N p.M))
    (hf1 : ∀ d, MemLp (torusDerivative p.N p.M f d) 2 (torusLaw p.N p.M)) (c : ℂ) :
    testJet p (c • f) = c • testJet p f := by
  have hcf : ∀ d, MemLp (torusDerivative p.N p.M (c • f) d) 2
      (torusLaw p.N p.M) := by
    intro d
    rw [OPW005.torusDerivative_smul hf.1]
    exact (hf1 d).const_smul c
  rw [testJet_eq p _ (hf0.const_smul c) hcf, testJet_eq p _ hf0 hf1]
  apply PiLp.ext
  intro d
  cases d with
  | none => rfl
  | some d =>
    change (hcf d).toLp _ = c • (hf1 d).toLp _
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Eventually.of_forall (congrFun (OPW005.torusDerivative_smul hf.1 c d))

def smoothSubmodule (p : Problem) : Submodule ℂ (Jet p) where
  carrier := symSmoothJets p
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
      (fun _ _ => rfl), MemLp.zero, ?_, (testJet_zero p).symm⟩
    intro d
    rw [OPW005.torusDerivative_zero]
    exact MemLp.zero
  add_mem' := by
    rintro u v ⟨f, hf, hfs, hf0, hf1, rfl⟩ ⟨g, hg, hgs, hg0, hg1, rfl⟩
    refine ⟨f + g, ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      (tsupport_add _ _).trans (union_subset hf.2.2 hg.2.2)⟩,
      ?_, hf0.add hg0, ?_, (testJet_add p hf hg hf0 hg0 hf1 hg1).symm⟩
    · intro σ X
      change f _ + g _ = f X + g X
      rw [hfs σ X, hgs σ X]
    · intro d
      rw [OPW005.torusDerivative_add hf.1 hg.1]
      exact (hf1 d).add (hg1 d)
  smul_mem' := by
    rintro c u ⟨f, hf, hfs, hf0, hf1, rfl⟩
    refine ⟨c • f, ⟨hf.1.const_smul c, hf.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ => c) f).trans hf.2.2⟩,
      ?_, hf0.const_smul c, ?_, (testJet_smul p hf hf0 hf1 c).symm⟩
    · intro σ X
      change c • f _ = c • f X
      rw [hfs σ X]
    · intro d
      rw [OPW005.torusDerivative_smul hf.1]
      exact (hf1 d).const_smul c

theorem domain_linear (p : Problem) :
    ∃ Q : Submodule ℂ (Jet p), (Q : Set (Jet p)) = symFormDomain p :=
  ⟨(smoothSubmodule p).topologicalClosure, rfl⟩

theorem domain_subset_torus (p : Problem) :
    symFormDomain p ⊆ torusFormDomain p.N p.M (-1) := by
  apply closure_mono
  rintro u ⟨f, hf, hs, hf0, hf1, rfl⟩
  refine ⟨f, hf.1, hf.2.1, ?_, hs, hf0, hf1, testJet_eq p f hf0 hf1⟩
  intro X _ i j _
  exact lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _)

theorem scalar_injective (p : Problem) : Set.InjOn scalar (symFormDomain p) := by
  intro u hu v hv he
  exact OPW007.TorusScalarInjectiveStatement_holds p.N p.M (-1)
    (domain_subset_torus p hu) (domain_subset_torus p hv) he

end SFLean.Full.W.MGX107
