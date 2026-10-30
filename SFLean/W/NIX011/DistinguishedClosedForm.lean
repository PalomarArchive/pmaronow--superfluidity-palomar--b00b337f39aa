module

public import SFLean.Full.Normal.TraceNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW005.TorusTestLinearity
public import SFLean.Full.Operators.Fix.Reuse.OPW007.TorusInjective

@[expose] public section

/-! Closedness of the distinguished-particle kinetic form. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.NIX011

open SFLean.Full.Operators SFLean.Full.Normal
open SFLean.Full.Operators.Fix.Reuse.OPW005
open SFLean.Full.Operators.Fix.Reuse.OPW007

lemma zero_mem_distinguishedSmoothJets (n : ℕ) (L : Length) (a : ℝ) :
    (0 : TorusJet (n + 1) L) ∈ distinguishedSmoothJets n L a := by
  have hg : ∀ p : Direction (n + 1),
      MemLp (torusDerivative (n + 1) L 0 p) 2 (torusLaw (n + 1) L) := by
    intro p
    rw [torusDerivative_zero]
    exact MemLp.zero
  refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_, MemLp.zero, hg, ?_⟩
  · simp
  · intro σ Z
    rfl
  · simp only [torusDerivative_zero, MemLp.toLp_zero]
    exact (makeJet_zero (H := TorusL2 (n + 1) L) (ι := Direction (n + 1))).symm

lemma add_mem_distinguishedSmoothJets {n : ℕ} {L : Length} {a : ℝ}
    {u v : TorusJet (n + 1) L}
    (hu : u ∈ distinguishedSmoothJets n L a) (hv : v ∈ distinguishedSmoothJets n L a) :
    u + v ∈ distinguishedSmoothJets n L a := by
  rcases hu with ⟨f, hfs, hfc, hfa, hfy, hf, hfg, rfl⟩
  rcases hv with ⟨g, hgs, hgc, hga, hgy, hg, hgg, rfl⟩
  have hgrad : ∀ p : Direction (n + 1),
      MemLp (torusDerivative (n + 1) L (f + g) p) 2 (torusLaw (n + 1) L) := by
    intro p
    rw [torusDerivative_add hfs hgs]
    exact (hfg p).add (hgg p)
  refine ⟨f + g, hfs.add hgs, hfc.add hgc,
    (tsupport_add _ _).trans (union_subset hfa hga), ?_, hf.add hg, hgrad, ?_⟩
  · intro σ Z
    change f (oldPermute σ Z) + g (oldPermute σ Z) = f Z + g Z
    rw [hfy σ Z, hgy σ Z]
  · apply PiLp.ext
    intro p
    cases p with
    | none => rfl
    | some p =>
      change (hfg p).toLp _ + (hgg p).toLp _ = (hgrad p).toLp _
      rw [← MemLp.toLp_add]
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (congrFun (torusDerivative_add hfs hgs p).symm)

lemma smul_mem_distinguishedSmoothJets {n : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet (n + 1) L} (c : ℂ) (hu : u ∈ distinguishedSmoothJets n L a) :
    c • u ∈ distinguishedSmoothJets n L a := by
  rcases hu with ⟨f, hfs, hfc, hfa, hfy, hf, hfg, rfl⟩
  have hgrad : ∀ p : Direction (n + 1),
      MemLp (torusDerivative (n + 1) L (c • f) p) 2 (torusLaw (n + 1) L) := by
    intro p
    rw [torusDerivative_smul hfs]
    exact (hfg p).const_smul c
  refine ⟨c • f, hfs.const_smul c, hfc.smul_left,
    (tsupport_smul_subset_right (fun _ => c) f).trans hfa, ?_,
    hf.const_smul c, hgrad, ?_⟩
  · intro σ Z
    change c • f (oldPermute σ Z) = c • f Z
    rw [hfy σ Z]
  · apply PiLp.ext
    intro p
    cases p with
    | none => rfl
    | some p =>
      change c • (hfg p).toLp _ = (hgrad p).toLp _
      rw [← MemLp.toLp_const_smul]
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (congrFun (torusDerivative_smul hfs c p).symm)

def distinguishedSmoothSubmodule (n : ℕ) (L : Length) (a : ℝ) :
    Submodule ℂ (TorusJet (n + 1) L) where
  carrier := distinguishedSmoothJets n L a
  zero_mem' := zero_mem_distinguishedSmoothJets n L a
  add_mem' := add_mem_distinguishedSmoothJets
  smul_mem' := fun c _ hu => smul_mem_distinguishedSmoothJets c hu

theorem distinguished_test_linearity (n : ℕ) (L : Length) (a : ℝ) :
    TestLinearityStatement (distinguishedSmoothJets n L a) :=
  ⟨distinguishedSmoothSubmodule n L a, rfl⟩

theorem donorJet_mem_distinguished_smooth {n : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet (n + 1) L} (hu : u ∈ distinguishedSmoothJets n L a) :
    donorJet u ∈ Set.range
      (OAI.HardSphere.SmoothTest.jet (N := n + 1) (L := L) (a := a)) := by
  rcases hu with ⟨f, hf, hc, hs, _, h0, hg, rfl⟩
  have h0' : MemLp f 2 (MeasureSpace.volume : Measure (Configuration (n + 1) L)) := by
    simpa only [torusLaw_eq_donor] using h0
  have hg' : ∀ p, MemLp (OAI.HardSphere.coordDerivative (n + 1) L f p) 2
      (MeasureSpace.volume : Measure (Configuration (n + 1) L)) := by
    intro p
    change MemLp (torusDerivative (n + 1) L f p) 2
      (MeasureSpace.volume : Measure (Configuration (n + 1) L))
    rw [← torusLaw_eq_donor (n + 1) L]
    exact hg p
  let g : OAI.HardSphere.SmoothTest (n + 1) L a :=
    { toFun := f
      smooth := hf
      compact := hc
      support_allowed := fun X hX i j hij => hs hX i j (ne_of_lt hij)
      memLp := h0'
      partial_memLp := hg' }
  refine ⟨g, ?_⟩
  apply Prod.ext
  · exact (l2MeasureEquiv_toLp (torusLaw_eq_donor (n + 1) L) h0 h0').symm
  · funext p
    exact (l2MeasureEquiv_toLp (torusLaw_eq_donor (n + 1) L) (hg p) (hg' p)).symm

theorem donorJet_mem_distinguished_dirichlet {n : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet (n + 1) L} (hu : u ∈ distinguishedDomain n L a) :
    donorJet u ∈ OAI.HardSphere.dirichletDomain (n + 1) L a := by
  exact map_mem_closure (continuous_donorJet (n + 1) L) hu
    fun _ h => donorJet_mem_distinguished_smooth h

theorem distinguished_scalar_injective (n : ℕ) (L : Length) (a : ℝ) :
    ScalarInjectiveStatement (distinguishedDomain n L a) := by
  intro u hu v hv hs
  apply donorJet_injective (n + 1) L
  exact OAI.HardSphere.dirichlet_scalar_injective
    (donorJet_mem_distinguished_dirichlet hu) (donorJet_mem_distinguished_dirichlet hv)
    (congrArg (scalarTransport (n + 1) L) hs)

theorem DistinguishedClosedFormStatement_holds :
    SFLean.Full.Normal.DistinguishedClosedFormStatement := by
  intro n L a
  exact ⟨kineticClosedTransfer (distinguishedSmoothJets n L a)
    (distinguished_test_linearity n L a) (distinguished_scalar_injective n L a),
    kineticPairLaws (distinguishedDomain n L a)⟩

end SFLean.Full.W.NIX011
