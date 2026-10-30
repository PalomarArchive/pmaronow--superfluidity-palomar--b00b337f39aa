module

public import SFLean.Full.Operators.Fix.Reuse.OPW011.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW011
open SFLean.Full.Operators

def smoothFunctions (N : ℕ) (L : Length) (a : ℝ) :
    Submodule ℂ (Configuration N L → ℂ) where
  carrier := {f | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => f (project N L Y)) ∧
    tsupport f ⊆ torusAllowed N L a ∧
    ∀ σ X, f (torusPermute σ X) = f X}
  zero_mem' := ⟨contDiff_const, by simp, by simp⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, (tsupport_add f g).trans (union_subset hf.2.1 hg.2.1), ?_⟩
    intro σ X
    simp only [Pi.add_apply, hf.2.2 σ X, hg.2.2 σ X]
  smul_mem' := by
    intro c f hf
    refine ⟨hf.1.const_smul c,
      (tsupport_smul_subset_right (fun _ => c) f).trans hf.2.1, ?_⟩
    intro σ X
    simp only [Pi.smul_apply, hf.2.2 σ X]

theorem test_continuous {N : ℕ} {L : Length} {a : ℝ}
    (f : smoothFunctions N L a) : Continuous (f : Configuration N L → ℂ) :=
  OAI.HardSphere.continuous_of_continuous_lift f.property.1.continuous

theorem test_memLp {N : ℕ} {L : Length} {a : ℝ}
    (f : smoothFunctions N L a) : MemLp (f : Configuration N L → ℂ) 2 (torusLaw N L) := by
  rw [torusLaw_eq]
  exact (test_continuous f).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem derivative_memLp {N : ℕ} {L : Length} {a : ℝ}
    (f : smoothFunctions N L a) (p : Direction N) :
    MemLp (torusDerivative N L f p) 2 (torusLaw N L) := by
  rw [torusLaw_eq]
  exact (OAI.HardSphere.continuous_coordDerivative f.property.1 p).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def testJet {N : ℕ} {L : Length} {a : ℝ} (f : smoothFunctions N L a) : TorusJet N L :=
  makeJet ((test_memLp f).toLp f)
    (fun p => (derivative_memLp f p).toLp (torusDerivative N L f p))

theorem testJet_mem {N : ℕ} {L : Length} {a : ℝ} (f : smoothFunctions N L a) :
    testJet f ∈ torusSmoothJets N L a :=
  ⟨f, f.property.1, HasCompactSupport.of_compactSpace _, f.property.2.1,
    f.property.2.2, test_memLp f, derivative_memLp f, rfl⟩

theorem derivative_add {N : ℕ} {L : Length} {a : ℝ}
    (f g : smoothFunctions N L a) (p : Direction N) :
    torusDerivative N L (f + g) p = torusDerivative N L f p + torusDerivative N L g p := by
  funext X
  unfold torusDerivative
  change fderiv ℝ ((fun Y : Lift N => f.val (project N L Y)) +
    (fun Y : Lift N => g.val (project N L Y))) _ _ = _
  rw [fderiv_add (f.property.1.differentiable (by simp)).differentiableAt
    (g.property.1.differentiable (by simp)).differentiableAt]
  rfl

theorem derivative_smul {N : ℕ} {L : Length} {a : ℝ}
    (c : ℂ) (f : smoothFunctions N L a) (p : Direction N) :
    torusDerivative N L (c • f) p = c • torusDerivative N L f p := by
  funext X
  unfold torusDerivative
  change fderiv ℝ (c • (fun Y : Lift N => f.val (project N L Y))) _ _ = _
  rw [fderiv_const_smul (f.property.1.differentiable (by simp)).differentiableAt c]
  rfl

def jetLinearMap (N : ℕ) (L : Length) (a : ℝ) :
    smoothFunctions N L a →ₗ[ℂ] TorusJet N L where
  toFun := testJet
  map_add' f g := by
    apply (WithLp.ext_iff 2).mpr
    funext p
    cases p with
    | none => exact MemLp.toLp_add (test_memLp f) (test_memLp g)
    | some p =>
      change (derivative_memLp (f + g) p).toLp _ =
        (derivative_memLp f p).toLp _ + (derivative_memLp g p).toLp _
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun (derivative_add f g p)))
  map_smul' c f := by
    apply (WithLp.ext_iff 2).mpr
    funext p
    cases p with
    | none => exact MemLp.toLp_const_smul c (test_memLp f)
    | some p =>
      change (derivative_memLp (c • f) p).toLp _ = c • (derivative_memLp f p).toLp _
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun (derivative_smul c f p)))

theorem scalar_testJet_injective (N : ℕ) (L : Length) (a : ℝ) :
    Function.Injective (fun f : smoothFunctions N L a => scalar (testJet f)) := by
  intro f g he
  have hae := (MemLp.toLp_eq_toLp_iff (test_memLp f) (test_memLp g)).mp he
  rw [torusLaw_eq] at hae
  exact Subtype.ext (((test_continuous f).ae_eq_iff_eq
    (test_continuous g) (μ := (MeasureSpace.volume : Measure (Configuration N L)))).mp hae)

theorem sum_supported {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (D : Set α)
    (hf : ∀ i ∈ s, tsupport (f i) ⊆ D) : tsupport (∑ i ∈ s, f i) ⊆ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (tsupport_add _ _).trans (union_subset
      (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

def symmetrized {N : ℕ} {L : Length} (f : Configuration N L → ℂ) :
    Configuration N L → ℂ := ∑ σ : Equiv.Perm (Fin N), fun X => f (torusPermute σ X)

theorem symmetrized_mem {N : ℕ} {L : Length} {a : ℝ}
    (f : OAI.HardSphere.SmoothMultiplier N L) (hs : tsupport f.toFun ⊆ torusAllowed N L a) :
    symmetrized f.toFun ∈ smoothFunctions N L a := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [symmetrized, Finset.sum_apply]
    exact ContDiff.sum (fun σ _ => f.smooth.comp (OAI.HardSphere.permuteLift σ).contDiff)
  · apply sum_supported
    intro σ _ X hX
    apply ((torusGeometry N L a).2 σ X).mpr
    exact hs (tsupport_comp_subset_preimage (f := torusPermute σ) f.toFun
      (continuous_pi fun i => continuous_apply (σ i)) hX)
  · intro τ X
    simp only [symmetrized, Finset.sum_apply]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f.toFun (torusPermute σ X))

end SFLean.Full.Operators.Fix.Reuse.OPW011
