module

public import SFLean.Proofs.Variance.SharpBool_Product

@[expose] public section

/-!
# N20: the sharp Bool model
The explicit finite model checks the constants in Lemma 5.2 (`lem:var-hcr`)
and Proposition 5.6 (`prop:var-one-slab`).
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

def sharpMarkedFalse : (((Unit × Unit) × Bool) × Unit) := ((((), ()), false), ())
def sharpMarkedTrue : (((Unit × Unit) × Bool) × Unit) := ((((), ()), true), ())

lemma sharp_marked_law (n : ℕ) :
    markedLaw (sharpSlabs n) = sharpBase sharpMarkedFalse sharpMarkedTrue := by
  have := sharpBase_probability (((), ()), false) (((), ()), true)
  change sharpBase (((), ()), false) (((), ()), true) ⊗ₘ
    Kernel.const _ (Measure.dirac ()) = _
  rw [Measure.compProd_const, Measure.prod_dirac]
  have hf : Measurable (fun z : (Unit × Unit) × Bool => (z, ())) := by fun_prop
  simp only [sharpBase, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_dirac' hf, sharpMarkedFalse, sharpMarkedTrue]

def sharpMarkedMove : Kernel (((Unit × Unit) × Bool) × Unit)
    (((Unit × Unit) × Bool) × Unit) :=
  Kernel.const _ (sharpTilt sharpMarkedFalse sharpMarkedTrue)

lemma sharp_marked_image (n : ℕ) :
    sharpMarkedMove ∘ₘ markedLaw (sharpSlabs n) =
      sharpTilt sharpMarkedFalse sharpMarkedTrue := by
  rw [sharp_marked_law]
  have := sharpBase_probability sharpMarkedFalse sharpMarkedTrue
  simp [sharpMarkedMove]

lemma sharp_marked_gain (n : ℕ) :
    meanGain (markedLaw (sharpSlabs n)) sharpMarkedMove
      (fun z => (sharpSlabs n).φ z.1) = 1 / 4 := by
  rw [meanGain, sharp_marked_image, sharp_marked_law,
    sharpTilt_integral, sharpBase_integral]
  norm_num [sharpSlabs, sharpMarkedFalse, sharpMarkedTrue, boolObservable]

lemma sharp_marked_move (n : ℕ) :
    OneSlabMove (sharpSlabs n) sharpMarkedMove (1 / 4) (1 / 4) := by
  have := sharpTilt_probability sharpMarkedFalse sharpMarkedTrue
  have : IsMarkovKernel sharpMarkedMove := by
    change IsMarkovKernel (Kernel.const _ (sharpTilt sharpMarkedFalse sharpMarkedTrue))
    infer_instance
  refine ⟨inferInstance, ?_, ?_, by norm_num, ?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun _ =>
      Filter.Eventually.of_forall (fun _ => Subsingleton.elim _ _))
  · rw [sharp_marked_image, sharp_marked_law]
    exact sharpTilt_ac _ _ (by decide)
  · exact (sharp_marked_gain n).ge
  · rw [sharp_marked_image, sharp_marked_law, sharpTilt_chiSq _ _ (by decide)]
    norm_num [ENNReal.ofReal_div_of_pos]

/-- N20: all two-point and finite-product equalities, with every slab input supplied. -/
theorem node_sharp_bool : NodeSharpBoolStatement := by
  have := boolLaw_probability
  have hac : completion boolAccepted ∘ₘ boolLaw ≪ boolLaw := by
    rw [bool_completed_image]
    exact sharpTilt_ac false true (by decide)
  have hint : Integrable boolObservable (completion boolAccepted ∘ₘ boolLaw) := by
    rw [bool_completed_image]
    have := sharpTilt_probability false true
    exact (MemLp.of_discrete : MemLp boolObservable 1 (sharpTilt false true)).integrable le_rfl
  refine ⟨boolLaw_probability, boolAccepted_subprob, hac, MemLp.of_discrete,
    MemLp.of_discrete, hint, ?_, ?_, bool_variance, ?_⟩
  · rw [bool_completed_image]
    exact sharpTilt_chiSq false true (by decide)
  · rw [meanGain, bool_completed_image]
    change (∫ b, boolObservable b ∂sharpTilt false true) -
      (∫ b, boolObservable b ∂sharpBase false true) = _
    rw [sharpTilt_integral, sharpBase_integral]
    norm_num [boolObservable]
  · intro n _hn
    have : IsProbabilityMeasure (sharpSlabs n).μ := by
      change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => boolLaw))
      infer_instance
    refine ⟨sharpSlabs n, sharpMarkedMove, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      sharpSlabs_inputs n, sharp_marked_move n, ?_, sharp_marked_gain n,
      MemLp.of_discrete, boolCount_variance n, ?_⟩
    · rw [sharp_marked_image, sharp_marked_law]
      exact sharpTilt_chiSq _ _ (by decide)
    · rw [show (sharpSlabs n).O = boolCount n from rfl,
        show (sharpSlabs n).μ = Measure.pi (fun _ : Fin n => boolLaw) from rfl,
        boolCount_variance]
      ring

end SFLean.Variance
