module

public import SFLean.Proofs.Variance.SharpBool_Finite

@[expose] public section

/-! The independent Bool slabs and their exact Chapter 3 interfaces. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

def sharpSlabs (n : ℕ) :
    OneSlabData (Fin n → Bool) Unit Unit Unit Bool Unit (Fin n → Bool) n where
  Pbar := Measure.pi (fun _ : Fin n => boolLaw)
  C := fun _ => ()
  Dj := fun j x => x j
  R := fun _ => ()
  cutPair := fun _ _ => ((), ())
  νδ := Kernel.const (Unit × Unit) boolLaw
  μδ := sharpBase (((), ()), false) (((), ()), true)
  μ := Measure.pi (fun _ : Fin n => boolLaw)
  Cat := id
  φ := fun z => boolObservable z.2
  O := boolCount n
  OR := fun _ => 0
  marking := Kernel.const ((Unit × Unit) × Bool) (Measure.dirac ())

lemma sharpSlabs_eval (n : ℕ) (j : Fin n) :
    (sharpSlabs n).Pbar.map (fun x => x j) = boolLaw := by
  have := boolLaw_probability
  exact (measurePreserving_eval (fun _ : Fin n => boolLaw) j).map_eq

lemma sharpSlabs_pair (n : ℕ) (j k : Fin n) (hjk : j ≠ k) :
    IndepFun (fun x : Fin n → Bool => ((), x k)) (fun x => x j)
      (sharpSlabs n).Pbar := by
  have := boolLaw_probability
  exact ((iIndepFun_pi (X := fun _ : Fin n => (id : Bool → Bool))
    (fun _ => aemeasurable_id)).indepFun hjk.symm).comp
      (φ := fun b => ((), b)) (ψ := id) (by fun_prop) measurable_id

lemma sharp_map_const_pair {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (P : Measure X) [IsProbabilityMeasure P]
    (f : X → Z) (hf : Measurable f) (y : Y) :
    P.map (fun x => (y, f x)) = (Measure.dirac y).prod (P.map f) := by
  rw [Measure.dirac_prod, Measure.map_map (by fun_prop) hf]
  rfl

lemma sharpSlabs_regular (n : ℕ) : OneSlabRegular (sharpSlabs n) := by
  have := boolLaw_probability
  dsimp only [OneSlabRegular, sharpSlabs]
  refine ⟨inferInstance, sharpBase_probability _ _, inferInstance,
    inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact fun _ => Measurable.of_discrete | exact Measurable.of_discrete

lemma sharpSlabs_part2 (n : ℕ) (hc : ∀ j, Measurable ((sharpSlabs n).cutPair j)) :
    IdSlabsPart2Holds (sharpSlabs n) hc := by
  have := boolLaw_probability
  have : IsProbabilityMeasure (sharpSlabs n).Pbar := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => boolLaw))
    infer_instance
  have hk (j : Fin n) : (sharpSlabs n).νδ.comap ((sharpSlabs n).cutPair j) (hc j) =
      Kernel.const Unit boolLaw := by
    ext x s hs
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [hk, Measure.compProd_const]
    change (sharpSlabs n).Pbar.map (fun x => ((), x j)) =
      ((sharpSlabs n).Pbar.map (fun _ => ())).prod boolLaw
    rw [sharp_map_const_pair _ _ (by fun_prop), sharpSlabs_eval]
    simp
  · intro j k hjk
    have hprod : (Kernel.const Unit boolLaw).prodMkRight Bool =
        Kernel.const (Unit × Bool) boolLaw := by
      ext x s hs
      rfl
    rw [hk, hprod, Measure.compProd_const]
    change (sharpSlabs n).Pbar.map (fun x => (((), x k), x j)) =
      ((sharpSlabs n).Pbar.map (fun x => ((), x k))).prod boolLaw
    have h := (sharpSlabs_pair n j k hjk).map_prod_eq_prod_map_map
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    rw [sharpSlabs_eval] at h
    exact h
  · intro j
    have hprod : (Kernel.const Unit boolLaw).prodMkRight Unit =
        Kernel.const (Unit × Unit) boolLaw := by
      ext x s hs
      rfl
    rw [hk, hprod, Measure.compProd_const]
    change (sharpSlabs n).Pbar.map (fun x => (((), ()), x j)) =
      ((sharpSlabs n).Pbar.map (fun _ => ((), ()))).prod boolLaw
    rw [sharp_map_const_pair _ _ (by fun_prop), sharpSlabs_eval]
    simp

lemma sharpSlabs_part4 (n : ℕ) : IdSlabsPart4Holds (sharpSlabs n) := by
  have := boolLaw_probability
  have : IsProbabilityMeasure (sharpSlabs n).Pbar := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => boolLaw))
    infer_instance
  intro j
  change (sharpSlabs n).Pbar.map (fun x => (((), ()), x j)) =
    sharpBase (((), ()), false) (((), ()), true)
  rw [sharp_map_const_pair _ _ (by fun_prop), sharpSlabs_eval, Measure.dirac_prod]
  have hf : Measurable (Prod.mk ((), ()) : Bool → (Unit × Unit) × Bool) := by fun_prop
  simp only [boolLaw, sharpBase, Measure.map_add _ _ hf,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]

lemma sharpSlabs_inputs (n : ℕ) : OneSlabInputs (sharpSlabs n) := by
  have := boolLaw_probability
  have : IsProbabilityMeasure (sharpSlabs n).Pbar := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => boolLaw))
    infer_instance
  refine ⟨sharpSlabs_regular n, (fun _ => measurable_const), sharpSlabs_part2 n _, ?_,
    sharpSlabs_part4 n, ?_⟩
  · exact Measure.map_id
  · refine ⟨Filter.Eventually.of_forall (fun _ => ?_), ?_, ?_⟩
    · simp [sharpSlabs, boolCount]
    · intro j
      exact MemLp.of_discrete
    · exact MemLp.of_discrete

lemma boolCount_variance (n : ℕ) :
    variance (boolCount n) (Measure.pi (fun _ : Fin n => boolLaw)) = (n : ℝ) / 4 := by
  have := boolLaw_probability
  have h := variance_sum_pi (μ := fun _ : Fin n => boolLaw)
    (X := fun _ => boolObservable) (fun _ => (MemLp.of_discrete : MemLp boolObservable 2 boolLaw))
  have heq : boolCount n = ∑ i : Fin n, fun x => boolObservable (x i) := by
    ext x
    simp [boolCount]
  rw [heq, h]
  simp [bool_variance, div_eq_mul_inv]

end SFLean.Variance
