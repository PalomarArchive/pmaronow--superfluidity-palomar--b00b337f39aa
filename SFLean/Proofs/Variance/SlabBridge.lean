module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-!
# Lemma 5.5: independence and conditional variance

Source: `04-variance.tex:122–140` (`lem:var-slabs`).
Conditional independence is used on the canonical joint law. The original sample
space remains arbitrary, and supplied conditional laws are identified by uniqueness.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

/-- A supplied conditional law remains the conditional law after adjoining an
independent random element to the conditioning data. -/
theorem pair_law_of_condIndep
    {T C F G : Type} [MeasurableSpace T] [StandardBorelSpace T]
    [MeasurableSpace C] [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]
    [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
    (P : Measure T) [IsProbabilityMeasure P]
    {c : T → C} {f : T → F} {g : T → G}
    (hc : Measurable c) (hf : Measurable f) (hg : Measurable g)
    (ν : Kernel C F) [IsMarkovKernel ν]
    (hlaw : P.map (fun t => (c t, f t)) = P.map c ⊗ₘ ν)
    (hi : CondIndepFun (MeasurableSpace.comap c inferInstance) hc.comap_le g f P) :
    P.map (fun t => ((c t, g t), f t)) =
      P.map (fun t => (c t, g t)) ⊗ₘ ν.prodMkRight G := by
  have hν := condDistrib_ae_eq_of_measure_eq_compProd hc.aemeasurable hf.aemeasurable hlaw
  have hfst : (P.map (fun t => (c t, g t))).map Prod.fst = P.map c := by
    rw [Measure.map_map measurable_fst (hc.prodMk hg)]
    rfl
  have hν' : ∀ᵐ z ∂P.map (fun t => (c t, g t)),
      condDistrib f c P z.1 = ν z.1 := by
    have h := hν
    rw [← hfst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  apply (condDistrib_ae_eq_iff_measure_eq_compProd
    (hc.prodMk hg).aemeasurable hf.aemeasurable (ν.prodMkRight G)).mp
  exact ((condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hf hg hc).mp hi).trans hν'

/-- Transfer the canonical conditional-independence consequence along a joint-state map. -/
theorem pair_law_of_condIndep_map
    {Ω T C F G : Type} [MeasurableSpace Ω]
    [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace C]
    [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]
    [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {J : Ω → T} (hJ : Measurable J)
    {c : T → C} {f : T → F} {g : T → G}
    (hc : Measurable c) (hf : Measurable f) (hg : Measurable g)
    (ν : Kernel C F) [IsMarkovKernel ν]
    (hlaw : P.map (fun ω => (c (J ω), f (J ω))) =
      P.map (fun ω => c (J ω)) ⊗ₘ ν)
    (hi : CondIndepFun (MeasurableSpace.comap c inferInstance) hc.comap_le g f (P.map J)) :
    P.map (fun ω => ((c (J ω), g (J ω)), f (J ω))) =
      P.map (fun ω => (c (J ω), g (J ω))) ⊗ₘ ν.prodMkRight G := by
  have hlaw' : (P.map J).map (fun t => (c t, f t)) = (P.map J).map c ⊗ₘ ν := by
    simpa only [Measure.map_map (hc.prodMk hf) hJ, Measure.map_map hc hJ,
      Function.comp_def] using hlaw
  have h := pair_law_of_condIndep (P.map J) hc hf hg ν hlaw' hi
  simpa only [Measure.map_map ((hc.prodMk hg).prodMk hf) hJ,
    Measure.map_map (hc.prodMk hg) hJ, Function.comp_def] using h

/-- Mutual independence under the joint law gives all the frozen pairwise kernel laws. -/
theorem slab_pairwise_of_mutual_law
    {Ω CSpace RSpace : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [StandardBorelSpace CSpace]
    [MeasurableSpace RSpace] [StandardBorelSpace RSpace]
    {m : ℕ} {E : Fin m → Type} [∀ j, MeasurableSpace (E j)]
    [∀ j, StandardBorelSpace (E j)]
    (A : SlabData Ω CSpace RSpace m E) (hr : SlabRegular A)
    (hi : SlabMutualLaw A hr.1) : SlabPairwise A := by
  have : IsProbabilityMeasure A.P := hr.1
  have : ∀ j, IsMarkovKernel (A.ν j) := hr.2.2.2.2.1
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure A.P
  have : Nonempty RSpace := Nonempty.map A.R inferInstance
  have : ∀ j, Nonempty (E j) := fun j => Nonempty.map (A.S j) inferInstance
  have hJ : Measurable (jointState A) :=
    hr.2.1.prodMk ((Measurable.of_eval hr.2.2.1).prodMk hr.2.2.2.1)
  let : (i : Option (Fin m)) → MeasurableSpace (Option.elim i RSpace E) :=
    pieceMeasurable RSpace E
  change iCondIndepFun (MeasurableSpace.comap
    (Prod.fst : CSpace × ((∀ j, E j) × RSpace) → CSpace) inferInstance)
    measurable_fst.comap_le (jointPieces RSpace E) (A.P.map (jointState A)) at hi
  constructor
  · intro j k hjk
    have h := hi.condIndepFun (i := some k) (j := some j) (by simpa using hjk.symm)
    exact pair_law_of_condIndep_map A.P hJ (c := Prod.fst)
      (f := fun z => z.2.1 j) (g := fun z => z.2.1 k) measurable_fst
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
      ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      (A.ν j) (hr.2.2.2.2.2.1 j) h
  · intro j
    have h := hi.condIndepFun (i := none) (j := some j) (by simp)
    exact pair_law_of_condIndep_map A.P hJ (c := Prod.fst)
      (f := fun z => z.2.1 j) (g := fun z => z.2.2) measurable_fst
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) (A.ν j) (hr.2.2.2.2.2.1 j) h

/-- The expected variance defined using a supplied conditional kernel is the
integral of conditional variance on any measurable probability space. -/
theorem expCondVar_eq_integral_condVar
    {Ω C F : Type} [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSpace F] [StandardBorelSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {c : Ω → C} {s : Ω → F} (hc : Measurable c) (hs : Measurable s)
    (ν : Kernel C F) [IsMarkovKernel ν] (O : C × F → ℝ) (hO : Measurable O)
    (hlaw : P.map (fun ω => (c ω, s ω)) = P.map c ⊗ₘ ν)
    (hL2 : MemLp (fun ω => O (c ω, s ω)) 2 P) :
    expCondVar (P.map c) ν O =
      ∫ ω, condVar (MeasurableSpace.comap c inferInstance)
        (fun ω' => O (c ω', s ω')) P ω ∂P := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty F := Nonempty.map s inferInstance
  let X : Ω → ℝ := fun ω => O (c ω, s ω)
  have hν := condDistrib_ae_eq_of_measure_eq_compProd hc.aemeasurable hs.aemeasurable hlaw
  have hmean : P[X | MeasurableSpace.comap c inferInstance] =ᵐ[P]
      fun ω => conditionalMean ν O (c ω) := by
    have hce := condExp_prod_ae_eq_integral_condDistrib hc hs.aemeasurable
      hO.stronglyMeasurable (hL2.integrable one_le_two)
    filter_upwards [hce, ae_of_ae_map hc.aemeasurable hν] with ω hω hνω
    change P[X | MeasurableSpace.comap c inferInstance] ω = _ at hω ⊢
    simpa only [hνω, conditionalMean] using hω
  have hmean_meas : Measurable (conditionalMean ν O) :=
    hO.stronglyMeasurable.integral_kernel_prod_right'.measurable
  let V : C × F → ℝ := fun z => (O z - conditionalMean ν O z.1) ^ 2
  have hV : Measurable V := (hO.sub (hmean_meas.comp measurable_fst)).pow_const 2
  have hres : Integrable (fun ω => V (c ω, s ω)) P := by
    have hint := (hL2.sub
      (hL2.condExp (m := MeasurableSpace.comap c inferInstance) one_le_two)).integrable_sq
    apply hint.congr
    filter_upwards [hmean] with ω hω
    change (X ω - P[X | MeasurableSpace.comap c inferInstance] ω) ^ 2 = _
    simp only [V, X, hω]
  have hres_joint : Integrable V (P.map c ⊗ₘ ν) := by
    rw [← hlaw]
    exact (integrable_map_measure hV.aestronglyMeasurable
      (hc.prodMk hs).aemeasurable).mpr hres
  calc
    expCondVar (P.map c) ν O = ∫ z, V z ∂(P.map c ⊗ₘ ν) :=
      (Measure.integral_compProd hres_joint).symm
    _ = ∫ ω, V (c ω, s ω) ∂P := by
      rw [← hlaw, integral_map (hc.prodMk hs).aemeasurable hV.aestronglyMeasurable]
    _ = ∫ ω, (X ω - P[X | MeasurableSpace.comap c inferInstance] ω) ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [hmean] with ω hω
      simp only [V, X, hω]
    _ = ∫ ω, condVar (MeasurableSpace.comap c inferInstance) X P ω ∂P :=
      (integral_condExp hc.comap_le).symm

/-- N15: canonical mutual independence and the supplied conditional-variance formula. -/
theorem node_slab_bridge : NodeSlabBridgeStatement := by
  intro Ω CSpace RSpace _ _ _ _ _ m E _ _ A hr hL2 hi
  have : IsProbabilityMeasure A.P := hr.1
  have : ∀ j, IsMarkovKernel (A.ν j) := hr.2.2.2.2.1
  refine ⟨slab_pairwise_of_mutual_law A hr hi, fun j => ?_⟩
  exact expCondVar_eq_integral_condVar A.P hr.2.1 (hr.2.2.1 j)
    (A.ν j) (A.O j) (hr.2.2.2.2.2.2.1 j) (hr.2.2.2.2.2.1 j) (hL2.1 j)

end SFLean.Variance
