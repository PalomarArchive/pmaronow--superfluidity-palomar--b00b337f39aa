module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Winding isotropy from signed permutations

Source: manuscript edaf382, `03-identities.tex`, Theorem 3.10,
symmetry paragraph. Node N2. Coordinate 0 represents W₁.
All integrability and symmetry premises come from the frozen node contract.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Normal
namespace Isotropy

/-- Coordinate directions recover the real integer coordinates. -/
lemma dot_single (i : Fin 3) (w : Z3) :
    dot (EuclideanSpace.single i 1) w = (w i : ℝ) := by
  simp [dot, PiLp.single_apply, eq_comm]

/-- Measurable real coordinate directions give measurable integer winding. -/
lemma measurable_winding {Ω : Type*} [MeasurableSpace Ω] (W : Ω → Z3)
    (h : ∀ i : Fin 3, Measurable (fun ω => (W ω i : ℝ))) : Measurable W := by
  apply Measurable.of_eval
  intro i
  apply measurable_to_countable'
  intro z
  convert h i (measurableSet_singleton (z : ℝ)) using 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Int.cast_inj]

/-- Equality of the winding laws transfers every integrable real observable. -/
lemma integral_signed_perm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → Z3) (hW : Measurable W)
    (hSym : ∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ),
      μ.map (fun ω i => (s i : ℤ) * W ω (σ i)) = μ.map W)
    (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (f : Z3 → ℝ)
    (_hf : Integrable (fun ω => f (W ω)) μ) :
    (∫ ω, f (fun i => (s i : ℤ) * W ω (σ i)) ∂μ) = ∫ ω, f (W ω) ∂μ := by
  have hS : Measurable (fun ω i => (s i : ℤ) * W ω (σ i)) :=
    (measurable_of_countable (fun w : Z3 => fun i => (s i : ℤ) * w (σ i))).comp hW
  rw [← integral_map_of_stronglyMeasurable hS (measurable_of_countable f).stronglyMeasurable,
    hSym σ s,
    integral_map_of_stronglyMeasurable hW (measurable_of_countable f).stronglyMeasurable]

/-- Global sign reversal makes each coordinate mean vanish. -/
lemma integral_coordinate_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → Z3) (hW : Measurable W)
    (hSym : ∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ),
      μ.map (fun ω i => (s i : ℤ) * W ω (σ i)) = μ.map W)
    (i : Fin 3) (hi : Integrable (fun ω => (W ω i : ℝ)) μ) :
    ∫ ω, (W ω i : ℝ) ∂μ = 0 := by
  have h := integral_signed_perm μ W hW hSym (Equiv.refl _) (fun _ => -1)
    (fun w => (w i : ℝ)) hi
  simp only [Equiv.refl_apply, Units.val_neg, Units.val_one, neg_mul, one_mul,
    Int.cast_neg, integral_neg] at h
  linarith

/-- Reversing exactly one coordinate kills every mixed second moment. -/
lemma integral_cross_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → Z3) (hW : Measurable W)
    (hSym : ∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ),
      μ.map (fun ω i => (s i : ℤ) * W ω (σ i)) = μ.map W)
    (i j : Fin 3) (hij : i ≠ j)
    (hijInt : Integrable (fun ω => (W ω i : ℝ) * (W ω j : ℝ)) μ) :
    ∫ ω, (W ω i : ℝ) * (W ω j : ℝ) ∂μ = 0 := by
  have h := integral_signed_perm μ W hW hSym (Equiv.refl _)
    (fun k => if k = i then -1 else 1) (fun w => (w i : ℝ) * (w j : ℝ)) hijInt
  simp [hij.symm, integral_neg] at h
  linarith

/-- Swapping coordinates equates their second moments. -/
lemma integral_sq_coordinate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → Z3) (hW : Measurable W)
    (hSym : ∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ),
      μ.map (fun ω i => (s i : ℤ) * W ω (σ i)) = μ.map W)
    (i : Fin 3) (hi : Integrable (fun ω => (W ω i : ℝ) ^ 2) μ) :
    (∫ ω, (W ω i : ℝ) ^ 2 ∂μ) = ∫ ω, (W ω 0 : ℝ) ^ 2 ∂μ := by
  have h := integral_signed_perm μ W hW hSym (Equiv.swap i 0) (fun _ => 1)
    (fun w => (w i : ℝ) ^ 2) hi
  simpa using h.symm

/-- Expanding the finite quadratic form gives every directional second moment. -/
lemma integral_dot_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → Z3) (hLp : ∀ i : Fin 3, MemLp (fun ω => (W ω i : ℝ)) 2 μ)
    (c : ℝ)
    (hprod : ∀ i j : Fin 3,
      (∫ ω, (W ω i : ℝ) * (W ω j : ℝ) ∂μ) = if i = j then c else 0)
    (u : R3) :
    (∫ ω, dot u (W ω) ^ 2 ∂μ) = c * sqNorm u := by
  have hterm (i j : Fin 3) :
      Integrable (fun ω => (u i * u j) * ((W ω i : ℝ) * (W ω j : ℝ))) μ :=
    ((hLp i).integrable_mul (hLp j)).const_mul _
  have hexpand (w : Z3) : dot u w ^ 2 =
      ∑ i, ∑ j, (u i * u j) * ((w i : ℝ) * (w j : ℝ)) := by
    rw [dot, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    (∫ ω, dot u (W ω) ^ 2 ∂μ) =
        ∫ ω, ∑ i, ∑ j, (u i * u j) * ((W ω i : ℝ) * (W ω j : ℝ)) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ω => hexpand (W ω))
    _ = ∑ i, ∑ j, (u i * u j) * (∫ ω, (W ω i : ℝ) * (W ω j : ℝ) ∂μ) := by
      rw [integral_finsetSum _ (fun i _ =>
        integrable_finsetSum _ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hterm i j)]
      simp_rw [integral_const_mul]
    _ = ∑ i, u i ^ 2 * c := by
      simp_rw [hprod]
      simp [mul_ite, pow_two]
    _ = c * sqNorm u := by
      simp [sqNorm, Finset.mul_sum, mul_comm, pow_two]

end Isotropy

/-- Theorem 3.10: the complete frozen signed-permutation isotropy node. -/
theorem node_n2 (G : TorusGas) : NodeN2Statement G := by
  intro hBasic hSym hInt N L a β hStd
  let μ := G.μ N L a β
  let W := G.W N L a β
  have : IsProbabilityMeasure μ := (hBasic.1 N L a β hStd).2
  have hcoord (i : Fin 3) : Measurable (fun ω => (W ω i : ℝ)) ∧
      MemLp (fun ω => (W ω i : ℝ)) 2 μ := by
    have h := hInt N L a β hStd (EuclideanSpace.single i 1)
    simpa only [Isotropy.dot_single] using And.intro h.1 h.2.1
  have hW : Measurable W := Isotropy.measurable_winding W (fun i => (hcoord i).1)
  have hS := hSym N L a β hStd
  have hMean (i : Fin 3) : ∫ ω, (W ω i : ℝ) ∂μ = 0 :=
    Isotropy.integral_coordinate_zero μ W hW hS i ((hcoord i).2.integrable (by norm_num))
  have hVar : variance (fun ω => (W ω 0 : ℝ)) μ = ∫ ω, (W ω 0 : ℝ) ^ 2 ∂μ := by
    rw [variance_eq_sub (hcoord 0).2, hMean 0]
    simp
  have hProd (i j : Fin 3) :
      (∫ ω, (W ω i : ℝ) * (W ω j : ℝ) ∂μ) =
        if i = j then variance (fun ω => (W ω 0 : ℝ)) μ else 0 := by
    split_ifs with hij
    · subst j
      simp_rw [← pow_two]
      exact (Isotropy.integral_sq_coordinate μ W hW hS i
        (hcoord i).2.integrable_sq).trans hVar.symm
    · exact Isotropy.integral_cross_zero μ W hW hS i j hij
        ((hcoord i).2.integrable_mul (hcoord j).2)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨(hcoord i).2.integrable (by norm_num), hMean i⟩
  · intro i j
    refine ⟨(hcoord i).2.integrable_mul (hcoord j).2, ?_⟩
    change covariance (fun ω => (W ω i : ℝ)) (fun ω => (W ω j : ℝ)) μ =
      if i = j then variance (fun ω => (W ω 0 : ℝ)) μ else 0
    simpa only [covariance, hMean, sub_zero] using hProd i j
  · intro u
    refine ⟨(hInt N L a β hStd u).2.1.integrable_sq, ?_⟩
    exact Isotropy.integral_dot_sq μ W (fun i => (hcoord i).2) _ hProd u

end SFLean.Normal
