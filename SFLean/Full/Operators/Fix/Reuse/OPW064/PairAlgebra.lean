module

public import SFLean.Full.Operators.Representation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators ComplexConjugate
open SFLean.Full.Operators

namespace SFLean.Full.Operators.Fix.Reuse.OPW064

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι]

def scalarMap : FormJet H ι →ₗ[ℂ] H :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => H) none).toLinearMap

@[simp] theorem scalarMap_apply (v : FormJet H ι) : scalarMap v = scalar (v : FormJet H ι) := rfl

theorem scalar_sum {α : Type*} (s : Finset α) (v : α → FormJet H ι) :
    scalar (∑ i ∈ s, v i) = ∑ i ∈ s, scalar (v i) :=
  map_sum (scalarMap (H := H) (ι := ι)) _ _

@[simp] theorem scalar_smul (c : ℂ) (v : FormJet H ι) :
    scalar (c • v) = c • scalar (v : FormJet H ι) := rfl

@[simp] theorem scalar_sub (v w : FormJet H ι) :
    scalar (v - w) = scalar (v : FormJet H ι) - scalar w := rfl

variable (Q : Submodule ℂ (FormJet H ι))
  {b : FormJet H ι → FormJet H ι → ℂ} {q : FormJet H ι → ℝ}
  (hb : FormPairLaws (Q : Set _) b q)

def rightPair (v : Q) : Q →ₗ[ℂ] ℂ where
  toFun w := b v w
  map_add' v' w' := hb.2.2.1 v v.property v' v'.property w' w'.property
  map_smul' c w := hb.2.2.2 c v v.property w w.property

@[simp] theorem rightPair_apply (v w : Q) : rightPair Q hb v w = b v w := rfl

include hb

theorem pair_sum {α : Type*} (s : Finset α) (v : Q) (w : α → Q) :
    b v (↑(∑ i ∈ s, w i) : FormJet H ι) = ∑ i ∈ s, b v (w i) :=
  map_sum (rightPair Q hb v) _ _

theorem pair_sub (v w z : Q) :
    b v ((w : FormJet H ι) - z) = b v w - b v z :=
  map_sub (rightPair Q hb v) _ _

theorem pair_sub_left (v w z : Q) :
    b ((v : FormJet H ι) - w) z = b v z - b w z := by
  rw [hb.2.1 ((v : FormJet H ι) - w) (Q.sub_mem v.property w.property) _ z.property,
    pair_sub Q hb,
    star_sub, ← hb.2.1 _ v.property _ z.property, ← hb.2.1 _ w.property _ z.property]

theorem pair_smul (c : ℂ) (v w : Q) :
    b v (c • (w : FormJet H ι)) = c * b v w :=
  hb.2.2.2 c v v.property w w.property

theorem quadratic_sub (v w : Q) :
    q (v - w) = q v + q w - 2 * (b v w).re := by
  have h := hb.1 (v - w) (v - w).property
  have hs := pair_sub Q hb (v - w) v w
  simp only [Submodule.coe_sub] at hs
  rw [hs, pair_sub_left Q hb v w v, pair_sub_left Q hb v w w,
    hb.1 _ v.property, hb.1 _ w.property, hb.2.1 _ w.property _ v.property] at h
  have hr := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re] at hr
  linarith

theorem quadratic_smul (c : ℂ) (v : Q) :
    q (c • v) = ‖c‖ ^ 2 * q v := by
  have h := hb.1 (c • v) (c • v).property
  have hs := pair_smul Q hb c (c • v) v
  simp only [Submodule.coe_smul] at hs
  rw [hs,
    hb.2.1 (c • (v : FormJet H ι)) (Q.smul_mem c v.property) _ v.property,
    pair_smul Q hb c v v, hb.1 _ v.property] at h
  have he : c * star (c * (q v : ℂ)) = ((‖c‖ ^ 2 * q v : ℝ) : ℂ) := by
    simp only [map_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [he] at h
  exact Complex.ofReal_injective h.symm

omit hb in
theorem scalar_combination {α : Type*} [Fintype α] (e : α → Q) (c : α → ℂ) :
    scalar (↑(∑ i, c i • e i) : FormJet H ι) = ∑ i, c i • scalar (e i : FormJet H ι) := by
  simp only [Submodule.coe_sum, Submodule.coe_smul, scalar_sum, scalar_smul]

omit hb in
theorem norm_combination {α : Type*} [Fintype α] (e : α → Q) (c : α → ℂ)
    (ho : Orthonormal ℂ (fun i => scalar (e i : FormJet H ι))) :
    ‖scalar (↑(∑ i, c i • e i) : FormJet H ι)‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [scalar_combination, @norm_sq_eq_re_inner ℂ, ho.inner_sum c c Finset.univ]
  change (∑ i, conj (c i) * c i).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

omit hb in
theorem coefficient_energy (c : ℂ) (a : ℝ) :
    c * (a : ℂ) * conj c = ((a * ‖c‖ ^ 2 : ℝ) : ℂ) := by
  calc
    c * (a : ℂ) * conj c = (a : ℂ) * (c * conj c) := by ring
    _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

theorem pair_combination {α : Type*} [Fintype α] (e : α → Q) (a : α → ℝ)
    (he : ∀ i (v : Q), b v (e i) = (a i : ℂ) * inner ℂ (scalar (v : FormJet H ι)) (scalar (e i : FormJet H ι)))
    (c : α → ℂ) (v : Q) :
    b v (↑(∑ i, c i • e i) : FormJet H ι) =
      ∑ i, c i * (a i : ℂ) * inner ℂ (scalar (v : FormJet H ι)) (scalar (e i : FormJet H ι)) := by
  calc
    _ = ∑ i, b v (↑(c i • e i) : FormJet H ι) :=
      map_sum (rightPair Q hb v) _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change b v (c i • (e i : FormJet H ι)) = _
      rw [pair_smul Q hb, he, mul_assoc]

theorem quadratic_combination {α : Type*} [Fintype α] (e : α → Q) (a : α → ℝ)
    (ho : Orthonormal ℂ (fun i => scalar (e i : FormJet H ι)))
    (he : ∀ i (v : Q), b v (e i) = (a i : ℂ) * inner ℂ (scalar (v : FormJet H ι)) (scalar (e i : FormJet H ι)))
    (c : α → ℂ) :
    q (↑(∑ i, c i • e i) : FormJet H ι) = ∑ i, a i * ‖c i‖ ^ 2 := by
  have h := pair_combination Q hb e a he c (∑ i, c i • e i)
  rw [hb.1 _ (∑ i, c i • e i).property] at h
  simp only [scalar_combination, ho.inner_left_fintype, coefficient_energy,
    ← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

theorem pair_projection {α : Type*} [Fintype α] (e : α → Q) (a : α → ℝ)
    (he : ∀ i (v : Q), b v (e i) = (a i : ℂ) * inner ℂ (scalar (v : FormJet H ι)) (scalar (e i : FormJet H ι)))
    (v : Q) :
    (b v (↑(∑ i, inner ℂ (scalar (e i : FormJet H ι)) (scalar (v : FormJet H ι)) • e i) : FormJet H ι)).re =
      ∑ i, a i * ‖inner ℂ (scalar (e i : FormJet H ι)) (scalar (v : FormJet H ι))‖ ^ 2 := by
  rw [pair_combination Q hb e a he, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_conj_symm (scalar (v : FormJet H ι)) (scalar (e i : FormJet H ι)), coefficient_energy, Complex.ofReal_re]

theorem projection_remainder {α : Type*} [Fintype α] (e : α → Q) (a : α → ℝ)
    (ho : Orthonormal ℂ (fun i => scalar (e i : FormJet H ι)))
    (he : ∀ i (v : Q), b v (e i) = (a i : ℂ) * inner ℂ (scalar (v : FormJet H ι)) (scalar (e i : FormJet H ι)))
    (v : Q) :
    q (v - ∑ i, inner ℂ (scalar (e i : FormJet H ι)) (scalar (v : FormJet H ι)) • e i) =
      q v - ∑ i, a i * ‖inner ℂ (scalar (e i : FormJet H ι)) (scalar (v : FormJet H ι))‖ ^ 2 := by
  rw [quadratic_sub Q hb, quadratic_combination Q hb e a ho he,
    pair_projection Q hb e a he]
  ring

omit hb in
theorem scalar_projection_remainder {α : Type*} [Fintype α] (e : α → Q)
    (ho : Orthonormal ℂ (fun i => scalar (e i : FormJet H ι))) (v : Q) :
    ‖scalar (↑(v - ∑ i, inner ℂ (scalar (e i : FormJet H ι)) (scalar (v : FormJet H ι)) • e i) : FormJet H ι)‖ ^ 2 =
      ‖scalar (v : FormJet H ι)‖ ^ 2 - ∑ i, ‖inner ℂ (scalar (e i : FormJet H ι)) (scalar (v : FormJet H ι))‖ ^ 2 := by
  simp only [Submodule.coe_sub, scalar_sub]
  rw [@norm_sub_sq ℂ, norm_combination Q _ _ ho, scalar_combination,
    inner_sum, RCLike.re_eq_complex_re, Complex.re_sum]
  have h : ∑ i, (inner ℂ (scalar (v : FormJet H ι))
      (inner ℂ (scalar (e i : FormJet H ι)) (scalar (v : FormJet H ι)) • scalar (e i : FormJet H ι))).re =
      ∑ i, ‖inner ℂ (scalar (e i : FormJet H ι)) (scalar (v : FormJet H ι))‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_right, ← inner_conj_symm (scalar (v : FormJet H ι)) (scalar (e i : FormJet H ι)),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h]
  ring

end SFLean.Full.Operators.Fix.Reuse.OPW064
