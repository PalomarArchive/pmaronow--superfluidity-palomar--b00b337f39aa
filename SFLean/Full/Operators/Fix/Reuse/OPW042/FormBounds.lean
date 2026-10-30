module

public import SFLean.Full.Operators.Heat
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.Operators.Fix.Reuse.OPW042
open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

def scalarMap : FormJet H ι →L[ℂ] H :=
  PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => H) none

@[simp] theorem scalarMap_apply (u : FormJet H ι) : scalarMap u = scalar u := rfl

theorem scalar_norm_le (u : FormJet H ι) : ‖scalar u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u none

theorem pair_add_left {D : Set (FormJet H ι)} {q b}
    (hb : FormPairLaws D b q) {u v w : FormJet H ι}
    (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D) (huv : u + v ∈ D) :
    b (u + v) w = b u w + b v w := by
  rw [hb.2.1 _ huv _ hw, hb.2.2.1 _ hw _ hu _ hv, star_add,
    ← hb.2.1 _ hu _ hw, ← hb.2.1 _ hv _ hw]

theorem pair_smul_left {D : Set (FormJet H ι)} {q b}
    (hb : FormPairLaws D b q) {u v : FormJet H ι} (a : ℂ)
    (hu : u ∈ D) (hv : v ∈ D) (hau : a • u ∈ D) :
    b (a • u) v = star a * b u v := by
  rw [hb.2.1 _ hau _ hv, hb.2.2.2 a _ hv _ hu, star_mul,
    ← hb.2.1 _ hu _ hv]
  ring

def shiftedPairCore (Q : Submodule ℂ (FormJet H ι))
    (b : FormJet H ι → FormJet H ι → ℂ) (q : FormJet H ι → ℝ) (c : ℝ)
    (hb : FormPairLaws (Q : Set _) b q)
    (hp : ∀ u ∈ Q, 0 ≤ q u + c * ‖scalar (u : FormJet H ι)‖ ^ 2) :
    PreInnerProductSpace.Core ℂ Q where
  inner u v := b u v + (c : ℂ) * inner ℂ (scalar (u : FormJet H ι)) (scalar (v : FormJet H ι))
  conj_inner_symm u v := by
    change star (b v u + (c : ℂ) * inner ℂ (scalar (v : FormJet H ι))
      (scalar (u : FormJet H ι))) = _
    rw [star_add, star_mul, ← hb.2.1 u u.property v v.property]
    simp only [Complex.star_def, Complex.conj_ofReal, inner_conj_symm]
    ring
  re_inner_nonneg u := by
    change 0 ≤ (b u u + (c : ℂ) * inner ℂ (scalar (u : FormJet H ι))
      (scalar (u : FormJet H ι))).re
    rw [hb.1 u u.property, Complex.add_re, Complex.mul_re]
    change 0 ≤ q u + (c * RCLike.re (inner ℂ (scalar (u : FormJet H ι))
      (scalar (u : FormJet H ι))) - 0 * _)
    rw [zero_mul, sub_zero, inner_self_eq_norm_sq]
    exact hp u u.property
  add_left u v w := by
    simp only [Submodule.coe_add]
    rw [pair_add_left hb u.property v.property w.property (Q.add_mem u.property v.property)]
    change b u w + b v w + (c : ℂ) *
      inner ℂ (scalarMap (u + v : FormJet H ι)) (scalar (w : FormJet H ι)) = _
    rw [map_add, inner_add_left]
    simp only [scalarMap_apply]
    ring
  smul_left u v a := by
    simp only [Submodule.coe_smul]
    rw [pair_smul_left hb a u.property v.property (Q.smul_mem a u.property)]
    change star a * b u v + (c : ℂ) *
      inner ℂ (scalarMap (a • u : FormJet H ι)) (scalar (v : FormJet H ι)) = _
    rw [map_smul, inner_smul_left]
    simp only [scalarMap_apply, starRingEnd_apply]
    ring

theorem pair_bound (Q : Submodule ℂ (FormJet H ι))
    (q : FormJet H ι → ℝ) (b : FormJet H ι → FormJet H ι → ℂ)
    (hb : FormPairLaws (Q : Set _) b q) (c B : ℝ) (hB : 0 < B)
    (hp : ∀ u ∈ Q, 0 ≤ q u + c * ‖scalar (u : FormJet H ι)‖ ^ 2)
    (hup : ∀ u ∈ Q, q u + c * ‖scalar (u : FormJet H ι)‖ ^ 2 ≤ B * ‖u‖ ^ 2)
    (u v : Q) : ‖b u v‖ ≤ (B + |c|) * ‖u‖ * ‖v‖ := by
  let core := shiftedPairCore Q b q c hb hp
  have hcs := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ Q _ _ _ core u v
  change ‖b u v + (c : ℂ) * inner ℂ (scalar (u : FormJet H ι)) (scalar (v : FormJet H ι))‖ *
    ‖b v u + (c : ℂ) * inner ℂ (scalar (v : FormJet H ι)) (scalar (u : FormJet H ι))‖ ≤ _ at hcs
  have hsym : ‖b v u + (c : ℂ) * inner ℂ (scalar (v : FormJet H ι)) (scalar (u : FormJet H ι))‖ =
      ‖b u v + (c : ℂ) * inner ℂ (scalar (u : FormJet H ι)) (scalar (v : FormJet H ι))‖ := by
    rw [← norm_star]
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
      inner_conj_symm, ← hb.2.1 u u.property v v.property]
    congr 1
    ring
  rw [hsym] at hcs
  change _ ≤ (b u u + (c : ℂ) * inner ℂ (scalar (u : FormJet H ι)) (scalar (u : FormJet H ι))).re *
    (b v v + (c : ℂ) * inner ℂ (scalar (v : FormJet H ι)) (scalar (v : FormJet H ι))).re at hcs
  simp only [hb.1 u u.property, hb.1 v v.property, inner_self_eq_norm_sq_to_K,
    ← Complex.ofReal_pow, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hcs
  have hs : ‖b u v + (c : ℂ) * inner ℂ (scalar (u : FormJet H ι)) (scalar (v : FormJet H ι))‖ ≤
      B * ‖u‖ * ‖v‖ := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    calc
      _ ≤ (q u + c * ‖scalar (u : FormJet H ι)‖ ^ 2) * (q v + c * ‖scalar (v : FormJet H ι)‖ ^ 2) := by
        simpa [pow_two] using hcs
      _ ≤ (B * ‖u‖ ^ 2) * (B * ‖v‖ ^ 2) :=
        mul_le_mul (hup u u.property) (hup v v.property) (hp v v.property) (by positivity)
      _ = _ := by ring
  calc
    ‖b u v‖ = ‖(b u v + (c : ℂ) * inner ℂ (scalar (u : FormJet H ι)) (scalar (v : FormJet H ι))) -
      (c : ℂ) * inner ℂ (scalar (u : FormJet H ι)) (scalar (v : FormJet H ι))‖ := by congr 1; ring
    _ ≤ ‖b u v + (c : ℂ) * inner ℂ (scalar (u : FormJet H ι)) (scalar (v : FormJet H ι))‖ +
      ‖(c : ℂ) * inner ℂ (scalar (u : FormJet H ι)) (scalar (v : FormJet H ι))‖ := norm_sub_le _ _
    _ ≤ B * ‖u‖ * ‖v‖ + |c| * (‖u‖ * ‖v‖) := by
      apply add_le_add hs
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (scalar_norm_le (u : FormJet H ι))
          (scalar_norm_le (v : FormJet H ι)) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

def pairMap (Q : Submodule ℂ (FormJet H ι))
    (q : FormJet H ι → ℝ) (b : FormJet H ι → FormJet H ι → ℂ)
    (hb : FormPairLaws (Q : Set _) b q) (c B : ℝ) (hB : 0 < B)
    (hp : ∀ u ∈ Q, 0 ≤ q u + c * ‖scalar u‖ ^ 2)
    (hup : ∀ u ∈ Q, q u + c * ‖scalar u‖ ^ 2 ≤ B * ‖u‖ ^ 2)
    (v : Q) : Q →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u => b v u
      map_add' := fun u w => hb.2.2.1 v v.property u u.property w w.property
      map_smul' := fun a u => by
        simpa only [Submodule.coe_smul, RingHom.id_apply, smul_eq_mul] using hb.2.2.2 a v v.property u u.property }
    ((B + |c|) * ‖v‖) (fun u => pair_bound Q q b hb c B hB hp hup v u)

theorem weighted_summable (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (hf : finiteLevels scalar D q) (m : ℕ) (t : ℝ)
    (hw : weightedHeatSum scalar D q m t ≠ ⊤) :
    Summable (fun k => |(minmax scalar D q k).toReal| ^ m *
      Real.exp (-t * (minmax scalar D q k).toReal)) := by
  have h := ENNReal.summable_toReal hw
  convert h using 1
  funext k
  simp only [weightedHeatWeight, if_neg (hf k).2, if_neg (hf k).1,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]

end SFLean.Full.Operators.Fix.Reuse.OPW042
