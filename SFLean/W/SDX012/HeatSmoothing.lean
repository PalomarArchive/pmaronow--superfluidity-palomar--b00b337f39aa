module

public import SFLean.Full.Thermal.Sandwich.Evolution
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped BigOperators Topology

namespace SFLean.Full.W.SDX012
open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma coefficient_bound (K : Hamiltonian H I) (f : H) (i : I) :
    ‖inner ℂ (K.basis i) f‖ ≤ ‖f‖ := by
  simpa only [K.basis.orthonormal.norm_eq_one, one_mul] using
    norm_inner_le_norm (K.basis i) f

lemma coefficient_of_hasSum (K : Hamiltonian H I) {c : I → ℂ} {g : H}
    (h : HasSum (fun i => c i • K.basis i) g) (j : I) :
    inner ℂ (K.basis j) g = c j := by
  classical
  calc
    inner ℂ (K.basis j) g =
        ∑' i, c i * inner ℂ (K.basis j) (K.basis i) := by
      simpa only [innerSL_apply_apply, inner_smul_right] using
        (h.mapL (innerSL ℂ (K.basis j))).tsum_eq.symm
    _ = c j := by simp [orthonormal_iff_ite.mp K.basis.orthonormal, mul_ite]

lemma energy_exp_bound {a x : ℝ} (ha : 0 < a) :
    x * Real.exp (-a * x) ≤ 1 / a := by
  have h := Real.mul_exp_neg_le_exp_neg_one (a * x)
  have he : Real.exp (-1) ≤ 1 := by simp
  apply (le_div_iff₀ ha).2
  simp only [neg_mul]
  nlinarith

lemma local_energy_bound (B s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, B ≤ x →
      ∀ t ∈ Ioo (s / 2) (s + 1),
        |x| * Real.exp (-t * x) ≤ C * Real.exp (-(s / 4) * x) := by
  let C := 1 / (s / 4) + |B| * Real.exp ((s + 1) * |B|)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x hBx t ht
  have ha : 0 < s / 4 := by linarith
  have ht0 : 0 ≤ t := by linarith [ht.1]
  by_cases hx : 0 ≤ x
  · calc
      |x| * Real.exp (-t * x) ≤ x * Real.exp (-(s / 2) * x) := by
        rw [abs_of_nonneg hx]
        gcongr
        linarith [ht.1]
      _ = (x * Real.exp (-(s / 4) * x)) * Real.exp (-(s / 4) * x) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ (1 / (s / 4)) * Real.exp (-(s / 4) * x) :=
        mul_le_mul_of_nonneg_right (energy_exp_bound ha) (Real.exp_pos _).le
      _ ≤ C * Real.exp (-(s / 4) * x) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact le_add_of_nonneg_right (by positivity)
  · have hx0 : x < 0 := lt_of_not_ge hx
    have hxb : |x| ≤ |B| := by
      rw [abs_of_neg hx0]
      linarith [neg_abs_le B]
    have he : Real.exp (-t * x) ≤ Real.exp ((s + 1) * |B|) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hxb ht0
      rw [abs_of_neg hx0] at hh
      nlinarith [mul_nonneg (le_of_lt (sub_pos.mpr ht.2)) (abs_nonneg B)]
    have hw : 1 ≤ Real.exp (-(s / 4) * x) := by
      apply Real.one_le_exp_iff.mpr
      nlinarith
    calc
      |x| * Real.exp (-t * x) ≤ |B| * Real.exp ((s + 1) * |B|) :=
        mul_le_mul hxb he (Real.exp_pos _).le (abs_nonneg _)
      _ ≤ (|B| * Real.exp ((s + 1) * |B|)) * Real.exp (-(s / 4) * x) :=
        le_mul_of_one_le_right (by positivity) hw
      _ ≤ C * Real.exp (-(s / 4) * x) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact le_add_of_nonneg_left (by positivity)

lemma operatorDomain_of_series (K : Hamiltonian H I) (f : H)
    (hf : Summable (fun i => ((K.energy i : ℂ) *
      inner ℂ (K.basis i) f) • K.basis i)) : f ∈ operatorDomain K := by
  have hc := coefficient_of_hasSum K hf.hasSum
  have hh := K.basis.orthonormal.inner_products_summable
    (x := ∑' i, ((K.energy i : ℂ) * inner ℂ (K.basis i) f) • K.basis i)
  simpa only [operatorDomain, mem_ofPred_eq, hc, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs] using hh

lemma operatorDomain_subset_formDomain (K : Hamiltonian H I) :
    operatorDomain K ⊆ formDomain K := by
  intro f hf
  change Summable (fun i => K.energy i ^ 2 * ‖inner ℂ (K.basis i) f‖ ^ 2) at hf
  have hb := K.basis.orthonormal.inner_products_summable (x := f)
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ (hf.add hb)
  intro i
  change |K.energy i| * ‖inner ℂ (K.basis i) f‖ ^ 2 ≤
    K.energy i ^ 2 * ‖inner ℂ (K.basis i) f‖ ^ 2 + ‖inner ℂ (K.basis i) f‖ ^ 2
  have he : |K.energy i| ≤ K.energy i ^ 2 + 1 := by
    nlinarith [sq_nonneg (|K.energy i| - 1), sq_abs (K.energy i), sq_nonneg (K.energy i)]
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg ‖inner ℂ (K.basis i) f‖)]

omit [CompleteSpace H] in
lemma spectral_term_derivative (x s : ℝ) (c : ℂ) (v : H) :
    HasDerivAt (fun t : ℝ => ((Real.exp (-t * x) : ℂ) * c) • v)
      (((-x : ℂ) * (Real.exp (-s * x) : ℂ) * c) • v) s := by
  have hd := (((hasDerivAt_id s).neg.mul_const x).exp.ofReal_comp.mul_const c).smul_const v
  convert hd using 1 <;> simp [mul_comm]

theorem HeatSmoothingStatement_holds (K : Hamiltonian H I) : HeatSmoothingStatement K := by
  intro hA hK s hs f
  obtain ⟨B, hB⟩ := hK.1
  obtain ⟨C, hC, hbound⟩ := local_energy_bound B s hs
  let v : I → ℝ → H := fun i t =>
    ((Real.exp (-t * K.energy i) : ℂ) * inner ℂ (K.basis i) f) • K.basis i
  let d : I → ℝ → H := fun i t =>
    (((-K.energy i : ℂ) * (Real.exp (-t * K.energy i) : ℂ)) *
      inner ℂ (K.basis i) f) • K.basis i
  let u : I → ℝ := fun i => C * ‖f‖ * Real.exp (-(s / 4) * K.energy i)
  have hu : Summable u := (hK.2 (s / 4) (by positivity)).mul_left (C * ‖f‖)
  have hm : s ∈ Ioo (s / 2) (s + 1) := ⟨by linarith, by linarith⟩
  have hd : ∀ i t, t ∈ Ioo (s / 2) (s + 1) → HasDerivAt (v i) (d i t) t := by
    intro i t _
    exact spectral_term_derivative (K.energy i) t (inner ℂ (K.basis i) f) (K.basis i)
  have hdu : ∀ i t, t ∈ Ioo (s / 2) (s + 1) → ‖d i t‖ ≤ u i := by
    intro i t ht
    simp only [d, norm_smul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), K.basis.orthonormal.norm_eq_one, mul_one]
    calc
      |K.energy i| * Real.exp (-t * K.energy i) * ‖inner ℂ (K.basis i) f‖ ≤
          (C * Real.exp (-(s / 4) * K.energy i)) * ‖f‖ :=
        mul_le_mul (hbound _ (hB i) t ht) (coefficient_bound K f i)
          (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
      _ = u i := by dsimp [u]; ring
  have hv : Summable (fun i => v i s) := (hA hK s hs.le f).summable
  have hD := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hd hdu hm hv hm
  have hds : Summable (fun i => d i s) :=
    Summable.of_norm_bounded hu (fun i => hdu i s hm)
  have hc (i : I) : inner ℂ (K.basis i) (heat K s f) =
      (Real.exp (-s * K.energy i) : ℂ) * inner ℂ (K.basis i) f :=
    coefficient_of_hasSum K (hA hK s hs.le f) i
  have hterm (i : I) : d i s =
      -(((K.energy i : ℂ) * inner ℂ (K.basis i) (heat K s f)) • K.basis i) := by
    dsimp [d]
    rw [hc]
    simp only [neg_mul, neg_smul, mul_assoc]
  have hg : Summable (fun i =>
      ((K.energy i : ℂ) * inner ℂ (K.basis i) (heat K s f)) • K.basis i) := by
    apply hds.neg.congr
    intro i
    rw [hterm, neg_neg]
  have hop : heat K s f ∈ operatorDomain K := operatorDomain_of_series K _ hg
  refine ⟨hop, operatorDomain_subset_formDomain K hop, ?_⟩
  have heq : (∑' i, d i s) = -generator K (heat K s f) := by
    simp only [hterm, tsum_neg, generator]
  rw [heq] at hD
  apply hD.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hm.1 hm.2] with t ht
  exact (hA hK t (by linarith [ht.1]) f).tsum_eq.symm

end SFLean.Full.W.SDX012
