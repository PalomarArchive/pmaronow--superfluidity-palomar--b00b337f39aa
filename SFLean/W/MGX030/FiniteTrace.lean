module

public import SFLean.Full.Defs.Operators.Spectral
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators ComplexConjugate ENNReal

namespace SFLean.Full.W.MGX030

open SFLean.Full.Operators

theorem norm_sq_orthonormal_sum {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e : I → E} (he : Orthonormal ℂ e) (c : I → ℂ) :
    ‖∑ i, c i • e i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, he.inner_sum c c Finset.univ]
  change (∑ i, conj (c i) * c i).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem quadratic_eigen_sum {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) {e : I → E} (he : Orthonormal ℂ e)
    (a : I → ℝ) (ha : ∀ i, A (e i) = (a i : ℂ) • e i) (c : I → ℂ) :
    (inner ℂ (∑ i, c i • e i) (A (∑ i, c i • e i))).re =
      ∑ i, a i * ‖c i‖ ^ 2 := by
  simp only [map_sum, map_smul, ha, smul_smul]
  rw [he.inner_sum c (fun i => c i * (a i : ℂ)) Finset.univ, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh : conj (c i) * (c i * (a i : ℂ)) = (a i : ℂ) * (c i * conj (c i)) := by ring
  rw [hh, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    Complex.ofReal_re]

set_option maxHeartbeats 800000 in
theorem minmax_le_finite_compression
    {J H E : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : J →ₗ[ℂ] H) (D : Submodule ℂ J) (q : J → ℝ)
    (j : E →ₗ[ℂ] J) (hj : ∀ x, j x ∈ D)
    (hs : ∀ x, ‖s (j x)‖ = ‖x‖)
    (A : E →ₗ[ℂ] E) (hq : ∀ x, q (j x) = (inner ℂ x (A x)).re)
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E) (a : Fin n → ℝ)
    (ha : Monotone a) (he : ∀ i, A (b i) = (a i : ℂ) • b i)
    (k : ℕ) (hk : k < n) :
    minmax s (D : Set J) q k ≤ (a ⟨k, hk⟩ : EReal) := by
  classical
  let cast : Fin (k + 1) → Fin n := Fin.castLE (Nat.succ_le_of_lt hk)
  let e : Fin (k + 1) → E := fun i => b (cast i)
  have ho : Orthonormal ℂ e := b.orthonormal.comp cast (Fin.castLE_injective _)
  let f : E →ₗᵢ[ℂ] H := { toLinearMap := s.comp j, norm_map' := hs }
  have hli : LinearIndependent ℂ (fun i => j (e i)) := by
    apply LinearIndependent.of_comp s
    change LinearIndependent ℂ (fun i => f (e i))
    exact (ho.comp_linearIsometry f).linearIndependent
  let V : Submodule ℂ J := Submodule.span ℂ (Set.range (fun i => j (e i)))
  have hfd : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hdim : Module.finrank ℂ V = k + 1 := by
    simpa only [V, Fintype.card_fin] using finrank_span_eq_card hli
  have hVD : V ≤ D := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hj _)
  have hmin : minmax s (D : Set J) q k ≤ levelSup s q V := by
    apply sInf_le
    exact ⟨V, hfd, hdim, hVD, rfl⟩
  refine hmin.trans ?_
  apply sSup_le
  rintro r ⟨v, hv, hvn, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  let x : E := ∑ i, c i • e i
  have hx : j x = v := by simpa only [x, map_sum, map_smul] using hc
  have hxn : ‖x‖ = 1 := by rw [← hs x, hx]; exact hvn
  have hnorm : (∑ i, ‖c i‖ ^ 2) = 1 := by
    rw [← norm_sq_orthonormal_sum ho c]
    change ‖x‖ ^ 2 = 1
    rw [hxn, one_pow]
  have henergy : q v = ∑ i, a (cast i) * ‖c i‖ ^ 2 := by
    rw [← hx, hq]
    exact quadratic_eigen_sum A ho (fun i => a (cast i)) (fun i => he (cast i)) c
  apply EReal.coe_le_coe_iff.mpr
  rw [henergy]
  calc
    _ ≤ ∑ i : Fin (k + 1), a ⟨k, hk⟩ * ‖c i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right (ha ?_) (sq_nonneg _)
      exact Fin.mk_le_mk.mpr (Nat.le_of_lt_succ i.isLt)
    _ = _ := by rw [← Finset.mul_sum, hnorm, mul_one]

theorem peierls_finite {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (b c : OrthonormalBasis I ℂ E)
    (a : I → ℝ) (ha : ∀ i, A (b i) = (a i : ℂ) • b i) (T : ℝ) :
    (∑ i, Real.exp (-(inner ℂ (c i) (A (c i))).re / T)) ≤
      ∑ j, Real.exp (-a j / T) := by
  have hdiag (x : E) : (inner ℂ x (A x)).re =
      ∑ j, a j * ‖inner ℂ (b j) x‖ ^ 2 := by
    calc
      _ = (inner ℂ (∑ j, b.repr x j • b j)
          (A (∑ j, b.repr x j • b j))).re := by rw [b.sum_repr]
      _ = _ := by
        simpa only [b.repr_apply_apply] using quadratic_eigen_sum A b.orthonormal a ha (b.repr x)
  have hpoint (i : I) : Real.exp (-(inner ℂ (c i) (A (c i))).re / T) ≤
      ∑ j, ‖inner ℂ (b j) (c i)‖ ^ 2 * Real.exp (-a j / T) := by
    have hw : (∑ j, ‖inner ℂ (b j) (c i)‖ ^ 2) = 1 := by
      rw [b.sum_sq_norm_inner_right, c.norm_eq_one, one_pow]
    have h := convexOn_exp.map_sum_le
      (t := Finset.univ) (w := fun j => ‖inner ℂ (b j) (c i)‖ ^ 2)
      (p := fun j => -a j / T) (fun _ _ => sq_nonneg _) hw (fun _ _ => Set.mem_univ _)
    have heq : (∑ j, ‖inner ℂ (b j) (c i)‖ ^ 2 * (-a j / T)) =
        -(inner ℂ (c i) (A (c i))).re / T := by
      rw [hdiag]
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simpa only [smul_eq_mul, heq] using h
  calc
    _ ≤ ∑ i, ∑ j, ‖inner ℂ (b j) (c i)‖ ^ 2 * Real.exp (-a j / T) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, c.sum_sq_norm_inner_left, b.norm_eq_one, one_pow, one_mul]

theorem exp_le_heatWeight (t a : ℝ) (ht : 0 ≤ t) (e : EReal)
    (he : e ≤ (a : EReal)) :
    ENNReal.ofReal (Real.exp (-t * a)) ≤ heatWeight t e := by
  classical
  have htop : e ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top a) he
  by_cases hbot : e = ⊥
  · simp [heatWeight, htop, hbot]
  · have hr : e.toReal ≤ a := by
      apply EReal.coe_le_coe_iff.mp
      rwa [EReal.coe_toReal htop hbot]
    simp only [heatWeight, if_neg htop, if_neg hbot]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr ht)

theorem finite_compression_heat_le
    {J H E : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : J →ₗ[ℂ] H) (D : Submodule ℂ J) (q : J → ℝ)
    (j : E →ₗ[ℂ] J) (hj : ∀ x, j x ∈ D) (hs : ∀ x, ‖s (j x)‖ = ‖x‖)
    (A : E →ₗ[ℂ] E) (hq : ∀ x, q (j x) = (inner ℂ x (A x)).re)
    {n : ℕ} (b c : OrthonormalBasis (Fin n) ℂ E) (a : Fin n → ℝ)
    (ha : Monotone a) (he : ∀ i, A (b i) = (a i : ℂ) • b i)
    (T : ℝ) (hT : 0 < T) :
    (∑ i, ENNReal.ofReal (Real.exp (-q (j (c i)) / T))) ≤
      heatSum s (D : Set J) q T⁻¹ := by
  have hp := peierls_finite A b c a he T
  have hpos (i : Fin n) : 0 ≤ Real.exp (-(inner ℂ (c i) (A (c i))).re / T) :=
    (Real.exp_pos _).le
  have hpos' (i : Fin n) : 0 ≤ Real.exp (-a i / T) := (Real.exp_pos _).le
  calc
    _ = ENNReal.ofReal (∑ i, Real.exp (-(inner ℂ (c i) (A (c i))).re / T)) := by
      simp only [hq, ENNReal.ofReal_sum_of_nonneg (fun i _ => hpos i)]
    _ ≤ ENNReal.ofReal (∑ i, Real.exp (-a i / T)) := ENNReal.ofReal_le_ofReal hp
    _ = ∑ i, ENNReal.ofReal (Real.exp (-a i / T)) :=
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hpos' i)
    _ ≤ ∑ i : Fin n, heatWeight T⁻¹ (minmax s (D : Set J) q i.val) := by
      apply Finset.sum_le_sum
      intro i _
      have h := exp_le_heatWeight T⁻¹ (a i) (inv_nonneg.mpr hT.le)
        (minmax s (D : Set J) q i.val)
        (minmax_le_finite_compression s D q j hj hs A hq b a ha he i.val i.isLt)
      convert h using 1
      congr 2
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun k => heatWeight T⁻¹ (minmax s (D : Set J) q k)) n]
      exact ENNReal.sum_le_tsum (Finset.range n)

end SFLean.Full.W.MGX030
