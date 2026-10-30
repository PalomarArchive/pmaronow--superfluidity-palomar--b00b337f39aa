module

public import SFLean.W.AFC.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AFC
open SFLean.Full.Thermal.Slab

theorem centered_expansion (q : Parameters) (y : SFLean.Full.Defs.Paths.R3) (k : ℕ)
    (hi : ∀ f : Fin (2*k) → Fin (meshCount q),
      Integrable (meshWord q y f) (motion (delta q) y)) :
    Integrable (fun z => |(meshCount q : ℝ)⁻¹ * ∑ j, meshCentered q y j z|^(2*k))
      (motion (delta q) y) ∧
    (∫ z, |(meshCount q : ℝ)⁻¹ * ∑ j, meshCentered q y j z|^(2*k)
      ∂motion (delta q) y) =
        ((meshCount q : ℝ)⁻¹)^(2*k) *
          ∑ f : Fin (2*k) → Fin (meshCount q), ∫ z, meshWord q y f z ∂motion (delta q) y := by
  have he (z : SinglePath) :
      |(meshCount q : ℝ)⁻¹ * ∑ j, meshCentered q y j z|^(2*k) =
      ((meshCount q : ℝ)⁻¹)^(2*k) *
        ∑ f : Fin (2*k) → Fin (meshCount q), meshWord q y f z := by
    have habs (x : ℝ) : |x|^(2*k) = x^(2*k) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [habs, mul_pow, Fintype.sum_pow]
    rfl
  have hsum := (integrable_finsetSum Finset.univ (fun f _ => hi f)).const_mul
    (((meshCount q : ℝ)⁻¹)^(2*k))
  refine ⟨hsum.congr (Filter.Eventually.of_forall fun z => (he z).symm), ?_⟩
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun f _ => hi f)]

theorem meshCenteredUniform_of_words (hw : CenteredWordStatement)
    (hc : RepeatedWordCountStatement) (hind : MeshIndependenceLeafStatement)
    (hp : MeshPowerStatement) (s : Spatial) : MeshCenteredUniformStatement s := by
  classical
  intro t _ht k hk
  obtain ⟨Cw, hCw, hw⟩ := hw hind hp k hk
  obtain ⟨Cc, hCc, hc⟩ := hc k hk
  refine ⟨Cw*Cc, 3, mul_pos hCw hCc, by norm_num, ?_⟩
  intro q _hqt _hqa _hD hq y
  have hf := hw s q hq y
  obtain ⟨hi, he⟩ := centered_expansion q y k (fun f => (hf f).1)
  refine ⟨hi, ?_⟩
  change (∫ z, |(meshCount q : ℝ)⁻¹ * ∑ j, meshCentered q y j z|^(2*k)
    ∂motion (delta q) y) ≤ _
  rw [he]
  have hzero (f : Fin (2*k) → Fin (meshCount q)) (h : f ∉ repeatedWords q k) :
      (∫ z, meshWord q y f z ∂motion (delta q) y) = 0 := by
    apply (hf f).2.2
    simpa only [repeatedWords, Finset.mem_filter, Finset.mem_univ,
      true_and, not_forall, not_not] using h
  have hsum : (∑ f : Fin (2*k) → Fin (meshCount q),
      ∫ z, meshWord q y f z ∂motion (delta q) y) ≤
        ((repeatedWords q k).card : ℝ)*Cw := by
    calc
      _ = ∑ f ∈ repeatedWords q k, ∫ z, meshWord q y f z ∂motion (delta q) y := by
        exact (Finset.sum_subset (Finset.subset_univ _) (fun f _ hf => hzero f hf)).symm
      _ ≤ ∑ _f ∈ repeatedWords q k, Cw := Finset.sum_le_sum fun f _ =>
        (le_abs_self _).trans (hf f).2.1
      _ = _ := by simp
  have hm : (0 : ℝ) < halfMesh q := by exact_mod_cast hq.2.1
  have hn : (halfMesh q : ℝ) ≤ meshCount q := by
    dsimp [meshCount]
    push_cast
    linarith
  have hinv : (meshCount q : ℝ)⁻¹ ≤ (halfMesh q : ℝ)⁻¹ := inv_anti₀ hm hn
  have hnf : 0 ≤ ((meshCount q : ℝ)⁻¹)^(2*k) := by positivity
  have hfactor : ((meshCount q : ℝ)⁻¹)^(2*k)*(halfMesh q : ℝ)^k ≤
      (halfMesh q : ℝ)^(-(k : ℝ)) := by
    calc
      _ ≤ ((halfMesh q : ℝ)⁻¹)^(2*k)*(halfMesh q : ℝ)^k :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hinv _) (by positivity)
      _ = (halfMesh q : ℝ)^(-(k : ℝ)) := by
        rw [Real.rpow_neg hm.le, Real.rpow_natCast, show 2*k = k+k by omega, pow_add, inv_pow]
        field_simp
  calc
    _ ≤ ((meshCount q : ℝ)⁻¹)^(2*k)*(((repeatedWords q k).card : ℝ)*Cw) :=
      mul_le_mul_of_nonneg_left hsum hnf
    _ ≤ ((meshCount q : ℝ)⁻¹)^(2*k)*(Cc*(halfMesh q : ℝ)^k*Cw) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc q hq.2.1) hCw.le) hnf
    _ = (Cw*Cc)*(((meshCount q : ℝ)⁻¹)^(2*k)*(halfMesh q : ℝ)^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (mul_pos hCw hCc).le

end SFLean.Full.Contrib.AFC
