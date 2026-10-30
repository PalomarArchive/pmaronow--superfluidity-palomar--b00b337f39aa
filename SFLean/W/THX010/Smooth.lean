module

public import SFLean.W.THX010.Tensor
public import SFLean.W.THX010.Sparse

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.THX010

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW002 SFLean.Full.W.THW048

theorem projection_minimizes {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) (z : ℂ) :
    ‖f - constantProjection μ f‖ ^ 2 ≤ ‖f - Lp.const 2 μ z‖ ^ 2 := by
  let K := Submodule.span ℂ {Lp.const 2 μ (1 : ℂ)}
  have hz : Lp.const 2 μ z ∈ K := by
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z, ?_⟩
    simpa using ((Lp.constₗ 2 μ ℂ).map_smul z (1 : ℂ)).symm
  have hn : ‖f - K.starProjection f‖ ≤ ‖f - Lp.const 2 μ z‖ := by
    rw [Submodule.starProjection_minimal]
    let t : K := ⟨Lp.const 2 μ z, hz⟩
    have hb : BddBelow (Set.range (fun x : K => ‖f - (x : Lp ℂ 2 μ)‖)) := by
      refine ⟨0, ?_⟩
      rintro y ⟨x, rfl⟩
      exact norm_nonneg _
    exact ciInf_le hb t
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn

theorem cube_part_centered_bound (c : Point) {l : ℝ} (hl : 0 < l)
    (f : Config 1 → ℂ) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ p, MemLp (derivative 1 f p) 2 (cubeLaw 1 c l)) (b : Bool) :
    (∫ X, (complexPart b (f X) -
      (∫ Y, complexPart b (f Y) ∂cubeLaw 1 c l) / l ^ 3) ^ 2 ∂cubeLaw 1 c l) ≤
      l ^ 2 / 8 * ∑ p : Direction 1,
        ∫ X, (complexPart b (derivative 1 f p X)) ^ 2 ∂cubeLaw 1 c l := by
  let W : (Fin (1 * 3) → ℝ) → ℝ := fun x => complexPart b (f (configEquiv 1 x))
  have hW : ContDiff ℝ ∞ W :=
    (complexPart b).contDiff.comp (hf.comp (configEquiv 1).contDiff)
  have h := scaledCube_centered_bound (1 * 3) (flatCenter 1 c l)
    (r := l / 2) (by positivity) W hW
  have he : 2 * (l / 2) = l := by ring
  simp only [W, he, coordPartial_flat 1 f hf] at h
  have hs (x : Fin (1 * 3) → ℝ) :
      (∑ k : Fin (1 * 3),
        (complexPart b (derivative 1 f (finProdFinEquiv.symm k) (configEquiv 1 x))) ^ 2) =
      ∑ p : Direction 1, (complexPart b (derivative 1 f p (configEquiv 1 x))) ^ 2 :=
    finProdFinEquiv.symm.sum_comp (fun p : Direction 1 =>
      (complexPart b (derivative 1 f p (configEquiv 1 x))) ^ 2)
  simp_rw [hs] at h
  rw [← cube_integral_flat 1 c hl (fun X => complexPart b (f X))] at h
  simp only [Nat.one_mul] at h
  rw [← cube_integral_flat 1 c hl (fun X => (complexPart b (f X) -
    (∫ Y, complexPart b (f Y) ∂cubeLaw 1 c l) / l ^ 3) ^ 2)] at h
  rw [← cube_integral_flat 1 c hl (fun X =>
    ∑ p : Direction 1, (complexPart b (derivative 1 f p X)) ^ 2)] at h
  rw [integral_finsetSum _ (fun p _ => complexPart_integrable_sq (hd p) b)] at h
  convert h using 1
  ring

theorem smooth_cube_projection_bound (c : Point) {l : ℝ} (hl : 0 < l)
    (f : Config 1 → ℂ) (hf : ContDiff ℝ ∞ f)
    (hm : MemLp f 2 (cubeLaw 1 c l))
    (hd : ∀ p, MemLp (derivative 1 f p) 2 (cubeLaw 1 c l)) :
    ‖hm.toLp f - cubeProjection c l (hm.toLp f)‖ ^ 2 ≤
      l ^ 2 / 8 * ∑ p : Direction 1, ‖(hd p).toLp (derivative 1 f p)‖ ^ 2 := by
  let := cube_law_finite c l
  let z : ℂ := (l ^ 3)⁻¹ • ∫ X, f X ∂cubeLaw 1 c l
  have hpart (b : Bool) : complexPart b z =
      (∫ X, complexPart b (f X) ∂cubeLaw 1 c l) / l ^ 3 := by
    change complexPart b (((l ^ 3)⁻¹ : ℝ) • ∫ X, f X ∂cubeLaw 1 c l) = _
    rw [map_smul, ← (complexPart b).integral_comp_comm (hm.integrable (by norm_num))]
    change (l ^ 3)⁻¹ * _ = _
    ring
  have h₀ := cube_part_centered_bound c hl f hf hd false
  have h₁ := cube_part_centered_bound c hl f hf hd true
  rw [← hpart false] at h₀
  rw [← hpart true] at h₁
  have hn : ‖hm.toLp f - Lp.const 2 (cubeLaw 1 c l) z‖ ^ 2 =
      (∫ X, (complexPart false (f X) - complexPart false z) ^ 2 ∂cubeLaw 1 c l) +
      ∫ X, (complexPart true (f X) - complexPart true z) ^ 2 ∂cubeLaw 1 c l := by
    have hc : (memLp_const z : MemLp (fun _ : Config 1 => z) 2 (cubeLaw 1 c l)).toLp
        (fun _ => z) = Lp.const 2 (cubeLaw 1 c l) z := rfl
    rw [← hc, toLp_sub_norm_sq]
    simp_rw [complex_norm_sq_parts, map_sub]
    apply integral_add
    · simpa only [Pi.sub_apply, map_sub] using
        complexPart_integrable_sq (hm.sub (memLp_const z)) false
    · simpa only [Pi.sub_apply, map_sub] using
        complexPart_integrable_sq (hm.sub (memLp_const z)) true
  have he : (∑ p : Direction 1,
      ∫ X, (complexPart false (derivative 1 f p X)) ^ 2 ∂cubeLaw 1 c l) +
      (∑ p : Direction 1,
        ∫ X, (complexPart true (derivative 1 f p X)) ^ 2 ∂cubeLaw 1 c l) =
      ∑ p : Direction 1, ‖(hd p).toLp (derivative 1 f p)‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [toLp_norm_sq]
    simp_rw [complex_norm_sq_parts]
    exact (integral_add (complexPart_integrable_sq (hd p) false)
      (complexPart_integrable_sq (hd p) true)).symm
  have hb : ‖hm.toLp f - Lp.const 2 (cubeLaw 1 c l) z‖ ^ 2 ≤
      l ^ 2 / 8 * ∑ p : Direction 1, ‖(hd p).toLp (derivative 1 f p)‖ ^ 2 := by
    rw [hn, ← he, mul_add]
    exact add_le_add h₀ h₁
  exact (projection_minimizes (cubeLaw 1 c l) (hm.toLp f) z).trans hb

end SFLean.Full.W.THX010
