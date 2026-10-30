module

public import SFLean.W.OPW062.Pair
public import SFLean.W.HFKA05.EnergyTransfer
public import OAI.Analysis.HardSphere.Operators.SemigroupLaplaceDerivWithin

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.CFIX02

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def quadraticDefect (T : H →L[ℂ] H) (u : H) : ℝ :=
  ‖u‖ ^ 2 - (inner ℂ u (T u)).re

theorem defect_polarization (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (v u : H) :
    quadraticDefect T v + quadraticDefect T u - quadraticDefect T (v - u) =
      2 * (inner ℂ v (u - T u)).re := by
  have he : (inner ℂ u (T v)).re = (inner ℂ v (T u)).re := by
    calc
      _ = (inner ℂ (T v) u).re := by
        simpa only [RCLike.re_to_complex] using (inner_re_symm (𝕜 := ℂ) u (T v))
      _ = _ := congrArg Complex.re
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT v u)
  simp only [quadraticDefect, norm_sub_sq (𝕜 := ℂ), map_sub, inner_sub_left, inner_sub_right,
    Complex.sub_re, RCLike.re_to_complex, he]
  ring

end Hilbert

section Form
variable {J H : Type*} [AddCommGroup J] [Module ℂ J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (s : J →ₗ[ℂ] H) (b : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (q : J → ℝ)
  (hb : ∀ u v, b u v = star (b v u)) (hq : ∀ u, b u u = (q u : ℂ))

include hb hq

theorem form_quadratic_sub (v u : J) :
    q (v - u) = q v + q u - 2 * (b v u).re := by
  have he := hq (v - u)
  simp only [map_sub, LinearMap.sub_apply] at he
  rw [hq v, hq u, hb u v] at he
  have hr := congrArg Complex.re he
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re] at hr
  linarith

theorem energy_pairing_limit (P : ℝ → H →L[ℂ] H)
    (hsa : ∀ t, 0 < t → IsSelfAdjoint (P t))
    (hd : ∀ u : J, Tendsto (fun t : ℝ => t⁻¹ * quadraticDefect (P t) (s u))
      (𝓝[>] 0) (𝓝 (q u))) (u v : J) :
    Tendsto (fun t : ℝ => t⁻¹ * (inner ℂ (s v) (s u - P t (s u))).re)
      (𝓝[>] 0) (𝓝 (b v u).re) := by
  have h := (((hd v).add (hd u)).sub (hd (v - u))).div_const 2
  rw [form_quadratic_sub b q hb hq v u] at h
  have hv : (q v + q u - (q v + q u - 2 * (b v u).re)) / 2 = (b v u).re := by ring
  rw [hv] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [map_sub]
  have hp := defect_polarization (P t) (hsa t ht) (s v) (s u)
  calc
    _ = t⁻¹ * (quadraticDefect (P t) (s v) + quadraticDefect (P t) (s u) -
      quadraticDefect (P t) (s v - s u)) / 2 := by ring
    _ = _ := by rw [hp]; ring

theorem form_pairing_of_strong_limit (P : ℝ → H →L[ℂ] H)
    (hsa : ∀ t, 0 < t → IsSelfAdjoint (P t))
    (hd : ∀ u : J, Tendsto (fun t : ℝ => t⁻¹ * quadraticDefect (P t) (s u))
      (𝓝[>] 0) (𝓝 (q u))) (u : J) (f : H)
    (hf : Tendsto (fun t : ℝ => (t⁻¹ : ℂ) • (s u - P t (s u)))
      (𝓝[>] 0) (𝓝 f)) (v : J) : b v u = inner ℂ (s v) f := by
  have hr (w : J) : (b w u).re = (inner ℂ (s w) f).re := by
    have h := Complex.continuous_re.tendsto (inner ℂ (s w) f) |>.comp
      ((tendsto_const_nhds (x := s w)).inner (𝕜 := ℂ) hf)
    simp only [Function.comp_def, inner_smul_right, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h
    exact tendsto_nhds_unique (energy_pairing_limit s b q hb hq P hsa hd u w) h
  apply Complex.ext
  · exact hr v
  · have hi := hr (Complex.I • v)
    have hbI : b (Complex.I • v) u = (-Complex.I) * b v u := by
      have ht := congrArg (fun L : J →ₗ[ℂ] ℂ => L u) (map_smulₛₗ b Complex.I v)
      change b (Complex.I • v) u = star Complex.I * b v u at ht
      simpa only [Complex.star_def, Complex.conj_I] using ht
    rw [hbI, map_smul] at hi
    simpa only [inner_smul_left, Complex.star_def, Complex.conj_I,
      neg_mul, Complex.I_mul_re, Complex.neg_re, neg_neg] using hi

end Form

end SFLean.Full.W.CFIX02
