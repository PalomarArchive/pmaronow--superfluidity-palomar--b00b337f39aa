module

public import SFLean.W.WRX023.KernelTools
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.F2OP016

variable {α I : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

theorem separated_memLp (f g : Lp ℂ 2 μ) :
    MemLp (fun z : α × α => f z.1 * star (g z.2)) 2 (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun z : α × α => f z.1 * star (g z.2))
      (μ.prod μ) :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)) |>.mul
        ((Lp.aestronglyMeasurable g).star.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)))
  apply (memLp_two_iff_integrable_sq_norm hm).2
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1
    (Lp.memLp f)
  have hg := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1
    (Lp.memLp g)
  simpa only [norm_mul, norm_star, mul_pow] using hf.mul_prod hg

def separated (f g : Lp ℂ 2 μ) : Lp ℂ 2 (μ.prod μ) :=
  (separated_memLp f g).toLp _

theorem separated_ae (f g : Lp ℂ 2 μ) :
    (fun z => separated f g z) =ᵐ[μ.prod μ] fun z => f z.1 * star (g z.2) :=
  (separated_memLp f g).coeFn_toLp

theorem separated_inner (a b c d : Lp ℂ 2 μ) :
    inner ℂ (separated a b) (separated c d) = inner ℂ a c * inner ℂ d b := by
  simpa only [star_one, one_mul] using WRX023.inner_rankOne
    (separated a b) (separated c d) a b c d 1 1
    (by simpa only [one_mul] using separated_ae a b)
    (by simpa only [one_mul] using separated_ae c d)

theorem separated_orthonormal (e : I → Lp ℂ 2 μ) (he : Orthonormal ℂ e) :
    Orthonormal ℂ (fun i => separated (e i) (e i)) := by
  classical
  rw [orthonormal_iff_ite] at he ⊢
  intro i j
  rw [separated_inner, he, he]
  split_ifs <;> simp_all

theorem sum_eq_of_inner_data {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (e : I → E) (he : Orthonormal ℂ e)
    (w : I → ℝ) (S K : E) (hs : HasSum (fun i => (w i : ℂ) • e i) S)
    (hc : ∀ i, inner ℂ (e i) K = (w i : ℂ))
    (hn : inner ℂ K K = ∑' i, ((w i : ℂ) ^ 2)) : S = K := by
  classical
  have hS (i : I) : inner ℂ (e i) S = (w i : ℂ) := by
    have h := hs.mapL (innerSL ℂ (e i))
    simp only [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.mp he] at h
    simpa using h.tsum_eq.symm
  have hSK : inner ℂ S K = ∑' i, ((w i : ℂ) ^ 2) := by
    have h := hs.mapL (innerSLFlip ℂ K)
    simpa only [innerSLFlip_apply_apply, inner_smul_left, hc, Complex.conj_ofReal,
      pow_two] using h.tsum_eq.symm
  have hSS : inner ℂ S S = ∑' i, ((w i : ℂ) ^ 2) := by
    have h := hs.mapL (innerSLFlip ℂ S)
    simpa only [innerSLFlip_apply_apply, inner_smul_left, hS, Complex.conj_ofReal,
      pow_two] using h.tsum_eq.symm
  have hKS : inner ℂ K S = ∑' i, ((w i : ℂ) ^ 2) := by
    rw [← inner_conj_symm K S, hSK, ← hn, inner_self_conj]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hSS, hSK, hKS, hn]
  ring

end SFLean.Full.W.F2OP016
