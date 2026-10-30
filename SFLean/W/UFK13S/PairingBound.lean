module

public import SFLean.W.UFK13S.Modulus
public import SFLean.Full.Contrib.HFKA05.Nodes

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK13S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA05
open SFLean.Full.W.HFKA02

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem kernelPair_domination (G : Set (Euclidean ι)) (hG : IsOpen G)
    (k k₀ : Euclidean ι → Euclidean ι → ℂ)
    (hk₀ : ∀ x y, ((k₀ x y).re : ℂ) = k₀ x y)
    (q : ℝ) (hk : ∀ x y, ‖k x y‖ ≤ q * (k₀ x y).re)
    (f g : Space ι G)
    (hi₀ : Integrable (kernelPair (euclideanLaw ι) k₀ (modulus G hG f) (modulus G hG g))
      ((euclideanLaw ι).prod (euclideanLaw ι))) :
    ‖∫ z, kernelPair (euclideanLaw ι) k f g z ∂((euclideanLaw ι).prod (euclideanLaw ι))‖ ≤
      q * (∫ z, kernelPair (euclideanLaw ι) k₀ (modulus G hG f) (modulus G hG g) z
        ∂((euclideanLaw ι).prod (euclideanLaw ι))).re := by
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hfg : ∀ᵐ z ∂((euclideanLaw ι).prod (euclideanLaw ι)),
      ‖kernelPair (euclideanLaw ι) k f g z‖ ≤
        q * (kernelPair (euclideanLaw ι) k₀ (modulus G hG f) (modulus G hG g) z).re := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (modulus_ae G hG g),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (modulus_ae G hG f)] with z hg hf
    simp only [Function.comp_def] at hg hf
    simp only [kernelPair, hg, hf, norm_mul, norm_star]
    have heq :
        (star (‖(g : EuclideanL2 ι) z.1‖ : ℂ) * k₀ z.1 z.2 *
          (‖(f : EuclideanL2 ι) z.2‖ : ℂ)).re =
          ‖(g : EuclideanL2 ι) z.1‖ * (k₀ z.1 z.2).re * ‖(f : EuclideanL2 ι) z.2‖ := by
      rw [← hk₀ z.1 z.2]
      simp
    rw [heq]
    calc
      _ ≤ ‖(g : EuclideanL2 ι) z.1‖ * (q * (k₀ z.1 z.2).re) *
          ‖(f : EuclideanL2 ι) z.2‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hk z.1 z.2) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∫ z, ‖kernelPair (euclideanLaw ι) k f g z‖
        ∂((euclideanLaw ι).prod (euclideanLaw ι)) := norm_integral_le_integral_norm _
    _ ≤ ∫ z, q * (kernelPair (euclideanLaw ι) k₀ (modulus G hG f) (modulus G hG g) z).re
        ∂((euclideanLaw ι).prod (euclideanLaw ι)) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hi₀.re.const_mul q) hfg
    _ = _ := (integral_const_mul q _).trans
      (congrArg (fun r : ℝ => q * r) (integral_re hi₀))

theorem operator_domination (G : Set (Euclidean ι)) (hG : IsOpen G)
    (A A₀ : Space ι G →L[ℂ] Space ι G)
    (k k₀ : Euclidean ι → Euclidean ι → ℂ)
    (hk₀ : ∀ x y, ((k₀ x y).re : ℂ) = k₀ x y)
    (q : ℝ) (hq : 0 ≤ q) (hk : ∀ x y, ‖k x y‖ ≤ q * (k₀ x y).re)
    (hpair : ∀ f g : Space ι G, inner ℂ g (A f) =
      ∫ z, kernelPair (euclideanLaw ι) k f g z ∂((euclideanLaw ι).prod (euclideanLaw ι)))
    (hpair₀ : ∀ f g : Space ι G,
      Integrable (kernelPair (euclideanLaw ι) k₀ f g) ((euclideanLaw ι).prod (euclideanLaw ι)) ∧
      inner ℂ g (A₀ f) = ∫ z, kernelPair (euclideanLaw ι) k₀ f g z
        ∂((euclideanLaw ι).prod (euclideanLaw ι)))
    (hnorm₀ : ∀ f, ‖A₀ f‖ ≤ ‖f‖) : ‖A‖ ≤ q := by
  apply A.opNorm_le_bound hq
  intro f
  have hmat : ‖inner ℂ (A f) (A f)‖ ≤ q * (‖A f‖ * ‖f‖) := by
    rw [hpair f (A f)]
    calc
      _ ≤ q * (∫ z, kernelPair (euclideanLaw ι) k₀ (modulus G hG f) (modulus G hG (A f)) z
            ∂((euclideanLaw ι).prod (euclideanLaw ι))).re :=
        kernelPair_domination G hG k k₀ hk₀ q hk f (A f)
          (hpair₀ (modulus G hG f) (modulus G hG (A f))).1
      _ = q * (inner ℂ (modulus G hG (A f)) (A₀ (modulus G hG f))).re := by
        rw [(hpair₀ (modulus G hG f) (modulus G hG (A f))).2]
      _ ≤ q * (‖modulus G hG (A f)‖ * ‖A₀ (modulus G hG f)‖) :=
        mul_le_mul_of_nonneg_left (re_inner_le_norm (𝕜 := ℂ) _ _) hq
      _ ≤ q * (‖modulus G hG (A f)‖ * ‖modulus G hG f‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hnorm₀ _) (norm_nonneg _)) hq
      _ = _ := by rw [modulus_norm, modulus_norm]
  have hsq : ‖A f‖ ^ 2 ≤ q * (‖A f‖ * ‖f‖) :=
    (show ‖A f‖ ^ 2 ≤ ‖inner ℂ (A f) (A f)‖ from
      (norm_sq_eq_re_inner (𝕜 := ℂ) (A f)).le.trans
        (Complex.re_le_norm _)).trans hmat
  by_contra hnot
  have hlt : q * ‖f‖ < ‖A f‖ := lt_of_not_ge hnot
  have ha : 0 < ‖A f‖ := lt_of_le_of_lt (mul_nonneg hq (norm_nonneg _)) hlt
  nlinarith [mul_lt_mul_of_pos_left hlt ha]

end SFLean.Full.W.UFK13S
