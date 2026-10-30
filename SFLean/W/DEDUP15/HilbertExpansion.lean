module

public import SFLean.W.THX006.Covariance
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP15

variable {A E : Type*} [MeasurableSpace A] {μ : Measure A}
    [NormedAddCommGroup E] [CompleteSpace E]

theorem series_integrable {I : Type*} [Countable I] (f : I → A → E)
    (hf : ∀ i, Integrable (f i) μ)
    (hs : Summable (fun i => ∫ X, ‖f i X‖ ∂μ)) :
    Integrable (fun X => ∑' i, f i X) μ ∧
      ∀ᵐ X ∂μ, Summable (fun i => ‖f i X‖) := by
  let u : I → Lp E 1 μ := fun i => (hf i).toL1 (f i)
  have hu : Summable (fun i => ‖u i‖) := by
    simpa only [u, L1.norm_of_fun_eq_integral_norm] using hs
  have hen := tsum_enorm_ne_top_iff_summable_norm.mpr hu
  have hc := ae_all_iff.mpr (fun i => (hf i).coeFn_toL1)
  have ht := Lp.coeFn_tsum hen
  have heq : (fun X => (∑' i, u i) X) =ᵐ[μ] fun X => ∑' i, f i X := by
    filter_upwards [ht, hc] with X hX hc
    exact hX.trans (tsum_congr (fun i => hc i))
  refine ⟨(memLp_one_iff_integrable.mp (Lp.memLp (∑' i, u i))).congr heq, ?_⟩
  have ha := summable_norm_of_tsum_eLpNorm_ne_top (μ := μ) (p := 1) le_rfl
    (f := fun i => (u i : A → E)) (by simpa only [← Lp.enorm_def] using hen)
  filter_upwards [ha, hc] with X hX hc
  convert hX using 1
  ext i
  exact (congrArg norm (hc i)).symm

theorem toLp_norm_square {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : A → H} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ X, ‖f X‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with X hX
  simp only [hX, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem square_series {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ℕ → A → H) (hv : ∀ k, MemLp (v k) 2 μ)
    (hs : HasSum (fun k => ‖(hv k).toLp (v k)‖ ^ 2) 1) :
    Integrable (fun X => ∑' k, ‖v k X‖ ^ 2) μ ∧
      ∀ᵐ X ∂μ, Summable (fun k => ‖v k X‖ ^ 2) := by
  have hn (k : ℕ) : (∫ X, ‖v k X‖ ^ 2 ∂μ) = ‖(hv k).toLp (v k)‖ ^ 2 :=
    (toLp_norm_square (hv k)).symm
  have hi (k : ℕ) := (hv k).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hsum : Summable (fun k => ∫ X, ‖‖v k X‖ ^ 2‖ ∂μ) := by
    simpa only [Real.norm_eq_abs, abs_pow, abs_norm, hn] using hs.summable
  simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using
    series_integrable (fun k X => ‖v k X‖ ^ 2) hi hsum

theorem enumerateGram {I : Type*} [Countable I] (u : I → Lp ℂ 2 μ)
    (hu : HasSum (fun i => ‖u i‖ ^ 2) 1) :
    ∃ w : ℕ → Lp ℂ 2 μ, HasSum (fun k => ‖w k‖ ^ 2) 1 ∧
      ∀ᵐ X ∂μ, ∀ᵐ Y ∂μ,
        (∑' k, w k X * star (w k Y)) = ∑' i, u i X * star (u i Y) := by
  let : Encodable I := Encodable.ofCountable I
  let code : I → ℕ := Encodable.encode
  have hinj : Function.Injective code := Encodable.encode_injective
  let w : ℕ → Lp ℂ 2 μ := Function.extend code u 0
  have hw (i : I) : w (code i) = u i := hinj.extend_apply _ _ i
  have hz (k : ℕ) (hk : k ∉ range code) : w k = 0 := Function.extend_apply' _ _ _ hk
  refine ⟨w, ?_, ?_⟩
  · refine (hinj.hasSum_iff ?_).mp ?_
    · intro k hk
      simp only [hz k hk, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    · simpa only [Function.comp_def, hw] using hu
  · filter_upwards [Lp.coeFn_zero ℂ 2 μ] with X hX
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with Y hY
    calc
      _ = ∑' i, w (code i) X * star (w (code i) Y) := by
        symm
        apply hinj.tsum_eq (f := fun k : ℕ => w k X * star (w k Y))
        intro k hk
        by_contra h
        apply hk
        change w k X * star (w k Y) = 0
        rw [hz k h, hX, hY]
        simp
      _ = _ := by simp only [hw]

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Countable I]

def basisCoefficient (b : HilbertBasis I ℂ H) (v : A → H)
    (hv : MemLp v 2 μ) (i : I) : Lp ℂ 2 μ :=
  (hv.const_inner (b i)).toLp (fun X => inner ℂ (b i) (v X))

theorem basisCoefficient_norm (b : HilbertBasis I ℂ H) (v : A → H)
    (hv : MemLp v 2 μ) :
    HasSum (fun i => ‖basisCoefficient b v hv i‖ ^ 2) (‖hv.toLp v‖ ^ 2) := by
  have hi := hv.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hc (i : I) : AEStronglyMeasurable (fun X => ‖inner ℂ (b i) (v X)‖ ^ 2) μ :=
    (hv.const_inner (b i)).aestronglyMeasurable.norm.pow 2
  have hs := hasSum_integral_of_dominated_convergence
    (fun i X => ‖inner ℂ (b i) (v X)‖ ^ 2) hc
    (fun i => ae_of_all _ (fun X => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]))
    (ae_of_all _ (fun X => (OAI.HardSphere.Density.parseval b (v X)).summable))
    (hi.congr (ae_of_all _ (fun X => (OAI.HardSphere.Density.parseval b (v X)).tsum_eq.symm)))
    (ae_of_all _ (fun X => OAI.HardSphere.Density.parseval b (v X)))
  simpa only [basisCoefficient, toLp_norm_square] using hs

theorem hilbertGramExpansion (b : HilbertBasis I ℂ H) (v : ℕ → A → H)
    (hv : ∀ k, MemLp (v k) 2 μ)
    (hs : HasSum (fun k => ‖(hv k).toLp (v k)‖ ^ 2) 1) :
    ∃ w : ℕ → Lp ℂ 2 μ, HasSum (fun k => ‖w k‖ ^ 2) 1 ∧
      ∀ᵐ X ∂μ, ∀ᵐ Y ∂μ,
        (∑' k, w k X * star (w k Y)) = ∑' k, inner ℂ (v k Y) (v k X) := by
  let u : ℕ × I → Lp ℂ 2 μ := fun t => basisCoefficient b (v t.1) (hv t.1) t.2
  have hrow (k : ℕ) := basisCoefficient_norm b (v k) (hv k)
  have hsum : Summable (fun t : ℕ × I => ‖u t‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun k => (hrow k).summable, ?_⟩
    simpa only [u, (hrow _).tsum_eq] using hs.summable
  have htotal : HasSum (fun t : ℕ × I => ‖u t‖ ^ 2) 1 := by
    apply hsum.hasSum_iff.mpr
    rw [hsum.tsum_prod]
    simpa only [u, (hrow _).tsum_eq] using hs.tsum_eq
  obtain ⟨w, hw, hker⟩ := enumerateGram u htotal
  have hcoef : ∀ᵐ X ∂μ, ∀ t : ℕ × I, u t X = inner ℂ (b t.2) (v t.1 X) := by
    apply ae_all_iff.mpr
    intro t
    exact ((hv t.1).const_inner (𝕜 := ℂ) (b t.2)).coeFn_toLp
  have hpoint := (square_series v hv hs).2
  refine ⟨w, hw, ?_⟩
  filter_upwards [hpoint, hcoef, hker] with X hX hcoefX hkX
  filter_upwards [hpoint, hcoef, hkX] with Y hY hcoefY hkY
  rw [hkY]
  have hsq (Z : A) (hZ : Summable (fun k => ‖v k Z‖ ^ 2)) :
      Summable (fun t : ℕ × I => ‖inner ℂ (b t.2) (v t.1 Z)‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun k => (OAI.HardSphere.Density.parseval b (v k Z)).summable, ?_⟩
    simpa only [(OAI.HardSphere.Density.parseval b _).tsum_eq] using hZ
  have hp : Summable (fun t : ℕ × I =>
      inner ℂ (b t.2) (v t.1 X) * star (inner ℂ (b t.2) (v t.1 Y))) := by
    apply Summable.of_norm_bounded
      ((((hsq X hX).add (hsq Y hY)).div_const 2))
    intro t
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖inner ℂ (b t.2) (v t.1 X)‖ -
      ‖inner ℂ (b t.2) (v t.1 Y)‖)]
  change (∑' t : ℕ × I, u t X * star (u t Y)) = _
  simp_rw [show ∀ t : ℕ × I, u t X = inner ℂ (b t.2) (v t.1 X) from hcoefX,
    show ∀ t : ℕ × I, u t Y = inner ℂ (b t.2) (v t.1 Y) from hcoefY]
  rw [hp.tsum_prod]
  apply tsum_congr
  intro k
  convert b.tsum_inner_mul_inner (v k Y) (v k X) using 1
  apply tsum_congr
  intro i
  rw [← inner_conj_symm (v k Y) (b i)]
  simp only [starRingEnd_apply, mul_comm]

end SFLean.Full.W.DEDUP15
