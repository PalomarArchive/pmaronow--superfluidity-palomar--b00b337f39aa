module

public import SFLean.Full.Area.SeriesLimitNodes
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.ARW044

open SFLean.Full.Defs.Paths SFLean.Full.Area

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma inner_toLp_eq_integral_mul {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

lemma tendsto_integral_mul_of_L2 {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hflim : Tendsto (fun n => eLpNorm (f n - F) 2 μ) atTop (𝓝 0))
    (hglim : Tendsto (fun n => eLpNorm (g n - G) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g n x ∂μ) atTop (𝓝 (∫ x, F x * G x ∂μ)) := by
  have hf' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf F hF).mpr hflim
  have hg' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg G hG).mpr hglim
  simpa only [inner_toLp_eq_integral_mul] using hf'.inner (𝕜 := ℝ) hg'

lemma coordinate_memLp {f : Ω → R3} (hf : MemLp f 2 μ) (i : Fin 3) :
    MemLp (fun x => f x i) 2 μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hf

lemma coordinate_L2_tendsto {f : ℕ → Ω → R3} {F : Ω → R3}
    (hf : ∀ n, MemLp (f n) 2 μ) (hF : MemLp F 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (f n - F) 2 μ) atTop (𝓝 0))
    (i : Fin 3) :
    Tendsto (fun n => eLpNorm (fun x => f n x i - F x i) 2 μ) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · exact fun n => bot_le
  · intro n
    apply eLpNorm_mono_ae ((coordinate_memLp (hf n) i).sub
      (coordinate_memLp hF i)).aestronglyMeasurable
    exact ae_of_all μ fun x => PiLp.norm_apply_le (f n x - F x) i

theorem WienerLimitMeanCovarianceStatement_holds :
    SFLean.Full.Area.WienerLimitMeanCovarianceStatement := by
  intro hconv hfinite
  have : IsFiniteMeasure wiener3 := by
    unfold wiener3 noise3Law noiseLaw
    infer_instance
  have hlim (i : Fin 3) := coordinate_L2_tendsto
    (fun n => (hfinite.1 n).1) hconv.2.1 hconv.2.2 i
  have harea (i : Fin 3) := coordinate_memLp hconv.2.1 i
  have hsum (n : ℕ) (i : Fin 3) := coordinate_memLp (hfinite.1 n).1 i
  constructor
  · have hmean (i : Fin 3) : (∫ w, singleArea 0 w i ∂wiener3) = 0 := by
      have hone : MemLp (fun _ : Path => (1 : ℝ)) 2 wiener3 := memLp_const 1
      have hzero : Tendsto
          (fun _ : ℕ => eLpNorm ((fun _ : Path => (1 : ℝ)) - (fun _ => 1)) 2 wiener3)
          atTop (𝓝 0) := by simp
      have hmeans := tendsto_integral_mul_of_L2
        (fun n => hsum n i) (fun _ => hone) (harea i) hone (hlim i) hzero
      simp only [mul_one] at hmeans
      have hfiniteMean (n : ℕ) : (∫ w, singleLeftSum n 0 w i ∂wiener3) = 0 := by
        have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
          ((hfinite.1 n).1.integrable (by norm_num))
        change (∫ w, singleLeftSum n 0 w i ∂wiener3) =
          (∫ w, singleLeftSum n 0 w ∂wiener3) i at hproj
        rw [hproj, (hfinite.1 n).2]
        rfl
      apply tendsto_nhds_unique hmeans
      simpa only [hfiniteMean] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    ext i
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (hconv.2.1.integrable (by norm_num))
    change (∫ w, singleArea 0 w i ∂wiener3) =
      (∫ w, singleArea 0 w ∂wiener3) i at hproj
    exact hproj.symm.trans (hmean i)
  · intro i j
    refine ⟨(harea i).integrable_mul (harea j), ?_⟩
    have hproducts := tendsto_integral_mul_of_L2
      (fun n => hsum n i) (fun n => hsum n j) (harea i) (harea j) (hlim i) (hlim j)
    have hpowers : Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hformula : Tendsto
        (fun n : ℕ => (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ)^n) * delta i j)
        atTop (𝓝 ((1 / 4 : ℝ) * delta i j)) := by
      simpa using ((hpowers.const_sub 1).const_mul (1 / 4 : ℝ)).mul_const
        (delta i j)
    apply tendsto_nhds_unique hproducts
    simpa only [(hfinite.2 _ _ le_rfl i j).2] using hformula

end SFLean.Full.W.ARW044
