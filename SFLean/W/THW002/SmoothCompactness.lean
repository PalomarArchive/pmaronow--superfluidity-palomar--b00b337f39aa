module

public import SFLean.W.THW002.ScalarBounds
public import SFLean.W.THW002.ScaledCompactness

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.THW002
open SFLean.Full.Thermal.Energy

theorem smooth_flat_energy_bound (j : ℕ) (c : Point) {l C : ℝ} (hl : 0 < l)
    (hC : 0 ≤ C) (f : Config j → ℂ) (hf : ContDiff ℝ ∞ f)
    (hm : MemLp f 2 (cubeLaw j c l))
    (hd : ∀ p, MemLp (derivative j f p) 2 (cubeLaw j c l))
    (hb : ‖(hm.toLp f, fun p => (hd p).toLp (derivative j f p))‖ ≤ C)
    (b : Bool) :
    (∫ x in realScaledCube (j*3) (flatCenter j c l) (l/2),
      (complexPart b (f (configEquiv j x)))^2 ∂flatLaw (j*3)) +
    (∫ x in realScaledCube (j*3) (flatCenter j c l) (l/2),
      ∑ k, (coordPartial (fun y => complexPart b (f (configEquiv j y))) x k)^2
        ∂flatLaw (j*3)) ≤ ((j*3 : ℕ)+1 : ℝ)*C^2 := by
  let z : CubeJet j c l := (hm.toLp f, fun p => (hd p).toLp (derivative j f p))
  have hval : ‖hm.toLp f‖ ≤ C := (norm_fst_le z).trans hb
  have hder (p : Direction j) : ‖(hd p).toLp (derivative j f p)‖ ≤ C :=
    (norm_le_pi_norm z.2 p).trans ((norm_snd_le z).trans hb)
  let W : (Fin (j*3) → ℝ) → ℝ := fun x => complexPart b (f (configEquiv j x))
  have hW : ContDiff ℝ ∞ W :=
    (complexPart b).contDiff.comp (hf.comp (configEquiv j).contDiff)
  have hv : (∫ x in realScaledCube (j*3) (flatCenter j c l) (l/2),
      (W x)^2 ∂flatLaw (j*3)) ≤ C^2 := by
    change (∫ x in realScaledCube (j*3) (flatCenter j c l) (l/2),
      (complexPart b (f (configEquiv j x)))^2 ∂flatLaw (j*3)) ≤ C^2
    rw [← cube_integral_flat j c hl (fun X => (complexPart b (f X))^2)]
    exact (complexPart_integral_le hm b).trans ((sq_le_sq₀ (norm_nonneg _) hC).mpr hval)
  have hg (k : Fin (j*3)) :
      (∫ x in realScaledCube (j*3) (flatCenter j c l) (l/2),
        (coordPartial W x k)^2 ∂flatLaw (j*3)) ≤ C^2 := by
    simp only [W, coordPartial_flat j f hf]
    rw [← cube_integral_flat j c hl
      (fun X => (complexPart b (derivative j f (finProdFinEquiv.symm k) X))^2)]
    exact (complexPart_integral_le (hd (finProdFinEquiv.symm k)) b).trans
      ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hder _))
  have hgi (k : Fin (j*3)) :
      IntegrableOn (fun x => (coordPartial W x k)^2)
        (realScaledCube (j*3) (flatCenter j c l) (l/2)) (flatLaw (j*3)) :=
    ((real_coordPartial_smooth W hW k).continuous.pow 2).continuousOn.integrableOn_compact
      (realScaledCube_isCompact _ _ _)
  change (∫ x in realScaledCube (j*3) (flatCenter j c l) (l/2),
    (W x)^2 ∂flatLaw (j*3)) +
    (∫ x in realScaledCube (j*3) (flatCenter j c l) (l/2),
      ∑ k, (coordPartial W x k)^2 ∂flatLaw (j*3)) ≤ _
  rw [integral_finsetSum _ (fun k _ => hgi k)]
  calc
    _ ≤ C^2 + ∑ _ : Fin (j*3), C^2 :=
      add_le_add hv (Finset.sum_le_sum (fun k _ => hg k))
    _ = _ := by simp; ring

theorem cube_smooth_subsequence {j : ℕ} [NeZero j] (c : Point) {l C : ℝ}
    (hl : 0 < l) (hC : 0 < C)
    (f : ℕ → Config j → ℂ) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hm : ∀ n, MemLp (f n) 2 (cubeLaw j c l))
    (hd : ∀ n p, MemLp (derivative j (f n) p) 2 (cubeLaw j c l))
    (hb : ∀ n,
      ‖((hm n).toLp (f n), fun p => (hd n p).toLp (derivative j (f n) p))‖ ≤ C) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      CauchySeq (fun n => (hm (ν n)).toLp (f (ν n))) := by
  let : NeZero (j*3) := ⟨Nat.mul_ne_zero (NeZero.ne j) (by decide)⟩
  let W : Bool → ℕ → (Fin (j*3) → ℝ) → ℝ :=
    fun b n x => complexPart b (f n (configEquiv j x))
  have hW (b : Bool) (n : ℕ) : ContDiff ℝ ∞ (W b n) :=
    (complexPart b).contDiff.comp ((hf n).comp (configEquiv j).contDiff)
  obtain ⟨ν, hν, ht⟩ := scaled_energy_subsequence W hW (flatCenter j c l)
    (r := l/2) (C := ((j*3 : ℕ)+1 : ℝ)*C^2) (by positivity) (by positivity)
    (fun b n => smooth_flat_energy_bound j c hl hC.le (f n) (hf n) (hm n) (hd n) (hb n) b)
  refine ⟨ν, hν, Metric.cauchySeq_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := ht false (ε^2/2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := ht true (ε^2/2) (by positivity)
  refine ⟨max N₀ N₁, fun i hi k hk => ?_⟩
  have h₀ := hN₀ i ((le_max_left _ _).trans hi) k ((le_max_left _ _).trans hk)
  have h₁ := hN₁ i ((le_max_right _ _).trans hi) k ((le_max_right _ _).trans hk)
  have he : ‖(hm (ν i)).toLp (f (ν i))-(hm (ν k)).toLp (f (ν k))‖^2 =
      (∫ x in realScaledCube (j*3) (flatCenter j c l) (l/2),
        (W false (ν i) x-W false (ν k) x)^2 ∂flatLaw (j*3)) +
      (∫ x in realScaledCube (j*3) (flatCenter j c l) (l/2),
        (W true (ν i) x-W true (ν k) x)^2 ∂flatLaw (j*3)) := by
    rw [toLp_sub_norm_sq]
    simp_rw [complex_norm_sq_parts, map_sub]
    rw [integral_add]
    · rw [cube_integral_flat j c hl, cube_integral_flat j c hl]
    · simpa only [Pi.sub_apply, map_sub] using
        complexPart_integrable_sq ((hm (ν i)).sub (hm (ν k))) false
    · simpa only [Pi.sub_apply, map_sub] using
        complexPart_integrable_sq ((hm (ν i)).sub (hm (ν k))) true
  rw [dist_eq_norm]
  have hs : ‖(hm (ν i)).toLp (f (ν i))-(hm (ν k)).toLp (f (ν k))‖^2 < ε^2 := by
    rw [he]
    linarith
  nlinarith [norm_nonneg ((hm (ν i)).toLp (f (ν i))-(hm (ν k)).toLp (f (ν k)))]

end SFLean.Full.W.THW002
