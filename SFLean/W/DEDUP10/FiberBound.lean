module

public import SFLean.W.DEDUP10.Fourier

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

namespace SFLean.Full.W.DEDUP10
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.ARM22

theorem normalizedOrbital_sq_bound {n : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) (hb : w.bound ≤ 2/size g) (_hV : 0 < size g)
    (X : Config n) (y : Point) :
    normalizedOrbital g r w X y ^ 2 ≤ 8/size g := by
  calc
    _ ≤ 4 * w.value y ^ 2 := THW036.normalizedOrbital_sq_le g r w X y
    _ ≤ 4 * w.bound := mul_le_mul_of_nonneg_left (hw.2.2.2.2.2.1 y) (by norm_num)
    _ ≤ 4 * (2/size g) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

theorem normalizedOrbital_zero_outside {n : ℕ} (U : Set Point) (r : ℝ)
    (w : Orbital) (hw : orbitalValid (.container U) w) (c : Point) (l : ℝ)
    (hU : U ⊆ cube c l) (X : Config n) (y : Point) (hy : y ∉ cube c l) :
    normalizedOrbital (.container U) r w X y = 0 := by
  have hwy : w.value y = 0 := by
    by_contra hne
    exact hy (hU (hw.2.1.2 ((subset_tsupport w.value) hne)))
  simp only [normalizedOrbital, rawOrbital, hwy, zero_mul, zero_div]

theorem orbital_synthesis_bound {n : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) (hb : w.bound ≤ 2/size g) (hV : 0 < size g)
    (l : ℝ) (hbox : SFLean.Full.Contrib.DEDUP.FourierBox g l)
    (s : Finset Point) (hs : SFLean.Full.Contrib.DEDUP.LatticeAt l s)
    (z : Point → ℂ) (X : Config n)
    (hi : Integrable (fun y => ‖(normalizedOrbital g r w X y : ℂ) *
      ∑ k ∈ s, z k * phase k y‖^2) (pointLaw g)) :
    (∫ y, ‖(normalizedOrbital g r w X y : ℂ) *
      ∑ k ∈ s, z k * phase k y‖^2 ∂pointLaw g) ≤
      (8*l^3/size g) * ∑ k ∈ s, ‖z k‖^2 := by
  classical
  let S (y : Point) := ∑ k ∈ s, z k * phase k y
  have ha (y : Point) := normalizedOrbital_sq_bound g r w hw hb hV X y
  have hpoint (y : Point) :
      ‖(normalizedOrbital g r w X y : ℂ) * S y‖^2 ≤ (8/size g) * ‖S y‖^2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (ha y) (sq_nonneg _)
  cases g with
  | torus L =>
    have he : l = L.val := hbox.2
    subst l
    have hS : MemLp S 2 (pointLaw (.torus L)) :=
      memLp_finsetSum s (fun k _ => (phase_memLp L k).const_mul (z k))
    calc
      _ ≤ ∫ y, (8/size (.torus L)) * ‖S y‖^2 ∂pointLaw (.torus L) :=
        integral_mono hi
          ((hS.integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _) hpoint
      _ = _ := by
        rw [integral_const_mul, phase_synthesis_integral L s (fun k hk => (hs k hk).2)]
        ring
  | container U =>
    obtain ⟨c, hU⟩ := hbox.2
    have hzero (y : Point) (hy : y ∉ cube c l) :
        ‖(normalizedOrbital (.container U) r w X y : ℂ) * S y‖^2 = 0 := by
      rw [normalizedOrbital_zero_outside U r w hw c l hU X y hy]
      simp
    calc
      _ = ∫ y in cube c l,
          ‖(normalizedOrbital (.container U) r w X y : ℂ) * S y‖^2 ∂euclideanLaw :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
      _ ≤ ∫ y in cube c l, (8/size (.container U)) * ‖S y‖^2 ∂euclideanLaw :=
        integral_mono hi.restrict ((cube_synthesis_integrable c l s z).const_mul _) hpoint
      _ = _ := by
        rw [integral_const_mul, cube_synthesis_integral l hbox.1 c s
          (fun k hk => (hs k hk).2)]
        ring

end SFLean.Full.W.DEDUP10
