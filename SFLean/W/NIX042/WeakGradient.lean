module

public import SFLean.Full.Normal.WeakNodes
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ComplexConjugate

namespace SFLean.Full.W.NIX042

open SFLean.Full.Operators SFLean.Full.Normal

theorem circleLaw_eq (L : Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  change (Measure.map (fun x : ℝ => (x : AddCircle L.val))
    ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val))) = _
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq (n : ℕ) (L : Length) :
    torusLaw n L = (MeasureSpace.volume : Measure (Configuration n L)) := by
  simp only [torusLaw, circleLaw_eq]
  rfl

theorem eq_zero_of_smooth_pairings (n : ℕ) (L : Length)
    (μ : Measure (Configuration n L))
    (hμ : μ = (MeasureSpace.volume : Measure (Configuration n L)))
    (u : Lp ℂ 2 μ)
    (h : ∀ φ : OAI.HardSphere.smoothAlgebra n L,
      (∫ Z, u Z * conj (φ.val Z) ∂μ) = 0) : u = 0 := by
  subst μ
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine (OAI.HardSphere.smoothAlgebra_toLp_dense n L).induction_on
    (p := fun w => inner ℂ w u = 0) u
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
  intro φ
  rw [L2.inner_def]
  calc
    (∫ Z, inner ℂ ((ContinuousMap.toLp 2
        (MeasureSpace.volume : Measure (Configuration n L)) ℂ φ.val) Z) (u Z)
        ∂(MeasureSpace.volume : Measure (Configuration n L))) =
        ∫ Z, u Z * conj (φ.val Z)
          ∂(MeasureSpace.volume : Measure (Configuration n L)) := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
        (MeasureSpace.volume : Measure (Configuration n L)) φ.val] with Z hZ
      rw [hZ, RCLike.inner_apply]
    _ = 0 := h φ

theorem WeakGradientUniqueStatement_holds : WeakGradientUniqueStatement := by
  intro n L f g h hg hh
  funext p
  apply sub_eq_zero.mp
  apply eq_zero_of_smooth_pairings n L (torusLaw n L) (torusLaw_eq n L)
  intro φ
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y => conj (φ.val (project n L Y))) :=
    Complex.conjCLE.contDiff.comp φ.property
  have hgφ := hg.2 (fun Z => conj (φ.val Z)) hs p
  have hhφ := hh.2 (fun Z => conj (φ.val Z)) hs p
  calc
    (∫ Z, (g p - h p) Z * conj (φ.val Z) ∂torusLaw n L) =
        ∫ Z, (g p Z * conj (φ.val Z) - h p Z * conj (φ.val Z))
          ∂torusLaw n L := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (g p) (h p)] with Z hZ
      simpa only [hZ, Pi.sub_apply] using sub_mul (g p Z) (h p Z) (conj (φ.val Z))
    _ = (∫ Z, g p Z * conj (φ.val Z) ∂torusLaw n L) -
        (∫ Z, h p Z * conj (φ.val Z) ∂torusLaw n L) :=
      integral_sub hgφ.2.1 hhφ.2.1
    _ = 0 := by linear_combination hgφ.2.2 - hhφ.2.2

theorem torusDerivative_conj {n : ℕ} {L : Length} {τ : Configuration n L → ℂ}
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y => τ (project n L Y))) (p : Direction n) :
    torusDerivative n L (fun Z => conj (τ Z)) p =
      fun Z => conj (torusDerivative n L τ p Z) :=
  OAI.HardSphere.coordDerivative_conj (hτ.differentiable (by simp)) p

theorem hasWeakGradient_conj {n : ℕ} {L : Length} {f : Configuration n L → ℂ}
    {g : Direction n → TorusL2 n L} (hg : HasWeakGradient n L f g) :
    HasWeakGradient n L (fun Z => conj (f Z)) (fun p => star (g p)) := by
  refine ⟨?_, ?_⟩
  · exact hg.1.star
  intro τ hτ p
  have hc := hg.2 (fun Z => conj (τ Z)) (Complex.conjCLE.contDiff.comp hτ) p
  have hd := torusDerivative_conj hτ p
  have hl : (fun Z => conj (f Z * torusDerivative n L (fun Z => conj (τ Z)) p Z)) =
      (fun Z => conj (f Z) * torusDerivative n L τ p Z) := by
    funext Z
    simp only [hd, map_mul, starRingEnd_self_apply]
  have hr : (fun Z => star (g p) Z * τ Z) =ᵐ[torusLaw n L]
      (fun Z => conj (g p Z * conj (τ Z))) := by
    filter_upwards [Lp.coeFn_star (g p)] with Z hZ
    simp only [hZ, Pi.star_apply, Complex.star_def, map_mul, starRingEnd_self_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hl]
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hc.1
  · exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp hc.2.1).congr hr.symm
  calc
    (∫ Z, conj (f Z) * torusDerivative n L τ p Z ∂torusLaw n L) =
        conj (∫ Z, f Z * torusDerivative n L (fun Z => conj (τ Z)) p Z
          ∂torusLaw n L) := by
      rw [← hl, integral_conj]
    _ = -(∫ Z, conj (g p Z * conj (τ Z)) ∂torusLaw n L) := by
      rw [hc.2.2, map_neg, integral_conj]
    _ = -(∫ Z, star (g p) Z * τ Z ∂torusLaw n L) := by
      rw [integral_congr_ae hr]

theorem RealWeakGradientStatement_holds : RealWeakGradientStatement := by
  intro n L f g hg hf
  have hreal : (fun Z => conj (f Z)) = f := by
    funext Z
    exact Complex.conj_eq_iff_im.mpr (hf Z)
  have hc := hasWeakGradient_conj hg
  rw [hreal] at hc
  have heq := WeakGradientUniqueStatement_holds n L f g (fun p => star (g p)) hg hc
  rw [ae_all_iff]
  intro p
  filter_upwards [Lp.coeFn_star (g p)] with Z hZ
  have hz : conj (g p Z) = g p Z := by
    calc
      conj (g p Z) = star (g p) Z := by
        simpa only [Pi.star_apply, Complex.star_def] using hZ.symm
      _ = g p Z := congrArg (fun u : TorusL2 n L => u Z) (congrFun heq p).symm
  exact Complex.conj_eq_iff_im.mp hz

end SFLean.Full.W.NIX042
