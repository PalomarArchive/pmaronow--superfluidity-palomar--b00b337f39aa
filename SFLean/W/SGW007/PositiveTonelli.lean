module

public import SFLean.Full.Surgery.FubiniNodes
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Full.W.SGW007

open SFLean.SkeletonB SFLean.Full.Surgery

variable (S : SurgeryModel)

/-- Reconstruct the state law after exchanging the two independent skeletons
with the conditional state integral. -/
theorem lintegral_fullLaw (hm : S.MatchingLaws)
    (hp : IsProbabilityMeasure S.skelLaw)
    (f : (S.Skel × S.Skel) × S.X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (z.1.2, z.2) ∂fullLaw S) =
      ∫⁻ x, ∫⁻ Γ, f (Γ, x) ∂S.skelLaw.prod S.skelLaw ∂S.μ := by
  rcases hm with ⟨_, _, _, _, _, hν, _, _, hmap, hκ, hdis, _⟩
  have := hp
  have := hν
  have := hκ
  have hcomp : S.cond ∘ₘ S.ν = S.μ := by
    rw [← hmap]
    exact hdis.2
  have hfull : Measurable
      (fun z : (S.Exp × (S.Skel × S.Skel)) × S.X => f (z.1.2, z.2)) :=
    hf.comp (measurable_fst.snd.prodMk measurable_snd)
  have hinner : Measurable
      (fun z : S.Exp × (S.Skel × S.Skel) =>
        ∫⁻ x, f (z.2, x) ∂S.cond z.1) := by
    exact hfull.lintegral_kernel_prod_right
      (κ := S.cond.comap Prod.fst measurable_fst)
  rw [fullLaw, Measure.lintegral_compProd hfull]
  change (∫⁻ z : S.Exp × (S.Skel × S.Skel), ∫⁻ x, f (z.2, x) ∂S.cond z.1
    ∂S.ν.prod (S.skelLaw.prod S.skelLaw)) = _
  rw [lintegral_prod _ hinner.aemeasurable]
  calc
    _ = ∫⁻ e, ∫⁻ x, ∫⁻ Γ, f (Γ, x) ∂S.skelLaw.prod S.skelLaw
        ∂S.cond e ∂S.ν := by
      apply lintegral_congr
      intro e
      exact lintegral_lintegral_swap (μ := S.skelLaw.prod S.skelLaw)
        (ν := S.cond e) (f := fun Γ x => f (Γ, x)) hf.aemeasurable
    _ = ∫⁻ x, ∫⁻ Γ, f (Γ, x) ∂S.skelLaw.prod S.skelLaw ∂S.μ := by
      rw [← hcomp]
      exact (Measure.lintegral_bind S.cond.aemeasurable
        (hf.lintegral_prod_left' (μ := S.skelLaw.prod S.skelLaw)).aemeasurable).symm

/-- Independence factors the positive product, and the skeleton probability
law makes the integral of each added constant equal to one. -/
theorem skeleton_positive_average (hp : IsProbabilityMeasure S.skelLaw)
    (a b : ℕ) (ha : Measurable (Function.uncurry (S.likelihood a)))
    (hb : Measurable (Function.uncurry (S.likelihood b))) (x : S.X) :
    (∫⁻ z : S.Skel × S.Skel,
      (S.likelihood a z.1 x + 1) * (S.likelihood b z.2 x + 1)
      ∂S.skelLaw.prod S.skelLaw) =
        (S.groupDensity a x + 1) * (S.groupDensity b x + 1) := by
  have := hp
  have hax : Measurable (fun Γ => S.likelihood a Γ x) := ha.of_uncurry_right
  have hbx : Measurable (fun Γ => S.likelihood b Γ x) := hb.of_uncurry_right
  rw [lintegral_prod_mul (f := fun Γ => S.likelihood a Γ x + 1)
    (g := fun Γ => S.likelihood b Γ x + 1)
    (hax.add measurable_const).aemeasurable (hbx.add measurable_const).aemeasurable]
  simp only [lintegral_add_left hax, lintegral_add_left hbx, lintegral_one,
    measure_univ, SurgeryModel.groupDensity]

/-- The exact positive majorant identity of Theorem 7.14, Step 8. -/
theorem PositiveTonelliStatement_holds : SFLean.Full.Surgery.PositiveTonelliStatement S := by
  intro hm hp a b ha hb
  let f : (S.Skel × S.Skel) × S.X → ℝ≥0∞ := fun z =>
    (S.likelihood a z.1.1 z.2 + 1) * (S.likelihood b z.1.2 z.2 + 1)
  have hf : Measurable f :=
    ((ha.comp (measurable_fst.fst.prodMk measurable_snd)).add measurable_const).mul
      ((hb.comp (measurable_fst.snd.prodMk measurable_snd)).add measurable_const)
  change (∫⁻ z, f (z.1.2, z.2) ∂fullLaw S) = _
  rw [lintegral_fullLaw S hm hp f hf]
  apply lintegral_congr
  intro x
  exact skeleton_positive_average S hp a b ha hb x

end SFLean.Full.W.SGW007
