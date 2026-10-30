module

public import SFLean.Full.Surgery.FubiniNodes
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Independent skeleton averaging for the signed product in surgery Step 8. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Full.W.SGW009

/-- Removing the exposed coordinate leaves the independent parameter and state laws. -/
lemma independent_projection {E G X : Type*}
    [MeasurableSpace E] [MeasurableSpace G] [MeasurableSpace X]
    (ν : Measure E) (p : Measure G) [IsFiniteMeasure ν] [IsFiniteMeasure p]
    (κ : Kernel E X) [IsMarkovKernel κ] :
    ((ν.prod p) ⊗ₘ κ.comap Prod.fst measurable_fst).map
      (fun z : (E × G) × X => (z.1.2, z.2)) = p.prod (κ ∘ₘ ν) := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply (measurable_fst.snd.prodMk measurable_snd) (hs.prod ht)]
  have hpre : (fun z : (E × G) × X => (z.1.2, z.2)) ⁻¹' (s ×ˢ t) =
      (Set.univ ×ˢ s) ×ˢ t := by
    ext z
    simp
  rw [hpre, Measure.compProd_apply_prod (MeasurableSet.univ.prod hs) ht]
  change (∫⁻ z in Set.univ ×ˢ s, κ z.1 t ∂ν.prod p) = _
  rw [setLIntegral_prod (fun z : E × G => κ z.1 t)
    ((κ.measurable_coe ht).comp measurable_fst).aemeasurable]
  simp only [Measure.restrict_univ, lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ (κ.measurable_coe ht)]
  rw [Measure.bind_apply ht κ.aemeasurable, mul_comm]

open SFLean.SkeletonB SFLean.Full.Surgery

/-- The full-law signed integral is the product of the two centered averages. -/
theorem SignedAverageStatement_holds (S : SurgeryModel) :
    SFLean.Full.Surgery.SignedAverageStatement S := by
  intro hm hp havg a b hma hmb hfa hfb hi
  have ha := havg hm hp a hma hfa
  have hb := havg hm hp b hmb hfb
  rcases hm with ⟨_, _, _, _, _, hν, _, _, hpush, hκ, hdis, _⟩
  let : IsProbabilityMeasure S.ν := hν
  let : IsProbabilityMeasure S.skelLaw := hp
  let : IsMarkovKernel S.cond := hκ
  have hrec : S.cond ∘ₘ S.ν = S.μ := by
    have h := hdis.2
    rwa [hpush] at h
  let π : ((S.Exp × (S.Skel × S.Skel)) × S.X) → (S.Skel × S.Skel) × S.X :=
    fun z => (z.1.2, z.2)
  have hπ : Measurable π := measurable_fst.snd.prodMk measurable_snd
  have hmap : (fullLaw S).map π = (S.skelLaw.prod S.skelLaw).prod S.μ := by
    simpa only [fullLaw, π, hrec] using
      independent_projection S.ν (S.skelLaw.prod S.skelLaw) S.cond
  let f : (S.Skel × S.Skel) × S.X → ℝ :=
    fun z => FiberCrossProduct S a b z.1 z.2
  have hm1 : Measurable (fun z : (S.Skel × S.Skel) × S.X =>
      S.likelihood a z.1.1 z.2) :=
    hma.comp (measurable_fst.fst.prodMk measurable_snd)
  have hm2 : Measurable (fun z : (S.Skel × S.Skel) × S.X =>
      S.likelihood b z.1.2 z.2) :=
    hmb.comp (measurable_fst.snd.prodMk measurable_snd)
  have hfm : Measurable f :=
    (hm1.ennreal_toReal.sub measurable_const).mul (hm2.ennreal_toReal.sub measurable_const)
  have hif : Integrable f ((S.skelLaw.prod S.skelLaw).prod S.μ) := by
    rw [← hmap]
    exact (integrable_map_measure hfm.aestronglyMeasurable hπ.aemeasurable).2 hi
  have hid : (fun x => ∫ ΓΓ', f (ΓΓ', x) ∂S.skelLaw.prod S.skelLaw)
      =ᵐ[S.μ] CrossProduct S a b := by
    filter_upwards [ha, hb] with x hax hbx
    change (∫ ΓΓ', ((S.likelihood a ΓΓ'.1 x).toReal - 1) *
      ((S.likelihood b ΓΓ'.2 x).toReal - 1) ∂S.skelLaw.prod S.skelLaw) = _
    rw [integral_prod_mul (fun Γ => (S.likelihood a Γ x).toReal - 1)
      (fun Γ => (S.likelihood b Γ x).toReal - 1), hax.2, hbx.2]
    rfl
  refine ⟨hif.integral_prod_right.congr hid, ?_⟩
  calc
    (∫ x, CrossProduct S a b x ∂S.μ) =
        ∫ x, ∫ ΓΓ', f (ΓΓ', x) ∂S.skelLaw.prod S.skelLaw ∂S.μ :=
      integral_congr_ae hid.symm
    _ = ∫ z, f z ∂(S.skelLaw.prod S.skelLaw).prod S.μ :=
      (integral_prod_symm f hif).symm
    _ = ∫ z, f z ∂(fullLaw S).map π := by rw [hmap]
    _ = ∫ z, fullCentered S a b z ∂fullLaw S :=
      integral_map hπ.aemeasurable hfm.aestronglyMeasurable

end SFLean.Full.W.SGW009
