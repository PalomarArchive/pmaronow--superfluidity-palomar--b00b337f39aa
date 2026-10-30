module

public import SFLean.W.SGW013.FiniteAverage

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW013
open SFLean.SkeletonB SFLean.Full.Surgery

/-- The frozen group expansion node, with L² and absolute product integrability. -/
theorem GroupExpansionStatement_holds (S : SurgeryModel) :
    GroupExpansionStatement S := by
  intro hJoint hStep7 r K p px lam εmax crec hsign hInput
  have h7 := hStep7 r K p px lam εmax crec hsign hInput
  rcases hInput with ⟨hMatching,hAnalytic,hH4,hH4plus,hH5,hGood,hConstr,hNum⟩
  rcases hH5 with ⟨hB,hcell,hDiscrete,hskel,hκ,hp0,hpenv,hR,hRc,hroute,
    hcells,hbad,hvuln,h5a,h5c,h5d⟩
  obtain ⟨hQmark,hgroup,hmDensity⟩ :=
    hJoint hMatching hGood hConstr hroute hskel
  rcases hMatching with ⟨hMF,hCell,hE,hX,hP,hν,hμ,hexp,hmap,hcond,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  have := hμ
  have := hskel
  have := hQmark
  have hm0 : S.m ≠ 0 := by omega
  have hnorm : (S.m : ℝ≥0∞)⁻¹ * ((Finset.Icc 1 S.m).card : ℝ≥0∞) = 1 := by
    simpa [Nat.card_Icc] using
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm0) (by simp : (S.m : ℝ≥0∞) ≠ ⊤)
  have hnormR : (S.m : ℝ)⁻¹ * ((Finset.Icc 1 S.m).card : ℝ) = 1 := by
    simp [Nat.card_Icc, hm0]
  have hsub (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m) (x : S.X) :
      S.qGroup a x Set.univ ≤ 1 := by
    rw [SurgeryModel.qGroup, SFLean.Variance.completion_glue_mixture_apply
      S.skelLaw (S.accepted a) x Set.univ MeasurableSet.univ]
    calc
      _ ≤ ∫⁻ _ : S.Skel, (1 : ℝ≥0∞) ∂S.skelLaw :=
        lintegral_mono fun Γ => (hConstr.1 a ha).1 (Γ,x)
      _ = 1 := by simp
  have haverage (x : S.X) (A : Set S.X) :
      S.Q x A = (S.m : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.Icc 1 S.m, S.QGroup a x A :=
    completion_average_apply (Finset.Icc 1 S.m) (S.m : ℝ≥0∞)⁻¹ hnorm
      S.qGroup S.averageAccepted hsub hConstr.2.1 x A
  have hmeas (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m) :
      Measurable (S.groupDensity a) := (hgroup a ha).2.2.2.1
  have hdensity : S.μ.bind S.Q = S.μ.withDensity S.density :=
    density_average S.μ (Finset.Icc 1 S.m) (S.m : ℝ≥0∞)⁻¹ S.Q S.QGroup
      S.groupDensity hmeas (fun a ha => (h7 a ha).1) haverage
  have hfin : ∀ᵐ x ∂S.μ, ∀ a ∈ Finset.Icc 1 S.m, S.groupDensity a x ≠ ⊤ :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun ha => (h7 a ha).2.2.2.1
  have havgReal : (fun x => (S.density x).toReal) =ᵐ[S.μ]
      (fun x => (S.m : ℝ)⁻¹ * ∑ a ∈ Finset.Icc 1 S.m, (S.groupDensity a x).toReal) := by
    filter_upwards [hfin] with x hx
    rw [SurgeryModel.density, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_sum (fun a ha => hx a ha)]
  have hsumLp : MemLp
      (fun x => ∑ a ∈ Finset.Icc 1 S.m, (S.groupDensity a x).toReal) 2 S.μ :=
    memLp_finsetSum _ (fun a ha => (h7 a ha).2.2.1)
  have hLp : MemLp (fun x => (S.density x).toReal) 2 S.μ :=
    (hsumLp.const_mul (S.m : ℝ)⁻¹).ae_eq havgReal.symm
  have hapi := SFLean.Variance.chi_square_api_final.2.2
    (S.μ.bind S.Q) S.μ S.density hmDensity hdensity
  have hchi : SFLean.Variance.chiSq (S.μ.bind S.Q) S.μ < ∞ := hapi.2.1.mpr hLp
  have hcenter (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m) :
      MemLp (fun x => (S.groupDensity a x).toReal - 1) 2 S.μ :=
    ((h7 a ha).2.2.1).sub (memLp_const (1 : ℝ))
  have hcross (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m)
      (b : ℕ) (hb : b ∈ Finset.Icc 1 S.m) :
      Integrable (CrossProduct S a b) S.μ :=
    (hcenter a ha).integrable_mul (hcenter b hb)
  refine ⟨hdensity,hLp,hchi,hcross,?_⟩
  rw [(hapi.2.2.2 hchi).2]
  calc
    _ = ∫ x, (S.m : ℝ)⁻¹ ^ 2 *
        ∑ a ∈ Finset.Icc 1 S.m, ∑ b ∈ Finset.Icc 1 S.m, CrossProduct S a b x ∂S.μ := by
      apply integral_congr_ae
      filter_upwards [havgReal] with x hx
      rw [hx]
      exact centered_average_square (Finset.Icc 1 S.m) (S.m : ℝ)⁻¹ hnormR
        (fun a => (S.groupDensity a x).toReal)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum (Finset.Icc 1 S.m)
        (fun a ha => integrable_finsetSum (Finset.Icc 1 S.m) (fun b hb => hcross a ha b hb))]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      exact integral_finsetSum (Finset.Icc 1 S.m) (fun b hb => hcross a ha b hb)

end SFLean.Full.W.SGW013
