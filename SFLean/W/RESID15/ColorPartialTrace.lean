module

public import SFLean.W.RESID15.SectorVectors

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID15
open SFLean.Full.Entropy SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.AFD29

set_option maxHeartbeats 2000000 in
theorem color_partial_trace {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point} {m : Masks}
    {σ : State g J} {l : LocalizationData g J} (d : ColorCoordinates g J)
    (hm : masksValid g O m) (hσ : stateValid r univ σ)
    (hl : localizationRelation σ m l) (j : Fin (J+1)) (hj : 0 < l.weight j)
    (hρ : spectralStateValid (l.inside j)) (hτ : spectralStateValid (l.outside j))
    (hr : ColorJointKernelRepresents σ m d j (l.weight j)) :
    Marginal (Equiv.refl _) (d.joint j) (encodedInside d l j) ∧
      Marginal (Equiv.prodComm ℕ ℕ) (d.joint j) (encodedOutside d l j) := by
  have := THX002.configLaw_sigmaFinite g j.val
  have := THX002.configLaw_sigmaFinite g (J-j.val)
  have hweight : l.weight j = THW072.sectorWeight σ m j := hl.1 j
  have hw : 0 < THW072.sectorWeight σ m j := hweight ▸ hj
  let F : Config j.val × Config (J-j.val) → Config J :=
    fun Z => joinConfig (Nat.le_of_lt_succ j.isLt) Z.1 Z.2
  have hF : MeasurePreserving F ((configLaw g j.val).prod (configLaw g (J-j.val)))
      (configLaw g J) := THW008.joinConfig_measurePreserving g (Nat.le_of_lt_succ j.isLt)
  let f := sectorFamily σ m j hw F
  have hf := sectorFamily_stronglyMeasurable σ hm j hw F hF
  have hLp := sectorFamily_memLp σ hm j hw F hF
  have hs := sectorFamily_hasSum σ hσ hm j hw F hF
  have hcoef := coefficients_of_gram (configLaw g j.val) (configLaw g (J-j.val))
    (frame (d.insideImage j)) (frame (d.outsideImage j)) f hLp hs.summable
    (fun X Y => sectorKernel σ m j.val (F X) (F Y)) (l.weight j) hj
    (fun X Y => by
      simpa only [hweight, div_eq_mul_inv, mul_comm] using
        sectorFamily_kernel σ hσ j hw F X Y)
    (d.joint j) (Equiv.refl _) (fun a b => by
      simpa only [jointKernelIntegrand, productFrame, coordinateFrame, frame,
        colorConfigLaw, F, Equiv.refl_symm, Equiv.refl_apply] using (hr.2 a b).2)
  have hkin : ∀ᵐ X ∂configLaw g j.val, ∀ᵐ Y ∂configLaw g j.val,
      stateKernel (l.inside j) X Y =
        ∫ Z, ∑' n, f n (X,Z) * star (f n (Y,Z)) ∂configLaw g (J-j.val) := by
    filter_upwards [(hl.2 j hj).1] with X hX
    filter_upwards [hX] with Y hY
    rw [hY.2]
    simp_rw [show ∀ X Y, (∑' n, f n X * star (f n Y)) =
      sectorKernel σ m j.val (F X) (F Y) / (THW072.sectorWeight σ m j : ℂ) from
        sectorFamily_kernel σ hσ j hw F]
    rw [integral_div, hweight]
  have hin : Marginal (Equiv.refl _) (d.joint j) (encodedInside d l j) :=
    marginal_of_gram_coefficients (configLaw g (J-j.val)) (d.insideImage j)
      (d.outsideImage j) f hf hLp hs hρ hkin (d.joint j) (Equiv.refl _) hcoef
  let G : Config (J-j.val) × Config j.val → Config J := fun Z => F (Z.2,Z.1)
  have hG : MeasurePreserving G ((configLaw g (J-j.val)).prod (configLaw g j.val))
      (configLaw g J) := hF.comp Measure.measurePreserving_swap
  let f' := sectorFamily σ m j hw G
  have hf' := sectorFamily_stronglyMeasurable σ hm j hw G hG
  have hLp' := sectorFamily_memLp σ hm j hw G hG
  have hs' := sectorFamily_hasSum σ hσ hm j hw G hG
  have hrep : ∀ a b : ℕ × ℕ,
      inner ℂ (coordinateBasis _ ((Equiv.prodComm ℕ ℕ).symm a))
        (d.joint j (coordinateBasis _ ((Equiv.prodComm ℕ ℕ).symm b))) =
      (l.weight j : ℂ)⁻¹ *
        ∫ Z : (Config (J-j.val) × Config j.val) × (Config (J-j.val) × Config j.val),
          star (frame (d.outsideImage j) a.1 Z.1.1 * frame (d.insideImage j) a.2 Z.1.2) *
            sectorKernel σ m j.val (G Z.1) (G Z.2) *
              (frame (d.outsideImage j) b.1 Z.2.1 * frame (d.insideImage j) b.2 Z.2.2)
          ∂((configLaw g (J-j.val)).prod (configLaw g j.val)).prod
            ((configLaw g (J-j.val)).prod (configLaw g j.val)) := by
    intro a b
    have h := (hr.2 (a.2,a.1) (b.2,b.1)).2
    change _ = (l.weight j : ℂ)⁻¹ *
      ∫ Z, jointKernelIntegrand σ m d j (a.2,a.1) (b.2,b.1) Z
        ∂((configLaw g j.val).prod (configLaw g (J-j.val))).prod
          ((configLaw g j.val).prod (configLaw g (J-j.val))) at h
    rw [← integral_swap_pairs (configLaw g j.val) (configLaw g (J-j.val))
      _ (hr.2 (a.2,a.1) (b.2,b.1)).1] at h
    refine h.trans ?_
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun Z => by
      dsimp only [jointKernelIntegrand, productFrame, coordinateFrame, frame, G, F]
      simp only [star_mul]
      ring)
  have hcoef' := coefficients_of_gram (configLaw g (J-j.val)) (configLaw g j.val)
    (frame (d.outsideImage j)) (frame (d.insideImage j)) f' hLp' hs'.summable
    (fun X Y => sectorKernel σ m j.val (G X) (G Y)) (l.weight j) hj
    (fun X Y => by
      simpa only [hweight, div_eq_mul_inv, mul_comm] using
        sectorFamily_kernel σ hσ j hw G X Y)
    (d.joint j) (Equiv.prodComm ℕ ℕ) hrep
  have hkout : ∀ᵐ X ∂configLaw g (J-j.val), ∀ᵐ Y ∂configLaw g (J-j.val),
      stateKernel (l.outside j) X Y =
        ∫ Z, ∑' n, f' n (X,Z) * star (f' n (Y,Z)) ∂configLaw g j.val := by
    filter_upwards [(hl.2 j hj).2] with X hX
    filter_upwards [hX] with Y hY
    rw [hY.2]
    simp_rw [show ∀ X Y, (∑' n, f' n X * star (f' n Y)) =
      sectorKernel σ m j.val (G X) (G Y) / (THW072.sectorWeight σ m j : ℂ) from
        sectorFamily_kernel σ hσ j hw G]
    rw [integral_div, hweight]
  exact ⟨hin, marginal_of_gram_coefficients (configLaw g j.val) (d.outsideImage j)
    (d.insideImage j) f' hf' hLp' hs' hτ hkout (d.joint j) (Equiv.prodComm ℕ ℕ) hcoef'⟩

theorem ColorPartialTraceStatement_holds : SFLean.Full.Contrib.AFD29.ColorPartialTraceStatement := by
  intro q _ J O m σ l d hm hσ _ hl hv hd j hj
  have hvalid := hv.2.2 j hj
  have hρ : spectralStateValid (l.inside j) :=
    ⟨hvalid.1.1, hvalid.1.2.1, fun k hk => (hvalid.1.2.2.1 k hk).2, hvalid.1.2.2.2⟩
  have hτ : spectralStateValid (l.outside j) :=
    ⟨hvalid.2.2.2.1.1, hvalid.2.2.2.1.2.1,
      fun k hk => (hvalid.2.2.2.1.2.2.1 k hk).2, hvalid.2.2.2.1.2.2.2⟩
  exact color_partial_trace d hm hσ hl j hj hρ hτ (hd.2.2 j hj).2.2

end SFLean.Full.W.RESID15
