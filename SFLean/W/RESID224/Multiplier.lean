module

public import SFLean.W.RESID11.MaskBlocks
public import SFLean.W.AFD27.PureIMS

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID224

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.RESID11

theorem blockFactor_hasFDerivAt {n : ℕ} {f : Point → ℝ} {X : Config n}
    (hf : ∀ i, DifferentiableAt ℝ f (X i)) :
    HasFDerivAt (blockFactor f)
      (∑ i : Fin n, (∏ k ∈ Finset.univ.erase i, f (X k)) •
        (fderiv ℝ f (X i)).comp (ContinuousLinearMap.proj i)) X := by
  exact HasFDerivAt.finsetProd (fun i _ =>
    (hf i).hasFDerivAt.comp X
      (ContinuousLinearMap.proj i : Config n →L[ℝ] Point).hasFDerivAt)

theorem blockFactor_derivative {n : ℕ} {f : Point → ℝ} {X : Config n}
    (hf : ∀ i, DifferentiableAt ℝ f (X i)) (p : Direction n) :
    fderiv ℝ (blockFactor f) X (Pi.single p.1 (Pi.single p.2 1)) =
      (∏ k ∈ Finset.univ.erase p.1, f (X k)) *
        fderiv ℝ f (X p.1) (Pi.single p.2 1) := by
  rw [(blockFactor_hasFDerivAt hf).fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro i _ hi
    simp [hi.symm]
  · simp

theorem logShift_valid {g : Geometry} {n : ℕ} {B : Config n → ℝ}
    (hp : periodicReal g n B) (hs : symmetricReal n B)
    (hl : ∃ K : ℝ≥0, LipschitzWith K B) (hb : ∀ X, |B X| ≤ 1) :
    multiplierValid g n (fun X => Real.log (B X + 2)) := by
  refine ⟨?_, ?_, ?_, 2, ?_⟩
  · cases g with
    | container U => trivial
    | torus L =>
      intro z X
      have he := Complex.ofReal_injective (hp z X)
      simp only [he]
  · intro π X
    simp only [hs π X]
  · obtain ⟨K, hK⟩ := hl
    exact ⟨K, log_shift_lipschitz hK hb⟩
  · intro X
    have hlo : 1 ≤ B X + 2 := by have := (abs_le.mp (hb X)).1; linarith
    rw [abs_of_nonneg (Real.log_nonneg hlo)]
    have := Real.log_le_sub_one_of_pos (show 0 < B X + 2 by linarith)
    have := (abs_le.mp (hb X)).2
    linarith

theorem unitJet_exists {g : Geometry} {n : ℕ} {B : Config n → ℝ}
    (hp : periodicReal g n B) (hs : symmetricReal n B)
    (hl : ∃ K : ℝ≥0, LipschitzWith K B) (hb : ∀ X, |B X| ≤ 1) :
    ∃ A : Jet g n →L[ℂ] Jet g n,
      (∀ r O b (u : Jet g n), u ∈ formDomain g r n O b →
        A u ∈ formDomain g r n O b) ∧
      (∀ u, ∀ᵐ X ∂configLaw g n, (A u).1 X = (B X : ℂ) * u.1 X) ∧
      (∀ u p, ∀ᵐ X ∂configLaw g n, DifferentiableAt ℝ B X →
        (A u).2 p X = (B X : ℂ) * u.2 p X +
          (fderiv ℝ B X (Pi.single p.1 (Pi.single p.2 1)) : ℂ) * u.1 X) := by
  let G : Config n → ℝ := fun X => Real.log (B X + 2)
  have hG : multiplierValid g n G := logShift_valid hp hs hl hb
  let A : Jet g n →L[ℂ] Jet g n :=
    THW076.expOnJet hG - (2 : ℂ) • ContinuousLinearMap.id ℂ (Jet g n)
  have hpos (X : Config n) : 0 < B X + 2 := by
    have := (abs_le.mp (hb X)).1
    linarith
  refine ⟨A, ?_, ?_, ?_⟩
  · intro r O b u hu
    exact (THW019.formSubmodule g r n O b).sub_mem
      (ACAL40.expOnJet_mem_formDomain hG hu)
      ((THW019.formSubmodule g r n O b).smul_mem (2 : ℂ) hu)
  · intro u
    change ∀ᵐ X ∂configLaw g n,
      (THW076.expOnScalar hG u.1 - (2 : ℂ) • u.1) X = _
    filter_upwards [THW076.expOnScalar_coe hG u.1,
      Lp.coeFn_sub (THW076.expOnScalar hG u.1) ((2 : ℂ) • u.1),
      Lp.coeFn_smul (2 : ℂ) u.1] with X he hsub hsmul
    rw [hsub, Pi.sub_apply, he, hsmul]
    simp only [Pi.smul_apply, smul_eq_mul, G, Real.exp_log (hpos X), Complex.ofReal_add,
      Complex.ofReal_ofNat]
    ring
  · intro u p
    change ∀ᵐ X ∂configLaw g n, DifferentiableAt ℝ B X →
      ((THW076.expOnScalar hG (u.2 p) + THW076.expDerivativeScalar hG p u.1) -
        (2 : ℂ) • u.2 p) X = _
    filter_upwards [THW076.expOnScalar_coe hG (u.2 p),
      THW076.expDerivativeScalar_coe hG p u.1,
      Lp.coeFn_add (THW076.expOnScalar hG (u.2 p))
        (THW076.expDerivativeScalar hG p u.1),
      Lp.coeFn_sub (THW076.expOnScalar hG (u.2 p) +
        THW076.expDerivativeScalar hG p u.1) ((2 : ℂ) • u.2 p),
      Lp.coeFn_smul (2 : ℂ) (u.2 p)] with X he hd ha hsub hsmul
    intro hB
    have hder : Real.exp (G X) * fderiv ℝ G X (Pi.single p.1 (Pi.single p.2 1)) =
        fderiv ℝ B X (Pi.single p.1 (Pi.single p.2 1)) := by
      have hh := (hB.hasFDerivAt.add_const 2).log (ne_of_gt (hpos X))
      change HasFDerivAt G _ X at hh
      rw [hh.fderiv]
      simp only [G, Real.exp_log (hpos X), _root_.smul_apply,
        smul_eq_mul]
      field_simp [ne_of_gt (hpos X)]
    rw [hsub, Pi.sub_apply, ha, Pi.add_apply, he, hd, hsmul, hder]
    simp only [Pi.smul_apply, smul_eq_mul, G, Real.exp_log (hpos X),
      Complex.ofReal_add, Complex.ofReal_ofNat]
    ring

theorem outsideJet_exists {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (n : ℕ) :
    ∃ A : Jet g n →L[ℂ] Jet g n,
      (∀ r O' b (u : Jet g n), u ∈ formDomain g r n O' b →
        A u ∈ formDomain g r n O' b) ∧
      (∀ u, ∀ᵐ X ∂configLaw g n,
        (A u).1 X = (blockFactor m.outside X : ℂ) * u.1 X) ∧
      (∀ u p, ∀ᵐ X ∂configLaw g n,
        (A u).2 p X = (blockFactor m.outside X : ℂ) * u.2 p X +
          ((∏ k ∈ Finset.univ.erase p.1, m.outside (X k)) *
            fderiv ℝ m.outside (X p.1) (Pi.single p.2 1) : ℝ) * u.1 X) := by
  obtain ⟨L, _, ho⟩ := hm.1
  obtain ⟨A, hAd, hA, hD⟩ := unitJet_exists (blockFactor_periodic hm.2.2.1)
    (blockFactor_symmetric m.outside)
    (blockFactor_lipschitz ho (fun x => (masks_abs_bound hm x).2))
    (blockFactor_bound (fun x => (masks_abs_bound hm x).2))
  refine ⟨A, hAd, hA, ?_⟩
  intro u p
  filter_upwards [hD u p, AFD27.masks_config_ae_differentiable hm n] with X hX hd
  have hf := fun i => (hd i).2
  simpa only [blockFactor_derivative hf p] using
    hX (blockFactor_hasFDerivAt hf).differentiableAt

end SFLean.Full.W.RESID224
