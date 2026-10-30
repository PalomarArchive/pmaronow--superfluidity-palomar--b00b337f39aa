module

public import SFLean.W.CFD31.Products
public import SFLean.W.CFD31.Kernel
public import SFLean.W.RESID10.MaskSlicing
public import SFLean.W.AFD27.PureIMS

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD31
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16 SFLean.Full.W.THW071

theorem colorDerivative_append_left {i k : ℕ} (m : Masks)
    (X : Config i) (Z : Config k) (a : Fin i) (c : Fin 3) :
    AFD27.colorDerivative m (firstLabels (i+k) i) (Fin.castAdd k a,c) (Fin.append X Z) =
      oneColorProduct m.outside Z * (∏ t ∈ Finset.univ.erase a, m.inside (X t)) *
        fderiv ℝ m.inside (X a) (Pi.single c 1) := by
  have hl (t : Fin i) :
      AFD27.choice m (decide (Fin.castAdd k t ∈ firstLabels (i+k) i))
        (Fin.append X Z (Fin.castAdd k t)) = m.inside (X t) := by
    simp [AFD27.choice, firstLabels]
  have hr (t : Fin k) :
      AFD27.choice m (decide (Fin.natAdd i t ∈ firstLabels (i+k) i))
        (Fin.append X Z (Fin.natAdd i t)) = m.outside (Z t) := by
    simp [AFD27.choice, firstLabels, Nat.not_lt_of_ge (Nat.le_add_right i t.val)]
  rw [AFD27.colorDerivative, prod_erase_append_left]
  simp_rw [hl, hr]
  simp only [firstLabels, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.coe_castAdd, a.isLt, decide_true, AFD27.choiceDerivative, ↓reduceIte,
    Fin.append_left]
  dsimp only [oneColorProduct]
  ring

theorem left_mask_slice_eq {g : Geometry} {i k : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (u : Jet g (i+k))
    (hG : multiplierValid g i (oneColorProduct m.inside)) :
    ∀ᵐ Z ∂configLaw g k,
      coordinateJetSlice (fun W : Config i × Config k => Fin.append W.1 W.2)
        (Fin.castAdd k) (AFD27.colorJet hm (firstLabels (i+k) i) u) Z =
          (oneColorProduct m.outside Z : ℂ) •
            realOnJet hG (THW008.jetSlice g i k u Z) := by
  let := THW008.configLaw_sigmaFinite g i
  let := THW008.configLaw_sigmaFinite g k
  let F : Config i × Config k → Config (i+k) := fun W => Fin.append W.1 W.2
  have hF := THW008.append_measurePreserving g i k
  have pull (P : Config (i+k) → Prop) (h : ∀ᵐ Y ∂configLaw g (i+k), P Y) :
      ∀ᵐ Z ∂configLaw g k, ∀ᵐ X ∂configLaw g i, P (Fin.append X Z) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (hF.quasiMeasurePreserving.ae h))
  let v := AFD27.colorJet hm (firstLabels (i+k) i) u
  have hsv := coordinateSlice_coe hF v.1
  have hsu := coordinateSlice_coe hF u.1
  have hgv := ae_all_iff.mpr fun p : Direction i =>
    coordinateSlice_coe hF (v.2 (Fin.castAdd k p.1,p.2))
  have hgu := ae_all_iff.mpr fun p : Direction i =>
    coordinateSlice_coe hF (u.2 (Fin.castAdd k p.1,p.2))
  have hmv := pull _ (colorMultiplier_coe hm (firstLabels (i+k) i) u.1)
  have hdv := ae_all_iff.mpr fun p : Direction i => pull _
    (AFD27.colorJet_snd_coe hm (firstLabels (i+k) i) u (Fin.castAdd k p.1,p.2))
  filter_upwards [hsv, hsu, hgv, hgu, hmv, hdv] with Z hsv hsu hgv hgu hmv hdv
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [hsv, hsu, hmv,
      realOnJet_fst_coe hG (THW008.jetSlice g i k u Z),
      Lp.coeFn_smul (oneColorProduct m.outside Z : ℂ)
        (realOnJet hG (THW008.jetSlice g i k u Z)).1] with X h1 h2 h3 h4 h5
    change coordinateSlice F v.1 Z X =
      ((oneColorProduct m.outside Z : ℂ) •
        (realOnJet hG (THW008.jetSlice g i k u Z)).1) X
    change (THW008.jetSlice g i k u Z).1 X = u.1 (Fin.append X Z) at h2
    change v.1 (Fin.append X Z) =
      (colorFactor m (firstLabels (i+k) i) (Fin.append X Z) : ℂ) *
        u.1 (Fin.append X Z) at h3
    rw [h1, h3, h5, Pi.smul_apply, smul_eq_mul, h4, h2,
      colorFactor_firstLabels, RESID10.sectorFactor_append]
    simp only [Complex.ofReal_mul, oneColorProduct]
    ring
  · funext p
    apply Lp.ext
    filter_upwards [hgv p, hgu p, hsu, hdv p,
      AFD27.masks_config_ae_differentiable hm i,
      realOnJet_snd_coe hG (THW008.jetSlice g i k u Z) p,
      Lp.coeFn_smul (oneColorProduct m.outside Z : ℂ)
        ((realOnJet hG (THW008.jetSlice g i k u Z)).2 p)]
      with X h1 h2 h3 h4 hdiff h5 h6
    change coordinateSlice F (v.2 (Fin.castAdd k p.1,p.2)) Z X =
      ((oneColorProduct m.outside Z : ℂ) •
        (realOnJet hG (THW008.jetSlice g i k u Z)).2 p) X
    change (THW008.jetSlice g i k u Z).2 p X =
      u.2 (Fin.castAdd k p.1,p.2) (Fin.append X Z) at h2
    change (THW008.jetSlice g i k u Z).1 X = u.1 (Fin.append X Z) at h3
    rw [h1, h4, h6, Pi.smul_apply, smul_eq_mul, h5, h2, h3,
      colorFactor_firstLabels, RESID10.sectorFactor_append,
      colorDerivative_append_left,
      oneColorProduct_derivative (fun a => (hdiff a).1)]
    simp only [Complex.ofReal_mul, oneColorProduct]
    ring

theorem left_mask_slice_mem_formDomain {g : Geometry} {r : ℝ} {i k : ℕ}
    {O : Set Point} {m : Masks} (hm : masksValid g O m) {u : Jet g (i+k)}
    (hu : u ∈ formDomain g r (i+k) univ true) :
    ∀ᵐ Z ∂configLaw g k,
      coordinateJetSlice (fun W : Config i × Config k => Fin.append W.1 W.2)
        (Fin.castAdd k) (AFD27.colorJet hm (firstLabels (i+k) i) u) Z ∈
          formDomain g r i univ true := by
  obtain ⟨L, hi, _⟩ := hm.1
  have hb (x : Point) : |m.inside x| ≤ 1 :=
    AFD27.choice_abs_le_one hm true x
  have hG := oneColorProduct_valid g hi hb hm.2.1 i
  filter_upwards [left_mask_slice_eq hm u hG,
    THW008.jetSlice_mem_formDomain_ae hu] with Z he hZ
  rw [he]
  exact (THW019.formSubmodule g r i univ true).smul_mem _
    (realOnJet_mem_formDomain hG hZ)

theorem left_mask_slice_mem_formDomain_cast {g : Geometry} {r : ℝ} {i k J : ℕ}
    (h : i+k = J) {O : Set Point} {m : Masks} (hm : masksValid g O m)
    {u : Jet g J} (hu : u ∈ formDomain g r J univ true) :
    ∀ᵐ Z ∂configLaw g k,
      coordinateJetSlice
        (fun W : Config i × Config k => Fin.append W.1 W.2 ∘ Fin.cast h.symm)
        (fun a => Fin.cast h (Fin.castAdd k a))
          (AFD27.colorJet hm (firstLabels J i) u) Z ∈ formDomain g r i univ true := by
  subst J
  exact left_mask_slice_mem_formDomain hm hu

end SFLean.Full.W.CFD31
