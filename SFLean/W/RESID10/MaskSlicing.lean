module

public import SFLean.Full.Contrib.RESID10.MaskMultiplier
public import SFLean.Full.Contrib.RESID10.MaskedSlices
public import SFLean.W.THX006.Ensemble
public import SFLean.W.THW020.Hilbert
public import SFLean.W.THW071.ColorFactors

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID10

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW008 SFLean.Full.W.THW071

theorem sectorFactor_append (m : Masks) {i k : ℕ} (X : Config i) (Z : Config k) :
    sectorFactor m i (Fin.append X Z) =
      (∏ a, m.inside (X a)) * ∏ b, m.outside (Z b) := by
  rw [sectorFactor, Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro a _
    simp
  · apply Finset.prod_congr rfl
    intro b _
    simp [Nat.not_lt_of_ge (Nat.le_add_right i b.val)]

theorem hilbertSlice_jet (g : Geometry) (i k : ℕ) (u : Jet g (i+k)) (Z : Config k) :
    SFLean.Full.W.THW020.hilbertJetEquiv g i (hilbertSlice g i k u Z) =
      jetSlice g i k u Z := rfl

theorem hilbertSlice_integral_norm_sq_le (g : Geometry) (i k : ℕ)
    (u : Jet g (i+k)) :
    (∫ Z, ‖hilbertSlice g i k u Z‖ ^ 2 ∂configLaw g k) ≤ ‖u.1‖ ^ 2 + kinetic u := by
  rw [hilbertSlice_integral_norm_sq, Fintype.sum_option]
  change ‖u.1‖ ^ 2 + (∑ p : Direction i, ‖u.2 (Fin.castAdd k p.1,p.2)‖ ^ 2) ≤ _
  rw [← selectedKinetic_append]
  exact add_le_add le_rfl (SFLean.Full.W.THW025.selectedKinetic_le_kinetic _ u)

theorem allowed_zero (g : Geometry) (r : ℝ) (O : Set Point) :
    allowed g r 0 O = univ := by
  ext X
  simp [allowed]

theorem formDomain_zero_region (g : Geometry) (r : ℝ) (O : Set Point) :
    formDomain g r 0 O true = formDomain g r 0 univ true := by
  simp only [formDomain, smoothCore, allowed_zero]

theorem inside_mask_multiplier_zero (g : Geometry) (r : ℝ) (O : Set Point) (m : Masks) :
    ∃ M : Jet g 0 →L[ℂ] Jet g 0,
      (∀ u ∈ formDomain g r 0 univ true, M u ∈ formDomain g r 0 O true) ∧
      (∀ u ∈ formDomain g r 0 univ true, ∀ᵐ X ∂configLaw g 0,
        (M u).1 X = ((∏ a, m.inside (X a) : ℝ) : ℂ) * u.1 X) := by
  refine ⟨ContinuousLinearMap.id ℂ _, ?_, ?_⟩
  · intro u hu
    simpa only [formDomain_zero_region, ContinuousLinearMap.id_apply] using hu
  · intro u _
    filter_upwards [] with X
    simp

theorem masked_slice_append {g : Geometry} {r : ℝ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (i k : ℕ)
    (M : Jet g i →L[ℂ] Jet g i)
    (hMf : ∀ u ∈ formDomain g r i univ true, M u ∈ formDomain g r i O true)
    (hMr : ∀ u ∈ formDomain g r i univ true,
      ∀ᵐ X ∂configLaw g i, (M u).1 X = ((∏ a, m.inside (X a) : ℝ) : ℂ) * u.1 X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Jet g (i+k),
      u ∈ formDomain g r (i+k) univ true →
      ∃ v : Config k → Jet g i,
        StronglyMeasurable v ∧ MemLp v 2 (configLaw g k) ∧
        (∀ᵐ Z ∂configLaw g k, v Z ∈ formDomain g r i O true) ∧
        (∀ᵐ Z ∂configLaw g k, ∀ᵐ X ∂configLaw g i,
          (v Z).1 X = (sectorFactor m i (Fin.append X Z) : ℂ) * u.1 (Fin.append X Z)) ∧
        (∫ Z, ‖v Z‖ ^ 2 ∂configLaw g k) ≤ C * (‖u.1‖ ^ 2 + kinetic u) := by
  let K := M.comp (SFLean.Full.W.THW020.hilbertJetEquiv g i).toContinuousLinearMap
  refine ⟨‖K‖ ^ 2, sq_nonneg _, ?_⟩
  intro u hu
  let b : Config k → ℂ := fun Z => colorFactor m ∅ Z
  let v : Config k → Jet g i := fun Z => b Z • M (jetSlice g i k u Z)
  have hbm : StronglyMeasurable b :=
    (Complex.continuous_ofReal.comp (colorFactor_continuous hm ∅)).stronglyMeasurable
  have hb (Z : Config k) : ‖b Z‖ ≤ 1 := by
    simpa only [b, Complex.norm_real, Real.norm_eq_abs] using
      colorFactor_abs_le_one hm ∅ Z
  have hvm : StronglyMeasurable v := hbm.smul
    (M.continuous.comp_stronglyMeasurable (SFLean.Full.W.THX006.jetSlice_stronglyMeasurable g i k u))
  have hvle (Z : Config k) : ‖v Z‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖hilbertSlice g i k u Z‖ ^ 2 := by
    have hK := K.le_opNorm (hilbertSlice g i k u Z)
    change ‖M (SFLean.Full.W.THW020.hilbertJetEquiv g i (hilbertSlice g i k u Z))‖ ≤ _ at hK
    rw [hilbertSlice_jet] at hK
    have hle : ‖v Z‖ ≤ ‖K‖ * ‖hilbertSlice g i k u Z‖ := by
      dsimp only [v]
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb Z)).trans hK
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hi : Integrable (fun Z => ‖v Z‖ ^ 2) (configLaw g k) := by
    apply (((memLp_two_iff_integrable_sq_norm
      (hilbertSlice_memLp g i k u).aestronglyMeasurable).mp
        (hilbertSlice_memLp g i k u)).const_mul (‖K‖ ^ 2)).mono'
      (hvm.norm.pow 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun Z => by
      simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using hvle Z)
  have hf : ∀ᵐ Z ∂configLaw g k, v Z ∈ formDomain g r i O true := by
    filter_upwards [jetSlice_mem_formDomain_ae hu] with Z hZ
    exact (SFLean.Full.W.THW019.formSubmodule g r i O true).smul_mem _
      (hMf _ hZ)
  refine ⟨v, hvm, (memLp_two_iff_integrable_sq_norm hvm.aestronglyMeasurable).mpr hi,
    hf, ?_, ?_⟩
  · filter_upwards [jetSlice_mem_formDomain_ae hu, scalarSlice_coe g i k u.1] with Z hZ hs
    filter_upwards [hMr (jetSlice g i k u Z) hZ, hs,
      Lp.coeFn_smul (b Z) (M (jetSlice g i k u Z)).1] with X hM hX hbX
    change (jetSlice g i k u Z).1 X = u.1 (Fin.append X Z) at hX
    change ((b Z) • (M (jetSlice g i k u Z)).1) X = _
    rw [hbX, Pi.smul_apply, smul_eq_mul, hM, hX, sectorFactor_append,
      Complex.ofReal_mul]
    dsimp only [b, colorFactor]
    simp only [Finset.notMem_empty, ↓reduceIte]
    ring
  · calc
      _ ≤ ∫ Z, ‖K‖ ^ 2 * ‖hilbertSlice g i k u Z‖ ^ 2 ∂configLaw g k :=
        integral_mono hi
          (((memLp_two_iff_integrable_sq_norm
            (hilbertSlice_memLp g i k u).aestronglyMeasurable).mp
              (hilbertSlice_memLp g i k u)).const_mul _) hvle
      _ = ‖K‖ ^ 2 * ∫ Z, ‖hilbertSlice g i k u Z‖ ^ 2 ∂configLaw g k := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hilbertSlice_integral_norm_sq_le g i k u) (sq_nonneg _)

theorem masked_slice_of_add_eq {g : Geometry} {r : ℝ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (i k J : ℕ) (heq : i+k = J)
    (M : Jet g i →L[ℂ] Jet g i)
    (hMf : ∀ u ∈ formDomain g r i univ true, M u ∈ formDomain g r i O true)
    (hMr : ∀ u ∈ formDomain g r i univ true,
      ∀ᵐ X ∂configLaw g i, (M u).1 X = ((∏ a, m.inside (X a) : ℝ) : ℂ) * u.1 X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Jet g J,
      u ∈ formDomain g r J univ true →
      ∃ v : Config k → Jet g i,
        StronglyMeasurable v ∧ MemLp v 2 (configLaw g k) ∧
        (∀ᵐ Z ∂configLaw g k, v Z ∈ formDomain g r i O true) ∧
        (∀ᵐ Z ∂configLaw g k, ∀ᵐ X ∂configLaw g i,
          (v Z).1 X = (sectorFactor m i (Fin.append X Z ∘ Fin.cast heq.symm) : ℂ) *
            u.1 (Fin.append X Z ∘ Fin.cast heq.symm)) ∧
        (∫ Z, ‖v Z‖ ^ 2 ∂configLaw g k) ≤ C * (‖u.1‖ ^ 2 + kinetic u) := by
  subst J
  simpa only [Fin.cast_refl, Function.comp_id] using masked_slice_append hm i k M hMf hMr

theorem InsideMaskSliceStatement_of_multiplier
    (h : SFLean.Full.Contrib.RESID10.InsideMaskMultiplierStatement) :
    SFLean.Full.Contrib.RESID10.InsideMaskSliceStatement := by
  intro q hp J O m hO hm j
  have hmult : ∃ M : Jet (SFLean.Full.Contrib.AFD.energy q).geometry j.val →L[ℂ]
      Jet (SFLean.Full.Contrib.AFD.energy q).geometry j.val,
      (∀ u ∈ formDomain (SFLean.Full.Contrib.AFD.energy q).geometry
          (radius (SFLean.Full.Contrib.AFD.energy q)) j.val univ true,
        M u ∈ formDomain (SFLean.Full.Contrib.AFD.energy q).geometry
          (radius (SFLean.Full.Contrib.AFD.energy q)) j.val O true) ∧
      (∀ u ∈ formDomain (SFLean.Full.Contrib.AFD.energy q).geometry
          (radius (SFLean.Full.Contrib.AFD.energy q)) j.val univ true,
        ∀ᵐ X ∂configLaw (SFLean.Full.Contrib.AFD.energy q).geometry j.val,
          (M u).1 X = ((∏ a, m.inside (X a) : ℝ) : ℂ) * u.1 X) := by
    by_cases hj : j.val = 0
    · rw [hj]
      exact inside_mask_multiplier_zero
        (SFLean.Full.Contrib.AFD.energy q).geometry (radius (SFLean.Full.Contrib.AFD.energy q)) O m
    · exact h q hp O m hO hm j.val (Nat.pos_of_ne_zero hj)
  obtain ⟨M, hMf, hMr⟩ := hmult
  simpa only [joinConfig] using
    masked_slice_of_add_eq hm j.val (J-j.val) J
      (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) M hMf hMr

end SFLean.Full.W.RESID10
