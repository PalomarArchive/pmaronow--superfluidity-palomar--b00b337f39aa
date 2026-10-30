module

public import SFLean.Full.Contrib.RESID319.Model
public import SFLean.W.RESID06.Kernel
public import SFLean.W.RESID06.Spectral
public import SFLean.W.CMM06.Kernel
public import SFLean.W.THW018.CarrierDensity

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID319
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Contrib.RESID06 SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

theorem labelledKernel_measurable (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) :
    Measurable (fun XY : Config J × Config J => labelledKernel q J W XY.1 XY.2) := by
  have hm : Measurable (fun XY : Config J × Config J =>
      Thermal.Slab.fieldKernel (SUPT.native q).geometry J
        (Thermal.Slab.radius (SUPT.native q)) (Thermal.Slab.beta (SUPT.native q) / 2) W
        (configEquiv J XY.1) (configEquiv J XY.2)) :=
    (AFD08.measurable_fieldKernel (SUPT.native q).geometry J
    (Thermal.Slab.radius (SUPT.native q)) (Thermal.Slab.beta (SUPT.native q) / 2)
    isOpen_univ W hW.1 hW.2.1).comp
      (f := fun XY : Config J × Config J => (configEquiv J XY.1, configEquiv J XY.2))
      (((configEquiv J).measurable.comp measurable_fst).prodMk
        ((configEquiv J).measurable.comp measurable_snd))
  exact Complex.measurable_ofReal.comp hm.ennreal_toReal

theorem labelledKernel_bound (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) :
    ∃ B : ℝ, 0 < B ∧ ∀ XY : Config J × Config J,
      ‖labelledKernel q J W XY.1 XY.2‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := AFD08.fieldKernel_torus_bound (SUPT.length q) J
    (Thermal.Slab.radius (SUPT.native q)) (Thermal.Slab.beta (SUPT.native q) / 2)
    (by exact (div_pos (inv_pos.mpr q.T.property) (by norm_num)).le) W hW.2.1
  refine ⟨B, hB, fun XY => ?_⟩
  simp only [labelledKernel, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb _ _)).trans_eq
    (ENNReal.toReal_ofReal hB.le)

theorem labelledKernel_pair_integrable (q : SUPT.Job) (J : ℕ)
    (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W)
    (f g : Scalar (energy q).geometry J) :
    Integrable (fun XY : Config J × Config J =>
      star (g XY.1) * labelledKernel q J W XY.1 XY.2 * f XY.2)
      ((configLaw (energy q).geometry J).prod (configLaw (energy q).geometry J)) := by
  let : IsFiniteMeasure (configLaw (energy q).geometry J) :=
    THW018.torusConfig_finite (SUPT.length q) J
  obtain ⟨B, _, hb⟩ := labelledKernel_bound q J W hW
  exact CMM06.kernel_pairing_integrable (configLaw (energy q).geometry J)
    (fun X Y => (labelledKernel q J W X Y).re)
    (by simpa [labelledKernel] using labelledKernel_measurable q J W hW) B
    (by simpa [labelledKernel] using hb) f g

theorem halfWeight_complex (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) (X Y : Config J) :
    ((halfWeight q J W X Y).toReal : ℂ) =
      (J.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin J),
        labelledKernel q J W X (fun i => Y (π i)) := by
  obtain ⟨B, _, hb⟩ := AFD08.fieldKernel_torus_bound (SUPT.length q) J
    (Thermal.Slab.radius (SUPT.native q)) (Thermal.Slab.beta (SUPT.native q) / 2)
    (by exact (div_pos (inv_pos.mpr q.T.property) (by norm_num)).le) W hW.2.1
  have hf (π : Equiv.Perm (Fin J)) :
      Thermal.Slab.fieldKernel (SUPT.native q).geometry J
        (Thermal.Slab.radius (SUPT.native q)) (Thermal.Slab.beta (SUPT.native q) / 2) W
        (configEquiv J X) (fun i => configEquiv J Y (π i)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb _ _)
  unfold halfWeight
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun π _ => hf π), Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  rfl

theorem labelled_pair_reindex (q : SUPT.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ) (f : nativeCarrier q J)
    (g : Scalar (energy q).geometry J) (π : Equiv.Perm (Fin J)) :
    (∫ XY : Config J × Config J, star (g XY.1) *
      labelledKernel q J W XY.1 (fun i => XY.2 (π i)) * f.val XY.2
      ∂(configLaw (energy q).geometry J).prod (configLaw (energy q).geometry J)) =
    ∫ XY : Config J × Config J, star (g XY.1) * labelledKernel q J W XY.1 XY.2 * f.val XY.2
      ∂(configLaw (energy q).geometry J).prod (configLaw (energy q).geometry J) := by
  let μ := configLaw (energy q).geometry J
  let : IsFiniteMeasure μ := THW018.torusConfig_finite (SUPT.length q) J
  let e : Config J ≃ᵐ Config J :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin J => Point) π).symm
  have he : (e : Config J → Config J) = fun Y i => Y (π i) := rfl
  let E := (MeasurableEquiv.refl (Config J)).prodCongr e
  have hE : MeasurePreserving E (μ.prod μ) (μ.prod μ) := by
    exact (MeasurePreserving.id μ).prod
      (he.symm ▸ THW018.reindex_measurePreserving (energy q).geometry J π)
  have hs := (THW018.scalarCarrier_subset_physicalScalar (energy q).geometry hp.1
    (radius (energy q)) J true ((RESID06.mem_nativeCarrier q J f.val).mp f.property)).2 rfl π
  have hs' := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp hs
  calc
    _ = ∫ XY, star (g (E XY).1) * labelledKernel q J W (E XY).1 (E XY).2 * f.val (E XY).2
        ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [hs'] with XY hXY
      dsimp only [Function.comp_apply] at hXY
      change _ = star (g XY.1) * labelledKernel q J W XY.1 (fun i => XY.2 (π i)) *
        f.val (fun i => XY.2 (π i))
      rw [hXY]
    _ = _ := hE.integral_comp E.measurableEmbedding
      (fun XY : Config J × Config J =>
        star (g XY.1) * labelledKernel q J W XY.1 XY.2 * f.val XY.2)

theorem halfWeight_pairing_eq_labelled (q : SUPT.Job)
    (hp : parametersValid (energy q)) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W)
    (f : nativeCarrier q J) (g : Scalar (energy q).geometry J) :
    (∫ XY : Config J × Config J, star (g XY.1) *
      ((halfWeight q J W XY.1 XY.2).toReal : ℂ) * f.val XY.2
      ∂(configLaw (energy q).geometry J).prod (configLaw (energy q).geometry J)) =
    ∫ XY : Config J × Config J, star (g XY.1) * labelledKernel q J W XY.1 XY.2 * f.val XY.2
      ∂(configLaw (energy q).geometry J).prod (configLaw (energy q).geometry J) := by
  let μ := configLaw (energy q).geometry J
  let : IsFiniteMeasure μ := THW018.torusConfig_finite (SUPT.length q) J
  have hi (π : Equiv.Perm (Fin J)) :
      Integrable (fun XY : Config J × Config J => star (g XY.1) *
        labelledKernel q J W XY.1 (fun i => XY.2 (π i)) * f.val XY.2) (μ.prod μ) := by
    let E : Config J × Config J ≃ᵐ Config J × Config J :=
      (MeasurableEquiv.refl _).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : Fin J => Point) π).symm
    have hpE : MeasurePreserving E (μ.prod μ) (μ.prod μ) :=
      (MeasurePreserving.id μ).prod (THW018.reindex_measurePreserving (energy q).geometry J π)
    have hs := (THW018.scalarCarrier_subset_physicalScalar (energy q).geometry hp.1
      (radius (energy q)) J true ((RESID06.mem_nativeCarrier q J f.val).mp f.property)).2 rfl π
    have hs' := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp hs
    apply (hpE.integrable_comp_of_integrable
      (labelledKernel_pair_integrable q J W hW f.val g)).congr
    filter_upwards [hs'] with XY hXY
    dsimp only [Function.comp_apply] at hXY
    change star (g XY.1) * labelledKernel q J W XY.1 (fun i => XY.2 (π i)) *
      f.val (fun i => XY.2 (π i)) = _
    rw [hXY]
  have he (XY : Config J × Config J) : star (g XY.1) *
      ((halfWeight q J W XY.1 XY.2).toReal : ℂ) * f.val XY.2 =
      (J.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin J), star (g XY.1) *
        labelledKernel q J W XY.1 (fun i => XY.2 (π i)) * f.val XY.2 := by
    rw [halfWeight_complex q J W hW]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun π _ => hi π)]
  dsimp only [μ]
  simp_rw [labelled_pair_reindex q hp J W f g]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast Nat.factorial_ne_zero J

end SFLean.Full.W.RESID319
