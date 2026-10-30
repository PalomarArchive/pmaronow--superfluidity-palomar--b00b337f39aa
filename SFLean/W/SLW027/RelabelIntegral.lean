module

public import SFLean.W.SLW027.KernelLaws

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW027
open SFLean.Full.Defs.Paths SFLean.Full.Slabs
open ProbabilityTheory

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem slot_sum_integral (μ : Measure (Config N X)) [SFinite μ]
    (K : Kernel (Config N X × Config N X) (SlabPath N X))
    (w : Config N X × Config N X → ℝ≥0∞) (hw : Measurable w)
    (hperm : ∀ π : Equiv.Perm (Fin N),
      MeasurePreserving (fun Y : Config N X => fun i => Y (π i)) μ μ)
    (hinv : ∀ (Y Z : Config N X) (π : Equiv.Perm (Fin N)),
      w ((fun i => Y (π i)), Z) = w (Y,Z))
    (E : Set (SlabPath N X)) (hE : MeasurableSet E) :
    (∫⁻ c, w (c.2,c.1) * ((N.factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm (Fin N), K (c.1, fun i => c.2 (π i)) E) ∂μ.prod μ) =
      ∫⁻ Y, ∫⁻ Z, w (Z,Y) * K (Y,Z) E ∂μ ∂μ := by
  have hbase (Y : Config N X) : Measurable (fun Z => w (Z,Y) * K (Y,Z) E) :=
    (hw.comp (measurable_id.prodMk measurable_const)).mul
      ((K.measurable_coe hE).comp (measurable_const.prodMk measurable_id))
  have hterm (Y : Config N X) (π : Equiv.Perm (Fin N)) :
      Measurable (fun Z => w (Z,Y) * K (Y, fun i => Z (π i)) E) :=
    (hw.comp (measurable_id.prodMk measurable_const)).mul
      ((K.measurable_coe hE).comp (by fun_prop))
  have hchange (Y : Config N X) (π : Equiv.Perm (Fin N)) :
      (∫⁻ Z, w (Z,Y) * K (Y, fun i => Z (π i)) E ∂μ) =
        ∫⁻ Z, w (Z,Y) * K (Y,Z) E ∂μ := by
    calc
      _ = ∫⁻ Z, w ((fun i => Z (π i)),Y) * K (Y, fun i => Z (π i)) E ∂μ := by
        simp only [hinv]
      _ = _ := (hperm π).lintegral_comp (hbase Y)
  have hjoint : Measurable (fun c : Config N X × Config N X =>
      w (c.2,c.1) * ((N.factorial : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm (Fin N), K (c.1, fun i => c.2 (π i)) E)) :=
    (hw.comp measurable_swap).mul (measurable_const.mul
      (Finset.measurable_sum _ fun π _ => (K.measurable_coe hE).comp (by fun_prop)))
  rw [lintegral_prod _ hjoint.aemeasurable]
  apply lintegral_congr
  intro Y
  calc
    _ = ∫⁻ Z, (N.factorial : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm (Fin N), w (Z,Y) * K (Y, fun i => Z (π i)) E ∂μ := by
      apply lintegral_congr
      intro Z
      rw [← Finset.mul_sum]
      ac_rfl
    _ = (N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin N),
        ∫⁻ Z, w (Z,Y) * K (Y, fun i => Z (π i)) E ∂μ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ => hterm Y π),
        lintegral_finsetSum _ (fun π _ => hterm Y π)]
    _ = (N.factorial : ℝ≥0∞)⁻¹ * ∑ _π : Equiv.Perm (Fin N),
        ∫⁻ Z, w (Z,Y) * K (Y,Z) E ∂μ := by simp only [hchange]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel
        (by exact_mod_cast Nat.factorial_ne_zero N) (by simp), one_mul]

theorem cut_integral_eq_spatial (G : Gas N X) (f : Config N X × Config N X → ℝ≥0∞)
    (hzero : ∀ Y Z, Y ∉ G.configurations ∨ Z ∉ G.configurations → f (Y,Z) = 0) :
    (∫⁻ Y, ∫⁻ Z, f (Y,Z) ∂cutMeasure G ∂cutMeasure G) =
      ∫⁻ Y, ∫⁻ Z, f (Y,Z) ∂G.spatial ∂G.spatial := by
  have hinner (Y : Config N X) :
      (∫⁻ Z, f (Y,Z) ∂cutMeasure G) = ∫⁻ Z, f (Y,Z) ∂G.spatial := by
    apply setLIntegral_eq_of_support_subset
    intro Z hZ
    by_contra hn
    exact hZ (hzero Y Z (Or.inr hn))
  simp_rw [hinner]
  apply setLIntegral_eq_of_support_subset
  intro Y hY
  by_contra hn
  apply hY
  simp only [hzero Y _ (Or.inl hn), lintegral_zero]

end SFLean.Full.W.SLW027
