module

public import SFLean.W.LNX034.BridgeMarginal
public import SFLean.W.SLW027.RelabelIntegral

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX034
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

attribute [local irreducible] SFLean.Full.Defs.Paths.euclideanBridge

theorem slabBridge_finite (p : Parameters) (s : Duration) (X Y : Fin p.N → R3) :
    IsFiniteMeasure (slabBridge p s X Y) := by
  letI := SFLean.Full.W.PATH012.euclideanBridge_finite p.N s X Y
  unfold slabBridge
  infer_instance

theorem slabTerm_measurable (p : Parameters) (hΩ : IsOpen p.Ω) (s t : Duration)
    (π : Equiv.Perm (Row p)) :
    Measurable (fun c : Cuts p => symmetricKernel p t c.2 c.1 •
      (slabBridge p s c.1 (fun i => c.2 (π i))).map
        (fun x => (c,((⟨π,π.bijective⟩ : SFLean.Full.Defs.Paths.PermCode p.N),x)))) := by
  let K (c : Cuts p) := slabBridge p s c.1 (fun i => c.2 (π i))
  have hK : Measurable K := (slabBridge_measurable p hΩ s).comp
    (show Measurable (fun c : Cuts p => (c.1,fun i => c.2 (π i))) by fun_prop)
  have hf (c : Cuts p) : IsFiniteMeasure (K c) := slabBridge_finite p s _ _
  have ha := SFLean.Full.W.PATH012.measurable_family_attach hK hf
  let F (z : Cuts p × ConfigurationPath p.N) : SlabSample p :=
    (z.1,(⟨π,π.bijective⟩,z.2))
  have hF : Measurable F := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hatt : Measurable (fun c : Cuts p => (K c).map (fun x => F (c,x))) := by
    simpa only [Function.comp_def, Measure.map_map hF measurable_prodMk_left] using
      (Measure.measurable_map F hF).comp ha
  exact SFLean.Full.W.PATH018.measurable_weighted_measure
    ((symmetricKernel_measurable p hΩ t).comp measurable_swap) hatt

theorem rawSlab_path_apply (p : Parameters) (hΩ : IsOpen p.Ω)
    (A : Set (ConfigurationPath p.N)) (hA : MeasurableSet A) :
    rawSlab p ((fun s : SlabSample p => s.2.2) ⁻¹' A) =
      ∑ π : Equiv.Perm (Row p), ∫⁻ c : Cuts p,
        symmetricKernel p (rest p) c.2 c.1 *
          slabBridge p (delta p) c.1 (fun i => c.2 (π i)) A
        ∂(configLeb p).prod (configLeb p) := by
  have hp : Measurable (fun s : SlabSample p => s.2.2) := measurable_snd.comp measurable_snd
  rw [rawSlab, Measure.sum_apply _ (hp hA), tsum_fintype]
  apply Finset.sum_congr rfl
  intro π _
  have hm := slabTerm_measurable p hΩ (delta p) (rest p) π
  simp only [slabBridge] at hm
  rw [Measure.bind_apply (hp hA) hm.aemeasurable]
  apply lintegral_congr
  intro c
  have hl : Measurable (fun x : ConfigurationPath p.N =>
      (c,((⟨π,π.bijective⟩ : SFLean.Full.Defs.Paths.PermCode p.N),x))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hl (hp hA)]
  rfl

theorem symmetricKernel_first_permute (p : Parameters) (hΩ : IsOpen p.Ω) (t : Duration)
    (π : Equiv.Perm (Row p)) (Y X : Fin p.N → R3) :
    symmetricKernel p t (fun i => Y (π i)) X = symmetricKernel p t Y X := by
  unfold symmetricKernel
  congr 1
  calc
    (∑ σ : Equiv.Perm (Row p), killedKernel p t (fun i => Y (π i)) (fun i => X (σ i))) =
        ∑ σ : Equiv.Perm (Row p), killedKernel p t Y (fun i => X ((σ * π.symm) i)) := by
      apply Finset.sum_congr rfl
      intro σ _
      simpa only [Equiv.Perm.mul_apply, π.apply_symm_apply, killedKernel] using
        (SFLean.Full.W.SLW041.container_killed_permute p.N (side p) (r p) p.Ω hΩ t π.symm
          (fun i => Y (π i)) (fun i => X (σ i))).symm
    _ = _ := Equiv.sum_comp (Equiv.mulRight π.symm)
      (fun σ => killedKernel p t Y (fun i => X (σ i)))

theorem rawSlab_path (p : Parameters) (hΩ : IsOpen p.Ω) :
    (rawSlab p).map (fun s => s.2.2) =
      (p.N.factorial : ℝ≥0∞) • pathMixture p (delta p) (rest p) := by
  letI : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
    unfold SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  letI : SigmaFinite (configLeb p) := by
    dsimp [configLeb, SFLean.Full.Defs.Paths.configurationLebesgue]
    infer_instance
  let K : ProbabilityTheory.Kernel (Cuts p) (ConfigurationPath p.N) :=
    ⟨fun c => slabBridge p (delta p) c.1 c.2, slabBridge_measurable p hΩ (delta p)⟩
  have hperm (π : Equiv.Perm (Row p)) :
      MeasurePreserving (fun Y : Fin p.N → R3 => fun i => Y (π i)) (configLeb p) (configLeb p) :=
    SFLean.Full.W.SLW041.configuration_permutation_preserving
      SFLean.Full.Defs.Paths.euclideanLebesgue p.N π
  have hw := symmetricKernel_measurable p hΩ (rest p)
  have hp : Measurable (fun s : SlabSample p => s.2.2) := measurable_snd.comp measurable_snd
  ext A hA
  have hslot := SFLean.Full.W.SLW027.slot_sum_integral (configLeb p) K
    (fun c => symmetricKernel p (rest p) c.1 c.2) hw hperm
    (fun Y X π => symmetricKernel_first_permute p hΩ (rest p) π Y X) A hA
  change (∫⁻ c : Cuts p, symmetricKernel p (rest p) c.2 c.1 *
      ((p.N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Row p),
        slabBridge p (delta p) c.1 (fun i => c.2 (π i)) A)
      ∂(configLeb p).prod (configLeb p)) =
    ∫⁻ X, ∫⁻ Y, symmetricKernel p (rest p) Y X * slabBridge p (delta p) X Y A
      ∂configLeb p ∂configLeb p at hslot
  have hm (π : Equiv.Perm (Row p)) : Measurable (fun c : Cuts p =>
      symmetricKernel p (rest p) c.2 c.1 *
        slabBridge p (delta p) c.1 (fun i => c.2 (π i)) A) :=
    (hw.comp measurable_swap).mul (((Measure.measurable_coe hA).comp
      (slabBridge_measurable p hΩ (delta p))).comp
        (show Measurable (fun c : Cuts p => (c.1,fun i => c.2 (π i))) by fun_prop))
  rw [Measure.map_apply hp hA,
    rawSlab_path_apply p hΩ A hA, Measure.smul_apply, smul_eq_mul,
    pathMixture_apply p hΩ (delta p) (rest p) A hA, ← hslot,
    ← lintegral_const_mul' _ _ (by simp),
    ← lintegral_finsetSum _ (fun π _ => hm π)]
  apply lintegral_congr
  intro c
  change (∑ π : Equiv.Perm (Row p), symmetricKernel p (rest p) c.2 c.1 *
    slabBridge p (delta p) c.1 (fun i => c.2 (π i)) A) =
      (p.N.factorial : ℝ≥0∞) * (symmetricKernel p (rest p) c.2 c.1 *
        ((p.N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Row p),
          slabBridge p (delta p) c.1 (fun i => c.2 (π i)) A))
  rw [← Finset.mul_sum]
  have hc := ENNReal.mul_inv_cancel
    (by exact_mod_cast Nat.factorial_ne_zero p.N : (p.N.factorial : ℝ≥0∞) ≠ 0) (by simp)
  calc
    _ = symmetricKernel p (rest p) c.2 c.1 *
        (((p.N.factorial : ℝ≥0∞) * (p.N.factorial : ℝ≥0∞)⁻¹) *
          ∑ π : Equiv.Perm (Row p), slabBridge p (delta p) c.1 (fun i => c.2 (π i)) A) := by
      rw [hc, one_mul]
    _ = _ := by ac_rfl

end SFLean.Full.W.LNX034
