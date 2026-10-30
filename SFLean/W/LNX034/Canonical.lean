module

public import SFLean.W.LNX034.BridgeMarginal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX034
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

attribute [local irreducible] SFLean.Full.Defs.Paths.euclideanBridge

theorem rawContainer_prefix (p : Parameters) (hΩ : IsOpen p.Ω) (s t : Duration) :
    (SFLean.Full.Defs.Paths.rawContainerBose p.N (side p) (r p) p.Ω
      (SFLean.Full.Defs.Paths.addDuration s t)).map
      (fun x => prefixPath p.N s t x.2) = pathMixture p s t := by
  letI : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
    unfold SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  letI : SigmaFinite (configLeb p) := by
    dsimp [configLeb, SFLean.Full.Defs.Paths.configurationLebesgue]
    infer_instance
  let B := SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω
  have hB : MeasurableSet B := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2
    p.N (side p) (r p) p.Ω hΩ).2.measurableSet
  have hp := (prefixPath_continuous p.N s t).measurable
  have hsample : Measurable (fun x : Sample p.N => prefixPath p.N s t x.2) :=
    hp.comp measurable_snd
  ext A hA
  let E : Set (Sample p.N) := {x | prefixPath p.N s t x.2 ∈ A} ∩ {x | x.2 ∈ B}
  have hE : MeasurableSet E := (hsample hA).inter (measurable_snd hB)
  let F (π : Equiv.Perm (Fin p.N)) (X Y : Fin p.N → R3) :=
    killedKernel p t Y (fun i => X (π i)) * slabBridge p s X Y A
  have hm (π : Equiv.Perm (Fin p.N)) : Measurable (Function.uncurry (F π)) :=
    ((killedKernel_measurable p hΩ t).comp
      (show Measurable (fun c : Cuts p => (c.2,fun i => c.1 (π i))) by fun_prop)).mul
      ((Measure.measurable_coe hA).comp (slabBridge_measurable p hΩ s))
  have hsector (π : Equiv.Perm (Fin p.N)) :
      SFLean.Full.Defs.Paths.containerSectorLaw p.N (side p) (r p) p.Ω
        (SFLean.Full.Defs.Paths.addDuration s t) π E =
      ∫⁻ X in configuration p.Ω p.N (side p) (r p),
        ∫⁻ Y, F π X Y ∂configLeb p ∂configLeb p := by
    rw [SFLean.Full.Defs.Paths.containerSectorLaw, Measure.bind_apply hE
      (SFLean.Full.W.PATH005.measurable_container_kernel p.N
        (SFLean.Full.Defs.Paths.addDuration s t) π).aemeasurable]
    apply lintegral_congr
    intro X
    have hl : Measurable (fun x : ConfigurationPath p.N =>
        ((⟨π,π.bijective⟩ : SFLean.Full.Defs.Paths.PermCode p.N),x)) :=
      measurable_const.prodMk measurable_id
    rw [Measure.map_apply hl hE]
    change SFLean.Full.Defs.Paths.euclideanBridge p.N
      (SFLean.Full.Defs.Paths.addDuration s t) X (fun i => X (π i))
      (prefixPath p.N s t ⁻¹' A ∩ B) = _
    rw [← Measure.restrict_apply (hp hA), ← Measure.map_apply hp hA]
    exact killed_prefix_apply p hΩ s t X (fun i => X (π i)) A hA
  rw [Measure.map_apply hsample hA, SFLean.Full.Defs.Paths.rawContainerBose,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hsample hA)]
  change (p.N.factorial : ℝ≥0∞)⁻¹ * (Measure.sum
    (fun π => SFLean.Full.Defs.Paths.containerSectorLaw p.N (side p) (r p) p.Ω
      (SFLean.Full.Defs.Paths.addDuration s t) π)) E = _
  rw [Measure.sum_apply _ hE, tsum_fintype]
  simp_rw [hsector]
  rw [← lintegral_finsetSum _ (fun π _ => (hm π).lintegral_prod_right)]
  rw [← lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero])]
  rw [pathMixture_apply p hΩ s t A hA]
  have hinner (X : Fin p.N → R3) :
      (p.N.factorial : ℝ≥0∞)⁻¹ * ∑ π, ∫⁻ Y, F π X Y ∂configLeb p =
        ∫⁻ Y, symmetricKernel p t Y X * slabBridge p s X Y A ∂configLeb p := by
    rw [← lintegral_finsetSum _ (fun π _ => (hm π).of_uncurry_left),
      ← lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero])]
    apply lintegral_congr
    intro Y
    simp only [F, symmetricKernel, Finset.sum_mul, mul_assoc]
  simp_rw [hinner]
  apply setLIntegral_eq_of_support_subset
  intro X hX
  by_contra hn
  apply hX
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro Y
  have hz : slabBridge p s X Y = 0 := by
    apply Measure.restrict_eq_zero.mpr
    apply measure_eq_zero_iff_ae_notMem.mpr
    have he := Measure.ae_smul_measure
      (SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint p.N s X Y).2
      (SFLean.Full.Defs.Paths.endpointWeight p.N s X Y)
    have he' : ∀ᵐ x ∂SFLean.Full.Defs.Paths.euclideanBridge p.N s X Y,
        x SFLean.Full.Defs.Paths.zeroTime = X ∧ x SFLean.Full.Defs.Paths.oneTime = Y := by
      simpa only [SFLean.Full.Defs.Paths.euclideanBridge] using he
    filter_upwards [he'] with x hx hxB
    exact hn (hx.1 ▸ hxB SFLean.Full.Defs.Paths.zeroTime)
  simp [hz]

end SFLean.Full.W.LNX034
