module

public import SFLean.Full.Contrib.CC01.NCRI.Public
public import SFLean.W.LNX015.Transfer
public import SFLean.W.LNX009.RegularityMoment
public import SFLean.W.LNX034.Ordinary

@[expose] public section

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.NCRI
open SFLean.Full.NCRI

theorem spatial_ranges (s : SFLean.Full.Challenge.V2.NCRI.SpatialData)
    (hs : SFLean.Full.Challenge.V2.NCRI.NumericalLocalConditions s) :
    bridgeSpatial (spatial s) := by
  rcases hs with ⟨hα, he, _, hθ, hθe, hb, hb1, hC⟩
  have hpos := SFLean.Full.W.LNX009.RegularityMomentStatement_holds.2
  have hC' : regularityThreshold ≤ s.Creg := hC
  exact ⟨⟨hα, he, hθ, hθe, ⟨hb, hb1⟩, hpos.trans_le hC'⟩, hC'⟩

theorem diameter_eq (a b : Time) (hab : a ≤ b) (z : Path) :
    diameter a b z = SFLean.Full.Challenge.V2.NCRI.Thermal.euclideanDiameter a b z := by
  exact SFLean.Full.W.LNX015.diameter_eq_lifted a b hab z

theorem regular_eq (s : SFLean.Full.Challenge.V2.NCRI.SpatialData)
    (H D α t : ℝ) (z : Path) :
    regular (spatial s) D α t z = SFLean.Full.Challenge.V2.NCRI.Thermal.regularLift
      (SFLean.Full.Challenge.V2.NCRI.localParameters s H D α t) z := by
  have hm : meshCount D α t = SFLean.Full.Challenge.V2.NCRI.Thermal.meshCount
      (SFLean.Full.Challenge.V2.NCRI.localParameters s H D α t) := by
    simp only [meshCount, two_mul, SFLean.Full.Challenge.V2.NCRI.Thermal.meshCount,
      SFLean.Full.Challenge.V2.NCRI.Thermal.halfMesh,
      SFLean.Full.Challenge.V2.NCRI.Thermal.radius,
      SFLean.Full.Challenge.V2.NCRI.localParameters]
  unfold regular
  rw [hm]
  simp_rw [diameter_eq 0 1 zero_le_one]
  rw [diameter_eq 0 (clampTime (D⁻¹/(2*t))) (clampTime _).property.1,
    diameter_eq (reverseTime (clampTime (D⁻¹/(2*t)))) 1 (reverseTime _).property.2]
  rfl

theorem certificate_eq (s : SFLean.Full.Challenge.V2.NCRI.SpatialData)
    (H D α t : ℝ) {N : ℕ} (v : Cell) (x : ConfigurationPath N) :
    certificate (spatial s) H D α t v x =
      SFLean.Full.Challenge.V2.NCRI.containerCertificate
        (SFLean.Full.Challenge.V2.NCRI.localParameters s H D α t) v x := by
  classical
  have hlong : longVisitors v x = SFLean.Full.Challenge.V2.NCRI.containerLongVisitors v x := by
    unfold longVisitors SFLean.Full.Challenge.V2.NCRI.containerLongVisitors
    apply Finset.filter_congr
    intro i _
    change (visits v i x ∧ 1 < diameter 0 1 (particle x i)) ↔ _
    rw [diameter_eq 0 1 zero_le_one]
    rfl
  unfold certificate SFLean.Full.Challenge.V2.NCRI.containerCertificate
  rw [hlong]
  simp_rw [regular_eq s H D α t]
  rfl

section Mixture
attribute [local irreducible] SFLean.Full.Defs.Paths.euclideanBridge
  Local.killedKernel Local.symmetricKernel SFLean.Full.W.LNX034.slabBridge

theorem path_mixture_nested (p : Local.Parameters) (hΩ : IsOpen p.Ω)
    (s t : Duration) :
    SFLean.Full.W.LNX034.pathMixture p s t =
      (SFLean.Full.Defs.Paths.configurationLebesgue p.N).bind (fun X =>
        (SFLean.Full.Defs.Paths.configurationLebesgue p.N).bind (fun Y =>
          Local.symmetricKernel p t Y X • SFLean.Full.W.LNX034.slabBridge p s X Y)) := by
  letI : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
    unfold SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  letI : SigmaFinite (SFLean.Full.Defs.Paths.configurationLebesgue p.N) := by
    unfold SFLean.Full.Defs.Paths.configurationLebesgue
    infer_instance
  let K := fun c : Local.Cuts p =>
    Local.symmetricKernel p t c.2 c.1 • SFLean.Full.W.LNX034.slabBridge p s c.1 c.2
  have hw : Measurable (fun c : Local.Cuts p => Local.symmetricKernel p t c.2 c.1) :=
    (SFLean.Full.W.LNX034.symmetricKernel_measurable p hΩ t).comp measurable_swap
  have hm : Measurable K := SFLean.Full.W.PATH018.measurable_weighted_measure hw
    (SFLean.Full.W.LNX034.slabBridge_measurable p hΩ s)
  have hinner (X : Fin p.N → R3) : Measurable (fun Y => K (X,Y)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have houter : Measurable (fun X =>
      (SFLean.Full.Defs.Paths.configurationLebesgue p.N).bind (fun Y => K (X,Y))) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have he : (fun X => ((SFLean.Full.Defs.Paths.configurationLebesgue p.N).bind
        (fun Y => K (X,Y))) A) =
      (fun X => ∫⁻ Y, K (X,Y) A ∂SFLean.Full.Defs.Paths.configurationLebesgue p.N) := by
      funext X
      exact Measure.bind_apply hA (hinner X).aemeasurable
    rw [he]
    have heval : Measurable (Function.uncurry (fun X Y => K (X,Y) A)) :=
      (Measure.measurable_coe hA).comp hm
    exact heval.lintegral_prod_right
  ext A hA
  rw [SFLean.Full.W.LNX034.pathMixture_apply p hΩ s t A hA,
    Measure.bind_apply hA houter.aemeasurable]
  apply lintegral_congr
  intro X
  rw [Measure.bind_apply hA (hinner X).aemeasurable]
  rfl

end Mixture

theorem slab_eq (p : Local.Parameters) (hΩ : IsOpen p.Ω)
    (ht : 2*p.t.val < p.temperature.val⁻¹) :
    slabLaw p.Ω p.N (Local.side p) (Local.r p) p.temperature (Local.delta p) =
      SFLean.Full.Challenge.V2.NCRI.containerSlab p.N (Local.side p) (Local.r p) p.Ω
        (beta p.temperature) p.t ht := by
  have hraw := SFLean.Full.W.LNX034.rawContainer_prefix p hΩ (Local.delta p) (Local.rest p)
  rw [SFLean.Full.W.LNX034.rest_add p ht,
    SFLean.Full.W.LNX034.prefixPath_eq_slicePath p ht] at hraw
  have hm : Measurable (fun x : Sample p.N =>
      SFLean.Full.W.LNX034.prefixPath p.N (Local.delta p) (Local.rest p) x.2) :=
    (SFLean.Full.W.LNX034.prefixPath_continuous p.N
      (Local.delta p) (Local.rest p)).measurable.comp measurable_snd
  rw [SFLean.Full.W.LNX034.prefixPath_eq_slicePath p ht] at hm
  unfold slabLaw law SFLean.Full.Defs.Paths.containerBose
  rw [Measure.map_smul _ hm.aemeasurable, hraw, path_mixture_nested p hΩ]
  have hrest : Local.rest p = SFLean.Full.Challenge.V2.NCRI.remainderTime
      (beta p.temperature) p.t ht := by
    unfold Local.rest SFLean.Full.Challenge.V2.NCRI.remainderTime
    rw [dite_eq_left (sub_pos.mpr ht)]
    rfl
  rw [hrest]
  rfl

theorem supply_transport (s : SFLean.Full.Challenge.V2.NCRI.SpatialData)
    (hs : SFLean.Full.Challenge.V2.NCRI.NumericalLocalConditions s)
    (hSupply : SFLean.Full.Challenge.V2.NCRI.ContainerJointSupply s) :
    ContainerJointSupplyStatement (spatial s) := by
  intro p hp
  obtain ⟨H, hH, tbar, htbar, htbar1, htime⟩ := hSupply p hp.1 hp.2
  refine ⟨H, hH, tbar, ⟨htbar, htbar1⟩, ?_⟩
  intro t ht
  let dt : Duration := ⟨t, ht.1⟩
  obtain ⟨D₀, hD₀, hD⟩ := htime dt ht.2
  refine ⟨D₀, hD₀, ?_⟩
  intro Ω hΩ K hK N hN α hα T
  dsimp only
  intro hDensity hTwo hT hpos hslab A hA
  let q : Local.Parameters := ⟨Ω, N, K, α, T, ⟨t, hpos⟩, spatial s, 1, 1⟩
  have hr : Local.r q = α / density Ω N (latticeLength K) := rfl
  have hlaw : slabLaw Ω N (latticeLength K) (α / density Ω N (latticeLength K)) T
      ⟨2*t, _⟩ = SFLean.Full.Challenge.V2.NCRI.containerSlab N (latticeLength K)
        (α / density Ω N (latticeLength K)) Ω (beta T) ⟨t, hpos⟩ hslab :=
    slab_eq q hΩ.1 hslab
  change slabLaw Ω N (latticeLength K) (α / density Ω N (latticeLength K)) T
    ⟨2*t, _⟩ _ ≤ _
  rw [hlaw]
  simp_rw [certificate_eq]
  have hT' : T.val ≤ (s.alpha0/16)/Real.log (density Ω N (latticeLength K)) := by
    simpa only [div_div, spatial] using hT
  exact hD Ω hΩ.1 hΩ.2.2 hΩ.2.1 K.val K.property hK N hN α hα.1 hα.2 T hT'
    hDensity hslab A hA

end SFLean.Full.Contrib.CC01.NCRI
