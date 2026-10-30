module

public import SFLean.Full.Contrib.WSFK01.Core
public import SFLean.W.WSFK01.Derivatives

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.WSFK01
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT
open SFLean.Full.W.WSFK

theorem memLp_of_restrict_zero {X : Type} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (hS : MeasurableSet S) (f : X → ℂ)
    (hf : MemLp f 2 (μ.restrict S)) (hz : ∀ x ∉ S, f x = 0) : MemLp f 2 μ := by
  refine (memLp_congr_ae (f := S.indicator f) (g := f) ?_).mp
    ((memLp_indicator_iff_restrict hS).mpr hf)
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hz x hx]

variable {N C : ℕ} {L : Length} (B : ColorGeometry (Torus L) N C)
  (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L)) (σ : Assignment N C)

theorem extend_toLp_congr
    (f : Defs.Paths.Configuration N L → ℂ)
    (g : Contrib.BHYP.Periodic (Direction N) L → ℂ)
    (hf : MemLp f 2 (B.law.restrict (colorAllowed B σ)))
    (hg : MemLp g 2 (Contrib.BHYP.periodicLaw (Direction N) L))
    (hz : ∀ x ∉ colorAllowed B σ, f x = 0)
    (hfg : ∀ x, g (flatten N L x) = f x) :
    extendL2 B hgeometry σ (hf.toLp f) = hg.toLp g := by
  have he : (fun x => f ((flatten N L).symm x)) = g := by
    funext x
    simpa only [Homeomorph.apply_symm_apply] using (hfg ((flatten N L).symm x)).symm
  have hg' : MemLp (fun x => f ((flatten N L).symm x)) 2
      (Contrib.BHYP.periodicLaw (Direction N) L) := by rw [he]; exact hg
  rw [extendL2_toLp B hgeometry σ hf hg' hz]
  exact MemLp.toLp_congr hg' hg (Eventually.of_forall (congrFun he))

theorem map_smoothJet
    (z : SectorJet (d := 3) B σ)
    (hz : z ∈ Fix2.SAND.sectorSmoothCore B (torusCharts L) σ) :
    Fix2.MAG.mapJet (extendL2 B hgeometry σ) z ∈
      Contrib.BHYP.periodicSmoothJets (Direction N) L (flatAllowed B σ) := by
  obtain ⟨f, hfs, hfc, hs, hf, hg, rfl⟩ := hz
  let F := fun x => f ((flatten N L).symm x)
  have hG : MeasurableSet (flatAllowed B σ) :=
    ((colorAllowed_open B hgeometry σ).preimage (flatten N L).symm.continuous).measurableSet
  have hf0 (x : Defs.Paths.Configuration N L) (hx : x ∉ colorAllowed B σ) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  have hd0 (p : Direction N) (x : Defs.Paths.Configuration N L)
      (hx : x ∉ colorAllowed B σ) :
      Fix2.SAND.liftedDerivative (torusCharts L) f p x = 0 :=
    liftedDerivative_zero_outside f p x (fun h => hx (hs h))
  have hF : MemLp F 2 (Contrib.BHYP.periodicLaw (Direction N) L) := by
    apply memLp_of_restrict_zero _ _ hG
    · exact hf.comp_measurePreserving (unflatten_restrict_preserving B hgeometry σ)
    · exact fun x hx => hf0 _ hx
  have hd (p : Direction N) :
      Contrib.BHYP.periodicDerivative (Direction N) L F p =
        fun x => Fix2.SAND.liftedDerivative (torusCharts L) f p ((flatten N L).symm x) := by
    funext x
    simpa only [Homeomorph.apply_symm_apply] using
      periodicDerivative_flatten f hfs p ((flatten N L).symm x)
  have hgrad (p : Direction N) :
      MemLp (Contrib.BHYP.periodicDerivative (Direction N) L F p) 2
        (Contrib.BHYP.periodicLaw (Direction N) L) := by
    rw [hd]
    apply memLp_of_restrict_zero _ _ hG
    · exact (hg p).comp_measurePreserving (unflatten_restrict_preserving B hgeometry σ)
    · exact fun x hx => hd0 p _ hx
  refine ⟨F, flat_smooth f hfs, hfc.comp_homeomorph (flatten N L).symm, ?_, hF, hgrad, ?_⟩
  · change tsupport (f ∘ (flatten N L).symm) ⊆ _
    rw [tsupport_comp_eq_preimage]
    exact preimage_mono hs
  · apply PiLp.ext
    intro p
    cases p with
    | none => exact extend_toLp_congr B hgeometry σ f F hf hF hf0 (by intro x; rfl)
    | some p =>
      exact extend_toLp_congr B hgeometry σ
        (Fix2.SAND.liftedDerivative (torusCharts L) f p)
        (Contrib.BHYP.periodicDerivative (Direction N) L F p)
        (hg p) (hgrad p) (hd0 p) (periodicDerivative_flatten f hfs p)

theorem smoothJet_preimage
    (u : Operators.FormJet (Contrib.BHYP.PeriodicL2 (Direction N) L) (Direction N))
    (hu : u ∈ Contrib.BHYP.periodicSmoothJets (Direction N) L (flatAllowed B σ)) :
    ∃ z ∈ Fix2.SAND.sectorSmoothCore B (torusCharts L) σ,
      Fix2.MAG.mapJet (extendL2 B hgeometry σ) z = u := by
  obtain ⟨f, hfs, hfc, hs, hf, hg, rfl⟩ := hu
  let F := fun x => f (flatten N L x)
  have hFs : ContDiff ℝ ∞ (fun y : Fin N → R3 =>
      F (fun i => (torusCharts L).project (y i))) := sector_smooth f hfs
  have hback : (fun x => F ((flatten N L).symm x)) = f := by
    funext x
    exact congrArg f ((flatten N L).apply_symm_apply x)
  have hsupport : tsupport F ⊆ colorAllowed B σ := by
    change tsupport (f ∘ (flatten N L)) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro x hx
    have h := hs hx
    simpa only [flatAllowed, mem_preimage, Homeomorph.symm_apply_apply] using h
  have hF : MemLp F 2 (B.law.restrict (colorAllowed B σ)) :=
    (hf.restrict (flatAllowed B σ)).comp_measurePreserving
      (flatten_restrict_preserving B hgeometry σ)
  have hd (p : Direction N) (x : Defs.Paths.Configuration N L) :
      Contrib.BHYP.periodicDerivative (Direction N) L f p (flatten N L x) =
        Fix2.SAND.liftedDerivative (torusCharts L) F p x := by
    have h := periodicDerivative_flatten F hFs p x
    rwa [hback] at h
  have hgrad (p : Direction N) :
      MemLp (Fix2.SAND.liftedDerivative (torusCharts L) F p) 2
        (B.law.restrict (colorAllowed B σ)) := by
    have h := ((hg p).restrict (flatAllowed B σ)).comp_measurePreserving
      (flatten_restrict_preserving B hgeometry σ)
    exact (memLp_congr_ae (Eventually.of_forall (hd p))).mp h
  refine ⟨Operators.makeJet (hF.toLp F)
    (fun p => (hgrad p).toLp (Fix2.SAND.liftedDerivative (torusCharts L) F p)), ?_, ?_⟩
  · refine ⟨F, hFs, hfc.comp_homeomorph (flatten N L), hsupport, hF, hgrad, ?_⟩
    apply PiLp.ext
    intro p
    cases p <;> rfl
  · apply PiLp.ext
    intro p
    cases p with
    | none =>
      exact extend_toLp_congr B hgeometry σ F f hF hf
        (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsupport h)))
        (fun _ => rfl)
    | some p =>
      exact extend_toLp_congr B hgeometry σ
        (Fix2.SAND.liftedDerivative (torusCharts L) F p)
        (Contrib.BHYP.periodicDerivative (Direction N) L f p) (hgrad p) (hg p)
        (fun x hx => liftedDerivative_zero_outside F p x (fun h => hx (hsupport h))) (hd p)

theorem PeriodicSmoothJetTransportStatement_holds :
    Contrib.WSFK01.PeriodicSmoothJetTransportStatement := by
  intro N C L B hgeometry σ
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact map_smoothJet B hgeometry σ z hz
  · exact fun u hu => smoothJet_preimage B hgeometry σ u hu

end SFLean.Full.W.WSFK01
