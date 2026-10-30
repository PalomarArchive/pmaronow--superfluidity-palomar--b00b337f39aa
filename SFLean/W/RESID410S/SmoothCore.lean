module

public import SFLean.W.RESID410S.Coordinates
public import SFLean.W.WSFK01.SmoothCore

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID410S
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

theorem smoothCore_to_donor (q : SUPT.Job) (J : ℕ)
    (z : Thermal.Sandwich.SectorJet (d := 3) (labelledGeometry q J) (uncoloured J))
    (hz : z ∈ Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
      (SUPT.torusCharts (SUPT.length q)) (uncoloured J)) :
    THW003.jetTransport J (SUPT.length q) (extendJet q J z) ∈
      Set.range (OAI.HardSphere.SmoothTest.jet
        (N := J) (L := SUPT.length q) (a := radius (energy q))) := by
  obtain ⟨f, hs, hc, hsup, hf, hg, rfl⟩ := hz
  have hf0 (x : Defs.Paths.Configuration J (SUPT.length q))
      (hx : x ∉ Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J)) :
      f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsup h))
  have hd0 (p : Direction J) (x : Defs.Paths.Configuration J (SUPT.length q))
      (hx : x ∉ Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J)) :
      Fix2.SAND.liftedDerivative (SUPT.torusCharts (SUPT.length q)) f p x = 0 :=
    WSFK01.liftedDerivative_zero_outside f p x (fun h => hx (hsup h))
  have hF : MemLp f 2 (labelledGeometry q J).law :=
    WSFK01.memLp_of_restrict_zero _ _ (labelledAllowed_measurable q J) f hf hf0
  have hgrad (p : Direction J) : MemLp
      (Fix2.SAND.liftedDerivative (SUPT.torusCharts (SUPT.length q)) f p)
      2 (labelledGeometry q J).law :=
    WSFK01.memLp_of_restrict_zero _ _ (labelledAllowed_measurable q J) _ (hg p) (hd0 p)
  have he (p : Direction J) :
      Fix2.SAND.liftedDerivative (SUPT.torusCharts (SUPT.length q)) f p =
        OAI.HardSphere.coordDerivative J (SUPT.length q) f p :=
    funext (liftedDerivative_eq J (SUPT.length q) f hs p)
  let D : OAI.HardSphere.SmoothTest J (SUPT.length q) (radius (energy q)) := {
    toFun := f
    smooth := hs.comp (regroup J).contDiff
    compact := hc
    support_allowed := by
      rw [labelledAllowed_eq,
        (Defs.Paths.OAIBridge.configuration_path_correspondence J (SUPT.length q)
          (radius (energy q))).1] at hsup
      exact hsup
    memLp := hF
    partial_memLp := fun p => by rw [← he p]; exact hgrad p }
  refine ⟨D, ?_⟩
  symm
  apply Prod.ext
  · exact extension_toLp q J f hf hF hf0
  · funext p
    change THW003.scalarTransport J (SUPT.length q)
      (labelledExtension q J ((hg p).toLp _)) =
        (D.partial_memLp p).toLp _
    rw [extension_toLp q J _ (hg p) (hgrad p) (hd0 p)]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun (he p)))

theorem donor_to_smoothCore (q : SUPT.Job) (J : ℕ)
    (D : OAI.HardSphere.SmoothTest J (SUPT.length q) (radius (energy q))) :
    ∃ z ∈ Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
        (SUPT.torusCharts (SUPT.length q)) (uncoloured J),
      THW003.jetTransport J (SUPT.length q) (extendJet q J z) = D.jet := by
  have hs : ContDiff ℝ ∞ (fun y : Fin J → Defs.Paths.R3 =>
      D.toFun (fun i => (SUPT.torusCharts (SUPT.length q)).project (y i))) :=
    D.smooth.comp (regroup J).symm.contDiff
  have he (p : Direction J) :
      Fix2.SAND.liftedDerivative (SUPT.torusCharts (SUPT.length q)) D.toFun p =
        OAI.HardSphere.coordDerivative J (SUPT.length q) D.toFun p :=
    funext (liftedDerivative_eq J (SUPT.length q) D.toFun hs p)
  have hsup : tsupport D.toFun ⊆
      Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J) := by
    rw [labelledAllowed_eq,
      (Defs.Paths.OAIBridge.configuration_path_correspondence J (SUPT.length q)
        (radius (energy q))).1]
    exact D.support_allowed
  have hf : MemLp D.toFun 2 ((labelledGeometry q J).law.restrict
      (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))) :=
    D.memLp.restrict _
  have hg (p : Direction J) : MemLp
      (Fix2.SAND.liftedDerivative (SUPT.torusCharts (SUPT.length q)) D.toFun p) 2
      ((labelledGeometry q J).law.restrict
        (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))) := by
    rw [he p]
    exact (D.partial_memLp p).restrict _
  let z : Thermal.Sandwich.SectorJet (d := 3) (labelledGeometry q J) (uncoloured J) :=
    WithLp.toLp 2 (fun p => match p with
      | none => hf.toLp D.toFun
      | some p => (hg p).toLp _)
  have hz : z ∈ Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
      (SUPT.torusCharts (SUPT.length q)) (uncoloured J) := by
    refine ⟨D.toFun, hs, D.compact, hsup, hf, hg, ?_⟩
    apply PiLp.ext
    intro p
    cases p <;> rfl
  refine ⟨z, hz, ?_⟩
  apply Prod.ext
  · exact extension_toLp q J _ hf D.memLp
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsup h)))
  · funext p
    have hgfull : MemLp
        (Fix2.SAND.liftedDerivative (SUPT.torusCharts (SUPT.length q)) D.toFun p)
        2 (labelledGeometry q J).law := by rw [he p]; exact D.partial_memLp p
    change THW003.scalarTransport J (SUPT.length q)
      (labelledExtension q J ((hg p).toLp _)) = (D.partial_memLp p).toLp _
    rw [extension_toLp q J _ (hg p) hgfull
      (fun x hx => WSFK01.liftedDerivative_zero_outside D.toFun p x
        (fun h => hx (hsup h)))]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun (he p)))

theorem extendJet_smoothCore (q : SUPT.Job) (J : ℕ) :
    extendJet q J '' Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
        (SUPT.torusCharts (SUPT.length q)) (uncoloured J) =
      smoothCore (energy q).geometry (radius (energy q)) J univ false := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    have h := smoothCore_to_donor q J z hz
    rw [← THW003.jetTransport_smoothCore] at h
    obtain ⟨v, hv, he⟩ := h
    exact (THW003.jetTransport J (SUPT.length q)).injective he ▸ hv
  · intro v hv
    obtain ⟨D, hD⟩ := THW003.smoothCore_to_donor hv
    obtain ⟨z, hz, he⟩ := donor_to_smoothCore q J D
    exact ⟨z, hz, (THW003.jetTransport J (SUPT.length q)).injective (he.trans hD)⟩

theorem extendJet_formDomain (q : SUPT.Job) (J : ℕ) :
    extendJet q J '' closure (Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
        (SUPT.torusCharts (SUPT.length q)) (uncoloured J)) =
      formDomain (energy q).geometry (radius (energy q)) J univ false := by
  change _ = closure _
  rw [Fix2.MAG.image_closure_of_inverse_on (extendJet q J) (restrictJet q J) _
    (continuous_extendJet q J) (continuous_restrictJet q J)
    (fun z _ => restrict_extendJet q J z), extendJet_smoothCore]

end SFLean.Full.W.RESID410S
