module

public import SFLean.Full.Contrib.CC01.Model.LocalTransport
public import SFLean.W.F2LTO025.RawLaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model
open SFLean.Full.NCRI

/-- Equality before normalization of the actual finite matching sum. -/
def RawMatchingStatement (F : Family) (C : Coordinates F) : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ᵐ E ∂Local.exposedLaw d.parameters,
    (Local.matchingRaw d.parameters E).map (C.state d) =
      SFLean.Full.W.F2LTO025.embeddedRaw (base d (F d)) (C.exposure d E)

theorem coordinate_exposure_law (F : Family) (C : Coordinates F)
    (hC : CoordinateStatement F C) (hBorel : BorelCodingStatement F) (hLocal : Local.PackageStatement)
    (d : Context) (hd : d.ready) :
    (base d (F d)).ν = (Local.exposedLaw d.parameters).map (C.exposure d) := by
  obtain ⟨hx,hxi,he,_,hμ,hΦ,_,_⟩ := hC hLocal d hd
  have hxm : Measurable (F d).seed.exposed := (hBorel hLocal d hd).2.2.2.2.2
  change (F d).seed.μ.map (F d).seed.exposed = _
  rw [hμ, Measure.map_map hxm hx, Local.exposedLaw,
    Measure.map_map he (SFLean.Full.W.LNX035.measurable_expose d.parameters)]
  exact Measure.map_congr hΦ

theorem matching_from_raw (F : Family) (C : Coordinates F)
    (hC : CoordinateStatement F C) (hBorel : BorelCodingStatement F) (hRows : RowCodingStatement F)
    (hRaw : RawMatchingStatement F C) :
    FiberMassStatement F ∧ ConditionalMatchingStatement F := by
  have pointwise (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
      ∀ᵐ E ∂(base d (F d)).ν,
        (0 < ((F d).seed.fiber E).Ξ ∧ ((F d).seed.fiber E).Ξ ≠ ⊤) ∧
        (F d).seed.cond E = (((F d).seed.fiber E).μE).map ((F d).seed.embed E) := by
    obtain ⟨hx,hxi,he,hei,_,_,hκ,_⟩ := hC hLocal d hd
    let eE : Local.Exposed d.parameters ≃ᵐ (F d).seed.Exp := ⟨C.exposure d,he,hei⟩
    have hpositive : ∀ᵐ E ∂Local.exposedLaw d.parameters,
        0 < Local.Xi d.parameters E ∧ Local.Xi d.parameters E < ⊤ := by
      rcases hLocal with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩
      exact h d.parameters (d.standing hd) hd.2.2.2.2.2.2.2.2.2.2
    have hversion : ∀ E, Local.conditionalKernel d.parameters E = Local.conditionalLaw d.parameters E := by
      rcases hLocal with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩
      exact (h d.parameters (d.standing hd)).1
    rw [coordinate_exposure_law F C hC hBorel hLocal d hd]
    apply eE.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hpositive, hRaw hLocal d hd] with E hpos hraw
    have hemb : Measurable ((base d (F d)).embed (C.exposure d E)) :=
      ((hRows hLocal d hd).2.1 (C.exposure d E)).2.2.2.2.2.1
    have hmass : Local.Xi d.parameters E = ((F d).seed.fiber (C.exposure d E)).Ξ := by
      calc
        Local.Xi d.parameters E =
            ((Local.matchingRaw d.parameters E).map (C.state d)) univ := by
          rw [Measure.map_apply hx MeasurableSet.univ, preimage_univ]
          rfl
        _ = SFLean.Full.W.F2LTO025.embeddedRaw (base d (F d)) (C.exposure d E) univ :=
          congrArg (fun ν => ν univ) hraw
        _ = _ := SFLean.Full.W.F2LTO025.embeddedRaw_univ _ _ hemb
    refine ⟨⟨hmass ▸ hpos.1, hmass ▸ hpos.2.ne⟩, ?_⟩
    change (F d).seed.cond (C.exposure d E) = _
    rw [hκ E, hversion E, Local.conditionalLaw, if_pos ⟨hpos.1.ne',hpos.2.ne⟩]
    change (normalize (Local.matchingRaw d.parameters E)).map (C.state d) = _
    rw [SFLean.Full.NCRI.normalize, Measure.map_smul _ hx.aemeasurable, hraw]
    change (Local.Xi d.parameters E)⁻¹ •
      SFLean.Full.W.F2LTO025.embeddedRaw (base d (F d)) (C.exposure d E) = _
    rw [hmass]
    exact (SFLean.Full.W.F2LTO025.map_fiber_law _ _ hemb).symm
  exact ⟨fun hLocal d hd => (pointwise hLocal d hd).mono fun _ h => h.1,
    fun hLocal d hd => (pointwise hLocal d hd).mono fun _ h => h.2⟩

end SFLean.Full.Contrib.CC01.Model
