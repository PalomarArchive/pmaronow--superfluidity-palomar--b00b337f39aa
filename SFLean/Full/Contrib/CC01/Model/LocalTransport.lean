module

public import SFLean.Full.Contrib.CC01.Model.Leaves
public import SFLean.W.LNX035.Exposure

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model
open SFLean.Full.NCRI

/-- Coordinate choices contain no probabilistic or analytic properties. -/
structure Coordinates (F : Family) where
  state : ∀ d, Local.Marked d.parameters ≃ (F d).seed.X
  exposure : ∀ d, Local.Exposed d.parameters ≃ (F d).seed.Exp

/-- A literal coordinate dictionary; the conditional kernel is the existing physical one. -/
def CoordinateStatement (F : Family) (C : Coordinates F) : Prop :=
  Local.PackageStatement → ∀ d, d.ready →
    Measurable (C.state d) ∧ Measurable (C.state d).symm ∧
    Measurable (C.exposure d) ∧ Measurable (C.exposure d).symm ∧
    (F d).seed.μ = (Local.markedSlab d.parameters).map (C.state d) ∧
    (∀ᵐ z ∂Local.markedSlab d.parameters, (F d).seed.exposed (C.state d z) =
      C.exposure d (Local.expose d.parameters z)) ∧
    (∀ E, (F d).seed.cond (C.exposure d E) =
      (Local.conditionalKernel d.parameters E).map (C.state d)) ∧
    ∀ z, (F d).project (C.state d z) = z.1.2.2

theorem markedSlab_first (p : Local.Parameters) :
    (Local.markedSlab p).map Prod.fst = Local.ordinarySlab p := by
  let κ : Kernel (Local.SlabSample p) (Local.Marked p) :=
    ⟨fun s => (Local.allocationLaw p s).map (fun L => (s,L)),
      SFLean.Full.W.LNX034.markedKernel_measurable p⟩
  change (κ ∘ₘ Local.ordinarySlab p).map Prod.fst = _
  rw [Measure.map_comp _ _ measurable_fst]
  have hk : κ.map Prod.fst = Kernel.id := by
    apply Kernel.ext
    intro s
    rw [Kernel.map_apply _ measurable_fst]
    change ((Local.allocationLaw p s).map (fun L => (s,L))).map Prod.fst = Measure.dirac s
    rw [Measure.map_map measurable_fst measurable_prodMk_left]
    letI := SFLean.Full.W.LNX034.allocationLaw_probability p s
    ext A hA
    change ((Local.allocationLaw p s).map (fun _ : Local.Allocation p => s)) A = _
    rw [Measure.map_apply measurable_const hA, Measure.dirac_apply' _ hA]
    by_cases hs : s ∈ A <;> simp [hs]
  rw [hk, Measure.id_comp]

theorem markedSlab_path (p : Local.Parameters) (hΩ : IsOpen p.Ω)
    (ht : (Local.delta p).val < p.temperature.val⁻¹) :
    (Local.markedSlab p).map (fun z => z.1.2.2) =
      slabLaw p.Ω p.N (Local.side p) (Local.r p) p.temperature (Local.delta p) := by
  have heq : (Local.markedSlab p).map (fun z => z.1.2.2) =
      ((Local.markedSlab p).map Prod.fst).map (fun s => s.2.2) :=
    (Measure.map_map (show Measurable (fun s : Local.SlabSample p => s.2.2) by fun_prop)
      measurable_fst).symm
  rw [heq, markedSlab_first]
  exact SFLean.Full.W.LNX034.ordinarySlab_path p hΩ ht

theorem coordinate_projection (F : Family) (C : Coordinates F)
    (hC : CoordinateStatement F C) : ProjectionStatement F := by
  intro hLocal d hd
  obtain ⟨hx, hxi, _, _, hμ, _, _, hproj⟩ := hC hLocal d hd
  have hp : Measurable (F d).project := by
    have heq : (F d).project = (fun z : Local.Marked d.parameters => z.1.2.2) ∘
        (C.state d).symm := by
      funext x
      obtain ⟨z, rfl⟩ := (C.state d).surjective x
      simpa using hproj z
    rw [heq]
    exact (measurable_fst.snd.snd).comp hxi
  refine ⟨hp, ?_⟩
  rw [hμ, Measure.map_map hp hx]
  have heq : (F d).project ∘ C.state d =
      (fun z : Local.Marked d.parameters => z.1.2.2) := funext hproj
  rw [heq]
  exact markedSlab_path d.parameters hd.2.1.1
    hd.2.2.2.2.2.2.2.2.2.1

theorem coordinate_markov (F : Family) (C : Coordinates F)
    (hC : CoordinateStatement F C) : ConditionalMarkovStatement F := by
  intro hLocal d hd
  obtain ⟨hx, _, _, _, _, _, hκ, _⟩ := hC hLocal d hd
  have hs := d.standing hd
  have hkernel : IsMarkovKernel (Local.conditionalKernel d.parameters) := by
    rcases hLocal with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩
    exact (h d.parameters hs).2
  constructor
  intro E
  obtain ⟨e, rfl⟩ := (C.exposure d).surjective E
  rw [hκ]
  exact (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2
    (hkernel.isProbabilityMeasure e)

theorem coordinate_disintegration (F : Family) (C : Coordinates F)
    (hC : CoordinateStatement F C) (hBorel : BorelCodingStatement F) :
    ConditionalConcentrationStatement F ∧ ConditionalCompositionStatement F := by
  have pointwise (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready) :
      (∀ᵐ E ∂(base d (F d)).ν, ∀ᵐ x ∂(F d).seed.cond E, (F d).seed.exposed x = E) ∧
      (base d (F d)).ν.bind (F d).seed.cond = (F d).seed.μ := by
    obtain ⟨hx, hxi, he, hei, hμ, hΦ, hκ, _⟩ := hC hLocal d hd
    let eX : Local.Marked d.parameters ≃ᵐ (F d).seed.X := ⟨C.state d, hx, hxi⟩
    let eE : Local.Exposed d.parameters ≃ᵐ (F d).seed.Exp := ⟨C.exposure d, he, hei⟩
    change (F d).seed.μ = (Local.markedSlab d.parameters).map eX at hμ
    change ∀ᵐ z ∂Local.markedSlab d.parameters,
      (F d).seed.exposed (eX z) = eE (Local.expose d.parameters z) at hΦ
    change ∀ E, (F d).seed.cond (eE E) =
      (Local.conditionalKernel d.parameters E).map eX at hκ
    have hexp := SFLean.Full.W.LNX035.measurable_expose d.parameters
    have hexp' : Measurable (F d).seed.exposed := (hBorel hLocal d hd).2.2.2.2.2
    have hν : (base d (F d)).ν = (Local.exposedLaw d.parameters).map eE := by
      change (F d).seed.μ.map (F d).seed.exposed = _
      rw [hμ, Measure.map_map hexp' eX.measurable, Local.exposedLaw,
        Measure.map_map eE.measurable hexp]
      exact Measure.map_congr hΦ
    have hdis : Local.markedSlab d.parameters =
        (Local.exposedLaw d.parameters).bind (Local.conditionalKernel d.parameters) ∧
        ∀ᵐ E ∂Local.exposedLaw d.parameters,
          ∀ᵐ z ∂Local.conditionalKernel d.parameters E, Local.expose d.parameters z = E := by
      rcases hLocal with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩
      exact h d.parameters (d.standing hd) hd.2.2.2.2.2.2.2.2.2.2
    have hΦfiber : ∀ᵐ E ∂Local.exposedLaw d.parameters,
        ∀ᵐ z ∂Local.conditionalKernel d.parameters E,
          (F d).seed.exposed (eX z) = eE (Local.expose d.parameters z) := by
      apply Measure.ae_ae_of_ae_comp
      rwa [← hdis.1]
    constructor
    · rw [hν]
      apply eE.measurableEmbedding.ae_map_iff.mpr
      filter_upwards [hdis.2, hΦfiber] with E hE hΦE
      rw [hκ]
      apply eX.measurableEmbedding.ae_map_iff.mpr
      filter_upwards [hE, hΦE] with z hz hΦz
      exact hΦz.trans (congrArg eE hz)
    · calc
        (base d (F d)).ν.bind (F d).seed.cond =
            (Local.exposedLaw d.parameters).bind
              (fun E => (F d).seed.cond (eE E)) := by
          change ((base d (F d)).ν).bind (F d).seed.cond = _
          rw [hν, Measure.bind, Measure.map_map (F d).seed.cond.measurable eE.measurable]
          rfl
        _ = (Local.exposedLaw d.parameters).bind
            (fun E => (Local.conditionalKernel d.parameters E).map eX) := by
          congr 1
          funext E
          exact hκ E
        _ = (((Local.conditionalKernel d.parameters).map eX) ∘ₘ
            Local.exposedLaw d.parameters) := by
          congr 1
          funext E
          exact (Kernel.map_apply _ eX.measurable E).symm
        _ = (Local.markedSlab d.parameters).map eX := by
          rw [← Measure.map_comp _ _ eX.measurable, ← hdis.1]
        _ = (F d).seed.μ := hμ.symm
  exact ⟨fun hLocal d hd => (pointwise hLocal d hd).1,
    fun hLocal d hd => (pointwise hLocal d hd).2⟩

theorem selected_sameCuts (p : Local.Parameters) (z w : Local.Marked p)
    (hz : Local.selected p z) (hw : Local.selected p w)
    (he : Local.expose p z = Local.expose p w) :
    sameCuts z.1.2.2 w.1.2.2 := by
  have hcut : z.1.1 = w.1.1 := congrArg (fun E : Local.Exposed p => E.1) he
  let σz : Equiv.Perm (Fin p.N) := Equiv.ofBijective z.1.2.1.val z.1.2.1.property
  let σw : Equiv.Perm (Fin p.N) := Equiv.ofBijective w.1.2.1.val w.1.2.1.property
  constructor
  · refine ⟨Equiv.refl _, ?_⟩
    intro i
    calc
      _ = z.1.1.1 i := (hz.2.1 i).1
      _ = w.1.1.1 i := congrArg (fun c : Local.Cuts p => c.1 i) hcut
      _ = _ := ((hw.2.1 i).1).symm
  · refine ⟨σz.trans σw.symm, ?_⟩
    intro i
    have hi : w.1.2.1.val (σw.symm (σz i)) = z.1.2.1.val i :=
      σw.apply_symm_apply (σz i)
    calc
      _ = z.1.1.2 (z.1.2.1.val i) := (hz.2.1 i).2
      _ = w.1.1.2 (w.1.2.1.val (σw.symm (σz i))) := by
        rw [hi]
        exact congrArg (fun c : Local.Cuts p => c.2 (z.1.2.1.val i)) hcut
      _ = _ := ((hw.2.1 (σw.symm (σz i))).2).symm

theorem coordinate_cuts (F : Family) (C : Coordinates F)
    (hC : CoordinateStatement F C) (hBorel : BorelCodingStatement F) : CutDictionaryStatement F := by
  intro hLocal d hd
  obtain ⟨hx, hxi, he, hei, hμ, hΦ, _, hproj⟩ := hC hLocal d hd
  let eX : Local.Marked d.parameters ≃ᵐ (F d).seed.X := ⟨C.state d, hx, hxi⟩
  letI : StandardBorelSpace (F d).seed.Exp := (hBorel hLocal d hd).2.2.1
  have hexp := (hBorel hLocal d hd).2.2.2.2.2
  let A : Set (Local.Marked d.parameters) := {z | Local.selected d.parameters z ∧
    (F d).seed.exposed (C.state d z) = C.exposure d (Local.expose d.parameters z)}
  have hA : MeasurableSet A := (SFLean.Full.W.LNX035.selected_borel d.parameters hd.2.1.1).inter
    (measurableSet_eq_fun (hexp.comp hx)
      (he.comp (SFLean.Full.W.LNX035.measurable_expose d.parameters)))
  let G : Set (F d).seed.X := eX '' A
  refine ⟨G, eX.measurableSet_image.mpr hA, ?_, ?_⟩
  · rw [hμ]
    apply eX.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [SFLean.Full.W.LNX034.markedSlab_selected d.parameters hd.2.1.1, hΦ]
      with z hz hΦz
    exact ⟨z, ⟨hz,hΦz⟩, rfl⟩
  · rintro x ⟨z,hz,rfl⟩ y ⟨w,hw,rfl⟩ hE
    have hEq : Local.expose d.parameters z = Local.expose d.parameters w := by
      apply (C.exposure d).injective
      exact hz.2.symm.trans (hE.trans hw.2)
    simpa only [eX, MeasurableEquiv.coe_mk, hproj] using
      selected_sameCuts d.parameters z w hz.1 hw.1 hEq

end SFLean.Full.Contrib.CC01.Model
