module

public import SFLean.W.SLX007.ChainGeometry
public import SFLean.W.SLW033.BridgeFacts
public import SFLean.W.SLW034.NullCuts
public import SFLean.W.SLW041.Loops
public import SFLean.W.SLW042.TwoSlabLaw

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

set_option backward.isDefEq.respectTransparency false

namespace SFLean.Full.W.SLX007
open SFLean.Full.Defs.Paths SFLean.Full.Slabs
open SFLean.Full.W.SLW050

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def cyclicProduct (G : Gas N X) {J : ℕ} (t : Fin J → Duration)
    (c : Fin J → Config N X) : Measure (Fin J → Slab N X) :=
  Measure.pi fun j => rawSlab G (t j) (c j, c (nextIndex j))

theorem measurable_foldPieces (G : Gas N X)
    (hb : ∀ s t, Measurable (fun p : Slab N X × Slab N X => binaryCat G s t p.1 p.2))
    {J : ℕ} (t : Fin J → Duration) : Measurable (foldPieces G t) := by
  cases J with
  | zero => exact measurable_const
  | succ n => exact measurable_foldSlabs G hb t

theorem measurable_cyclicProduct (G : Gas N X)
    (hm : ∀ s, Measurable (rawSlab G s))
    (hf : ∀ s c, IsFiniteMeasure (rawSlab G s c))
    {J : ℕ} (t : Fin J → Duration) : Measurable (cyclicProduct G t) := by
  letI : ∀ (j : Fin J) (c : Fin J → Config N X),
      IsFiniteMeasure (rawSlab G (t j) (c j,c (nextIndex j))) := fun j c => hf _ _
  exact measurable_finite_pi _ (fun j =>
    (hm _).comp ((measurable_pi_apply j).prodMk (measurable_pi_apply _)))

theorem cyclicProduct_cons (G : Gas N X) {n : ℕ} (t : Fin (n+1) → Duration)
    (Y : Config N X) (x : Fin n → Config N X) :
    cyclicProduct G t (Fin.cons Y x) = chainProduct G t x Y Y := by
  unfold cyclicProduct chainProduct
  congr 1
  funext j
  congr 2
  refine Fin.lastCases ?_ (fun k => ?_) j
  · have hn : nextIndex (Fin.last n) = 0 := by
      apply Fin.ext
      simp [nextIndex]
    simp [hn]
  · have hn : nextIndex k.castSucc = k.succ := by
      apply Fin.ext
      simp [nextIndex, Nat.mod_eq_of_lt (Nat.succ_lt_succ k.isLt)]
    simp [hn]

theorem cyclic_integral (G : Gas N X)
    (hm : ∀ s, Measurable (rawSlab G s))
    (hf : ∀ s c, IsFiniteMeasure (rawSlab G s c))
    (hb : ∀ s t, Measurable (fun p : Slab N X × Slab N X => binaryCat G s t p.1 p.2))
    [SigmaFinite (cutMeasure G)] (hD : ∀ᵐ Y ∂cutMeasure G, Y ∈ G.configurations)
    (hc : ∀ (s t : Duration) Y Z, Y ∈ G.configurations → Z ∈ G.configurations →
      (cutMeasure G).bind (fun U =>
        ((rawSlab G s (Y,U)).prod (rawSlab G t (U,Z))).map
          (fun p => binaryCat G s t p.1 p.2)) = rawSlab G (addDuration s t) (Y,Z))
    {J : ℕ} (hJ : 0 < J) (t : Fin J → Duration) (β : Duration)
    (ht : ∑ j, (t j).val = β.val) (f : Slab N X → ℝ≥0∞) (hF : Measurable f) :
    (∫⁻ c, ∫⁻ p, f (foldPieces G t p) ∂cyclicProduct G t c
      ∂Measure.pi (fun _ : Fin J => cutMeasure G)) =
        ∫⁻ Y, ∫⁻ d, f d ∂rawSlab G β (Y,Y) ∂cutMeasure G := by
  cases J with
  | zero => omega
  | succ n =>
    have htest : Measurable (fun c : Fin (n+1) → Config N X =>
        ∫⁻ p, f (foldPieces G t p) ∂cyclicProduct G t c) :=
      (Measure.measurable_lintegral (hF.comp (measurable_foldPieces G hb t))).comp
        (measurable_cyclicProduct G hm hf t)
    rw [lintegral_fin_cons (cutMeasure G) _ htest]
    simp_rw [cyclicProduct_cons]
    apply lintegral_congr_ae
    filter_upwards [hD] with Y hY
    change (∫⁻ x, ∫⁻ p, f (foldSlabs G t p) ∂chainProduct G t x Y Y
      ∂Measure.pi (fun _ : Fin n => cutMeasure G)) = _
    rw [chain_integral G hm hf hb hD hc t Y Y hY hY f hF]
    have he : chainDuration t = β := Subtype.ext ((chainDuration_val t).trans ht)
    rw [he]

theorem cat_law_at (G : Gas N X) [T2Space X] [SigmaFinite (cutMeasure G)]
    (hm : ∀ s, Measurable (rawSlab G s))
    (hf : ∀ s c, IsFiniteMeasure (rawSlab G s c))
    (hb : ∀ s t, Measurable (fun p : Slab N X × Slab N X => binaryCat G s t p.1 p.2))
    (hD : ∀ᵐ Y ∂cutMeasure G, Y ∈ G.configurations)
    (hc : ∀ (s t : Duration) Y Z, Y ∈ G.configurations → Z ∈ G.configurations →
      (cutMeasure G).bind (fun U =>
        ((rawSlab G s (Y,U)).prod (rawSlab G t (U,Z))).map
          (fun p => binaryCat G s t p.1 p.2)) = rawSlab G (addDuration s t) (Y,Z))
    (β δ : Duration) (hle : δ.val ≤ β.val)
    (hend : ∀ᵐ w ∂decomposedLaw G β δ, Compatible β δ w)
    (hB : G.law β = (G.Z β)⁻¹ •
      (cutMeasure G).bind (fun Y => rawSlab G β (Y,Y))) :
    (decomposedLaw G β δ).map (Cat G β δ) = G.law β := by
  letI : ∀ s c, IsFiniteMeasure (rawSlab G s c) := hf
  let F : Decomposed N X β δ → Slab N X := fun w => foldPieces G (slabDuration β δ) w.2
  have hF : Measurable F := (measurable_foldPieces G hb _).comp measurable_snd
  have heq : Cat G β δ =ᵐ[decomposedLaw G β δ] F := by
    filter_upwards [hend] with w hw
    exact (foldPieces_eq_cat G β δ hle w
      (SFLean.Full.W.SLW008.CatGluingStatement_holds N X G β δ hle schedule w hw)).symm
  rw [Measure.map_congr heq, hB]
  apply Measure.ext_of_lintegral
  intro f hfmeas
  have hfin : ∀ s c, kernelMass G s c ≠ ⊤ := fun s c => measure_ne_top _ _
  have hgraph := measurable_joint_rawProduct G hm hfin β δ
  have hdiag : Measurable (fun Y => rawSlab G β (Y,Y)) :=
    (hm β).comp (measurable_id.prodMk measurable_id)
  have htest : Measurable (fun w : Decomposed N X β δ => f (F w)) := hfmeas.comp hF
  rw [lintegral_map hfmeas hF, decomposedLaw, lintegral_smul_measure,
    Measure.lintegral_bind hgraph.aemeasurable htest.aemeasurable,
    lintegral_smul_measure, Measure.lintegral_bind hdiag.aemeasurable hfmeas.aemeasurable]
  congr 1
  simp only [lintegral_map htest measurable_prodMk_left, Function.comp_apply]
  have hJ : 0 < slabCount β δ := by
    have := (schedule β δ hle).1
    unfold slabCount
    omega
  exact cyclic_integral G hm hf hb hD hc hJ (slabDuration β δ) β
    (schedule β δ hle).2.2.2.1 f hfmeas

theorem cat_law : CatLawStatement := by
  constructor
  · intro N L a hs β δ hle
    haveI := SFLean.Full.W.SLW034.torus_cutMeasure_finite N L a
    have hmeas := SFLean.Full.W.SLW033.RawSlabMeasurableStatement_holds.1 N L a hs
    have hfinite := SFLean.Full.W.SLW033.RawSlabFiniteStatement_holds.1 N L a hs
    have hD := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).1.measurableSet
    apply cat_law_at (torusGas N L a) (fun s => (hmeas.2.2 s).1)
      (fun s c => ⟨(hfinite s c).lt_top⟩)
      (SFLean.Full.W.SLW042.binaryCatMeasurable.1 N L a hs)
      (ae_restrict_mem hD) (SFLean.Full.W.SLW042.TwoSlabLawStatement_holds.1 N L a hs)
      β δ hle (SFLean.Full.W.SLW010.EndpointSupportStatement_holds.1 N L a hs β δ hle)
      (SFLean.Full.W.SLW041.BoseBridgeFormulaStatement_holds.1 N L a hs β)
  · intro N L a Ω x₀ hs β δ hle
    haveI := SFLean.Full.W.SLW034.container_cutMeasure_sigmaFinite N L a Ω x₀
    have hmeas := SFLean.Full.W.SLW033.RawSlabMeasurableStatement_holds.2 N L a Ω x₀ hs
    have hfinite := SFLean.Full.W.SLW033.RawSlabFiniteStatement_holds.2 N L a Ω x₀ hs
    have hD :=
      (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hs.2.2.1).1.measurableSet
    apply cat_law_at (containerGas N L a Ω x₀) (fun s => (hmeas.2.2 s).1)
      (fun s c => ⟨(hfinite s c).lt_top⟩)
      (SFLean.Full.W.SLW042.binaryCatMeasurable.2 N L a Ω x₀ hs)
      (ae_restrict_mem hD) (SFLean.Full.W.SLW042.TwoSlabLawStatement_holds.2 N L a Ω x₀ hs)
      β δ hle (SFLean.Full.W.SLW010.EndpointSupportStatement_holds.2 N L a Ω x₀ hs β δ hle)
      (SFLean.Full.W.SLW041.BoseBridgeFormulaStatement_holds.2 N L a Ω x₀ hs β)

end SFLean.Full.W.SLX007
