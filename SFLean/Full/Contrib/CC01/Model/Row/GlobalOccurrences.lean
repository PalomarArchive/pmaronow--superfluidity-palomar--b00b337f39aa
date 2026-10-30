module

public import SFLean.Full.Contrib.CC01.Model.Row.FiberOccurrences
public import SFLean.Full.Contrib.CC01.Model.Move.AcceptedAbsolute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI SFLean.Full.NCRI.Local SFLean.Surgery

theorem matching_integral_le (S : SFLean.SkeletonB.SurgeryModel) (hM : S.MatchingLaws)
    (f g : S.X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hle : ∀ᵐ E ∂S.ν,
      (∫⁻ x, f (S.embed E x) ∂(S.fiber E).μE) ≤
        ∫⁻ x, g (S.embed E x) ∂(S.fiber E).μE) :
    (∫⁻ x, f x ∂S.μ) ≤ ∫⁻ x, g x ∂S.μ := by
  rcases hM with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  letI := hκ
  have he : S.ν.bind S.cond = S.μ := by simpa only [hmap] using hdis.2
  rw [← he, Measure.lintegral_bind S.cond.aemeasurable hf.aemeasurable,
    Measure.lintegral_bind S.cond.aemeasurable hg.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [hle,hae] with E hE hcond
  rw [hcond.2, lintegral_map hf (hrows E).2.2.2.2.2.1,
    lintegral_map hg (hrows E).2.2.2.2.2.1]
  exact hE

def codedGroup (d : Context) (hs : standing d.parameters) (a : ℕ) (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞)
    (z : Concrete.Coordinates d.parameters × SFLean.Full.Routes.AreaSeed d.H) : ℝ≥0∞ :=
  let S := Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)
  if z.1.val.1 ∈ (SFLean.Full.Torus.canonicalModel S).good then
    Move.markedAct S a z.2 z.1 (codedRowSum d hs side f) else 0

theorem measurable_codedGroup (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready)
    (a : ℕ) (side : Bool) (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    Measurable (codedGroup d (d.standing hd) a side f) := by
  let hs := d.standing hd
  let S := Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)
  have hM := Move.seed_matching hLocal d hd
  have hr : ∀ B γ, MeasurableSet {Γ | S.router.route B Γ = γ} :=
    (Route.ready_coding d hd).2.2.2.1
  have htest := Move.measurable_markedAct S hM (Concrete.fiber_laws d hs _)
    (Concrete.embed_decode d.parameters) hr (codedRowSum d hs side f)
    (measurable_codedRowSum d hs side f hf) a
  have hB : MeasurableSet (SFLean.Full.Torus.canonicalModel S).good :=
    (Move.canonical_seed_laws hLocal d hd).1.1
  exact (htest.comp measurable_swap).ite
    (hB.preimage (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst))) measurable_const

theorem codedGroup_embed (d : Context) (hs : standing d.parameters)
    (E : Exposed d.parameters) (x : Concrete.LocalState d.parameters E)
    (a : ℕ) (Γ : SFLean.Full.Routes.AreaSeed d.H) (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞) :
    codedGroup d hs a side f (Concrete.embedState d.parameters E x,Γ) =
      if E ∈ (SFLean.Full.Torus.canonicalModel
        (Concrete.seed d hs (Concrete.stateEquiv d.parameters hs))).good then
        Move.markedSum (Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)) E a Γ
          (Concrete.embedState d.parameters E x) x (codedRowSum d hs side f) else 0 := by
  let S := Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)
  change (if E ∈ (SFLean.Full.Torus.canonicalModel S).good then
    Move.markedAct S a Γ (Concrete.embedState d.parameters E x) (codedRowSum d hs side f) else 0) = _
  split_ifs
  · exact Move.markedAct_embed S (fun _ _ => rfl) (Concrete.embedState_injective d.parameters)
      (Concrete.embed_decode d.parameters) E x a Γ _
  · rfl

theorem coded_group_bound (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready)
    (a : ℕ) (Γ : SFLean.Full.Routes.AreaSeed d.H) (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    let hs := d.standing hd
    let S := Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
      (∫⁻ x, codedGroup d hs a side f (x,Γ) ∂S.μ) ≤
      ∫⁻ x, codedGroup d hs a side (bridgeTest d.duration f) (x,Γ) ∂S.μ := by
  let hs := d.standing hd
  let S := Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)
  let T := SFLean.Full.Torus.canonicalModel S
  let μ : Measure (Concrete.Coordinates d.parameters) :=
    (markedSlab d.parameters).map (Concrete.stateEquiv d.parameters hs)
  have hfg : Measurable (fun x => codedGroup d hs a side f (x,Γ)) :=
    (measurable_codedGroup hLocal d hd a side f hf).comp (measurable_id.prodMk measurable_const)
  have hbg : Measurable (fun x => codedGroup d hs a side (bridgeTest d.duration f) (x,Γ)) :=
    (measurable_codedGroup hLocal d hd a side _ (measurable_bridgeTest d.duration f hf)).comp
      (measurable_id.prodMk measurable_const)
  change ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
      (∫⁻ x : Concrete.Coordinates d.parameters, codedGroup d hs a side f (x,Γ) ∂μ) ≤
    ∫⁻ x : Concrete.Coordinates d.parameters,
      codedGroup d hs a side (bridgeTest d.duration f) (x,Γ) ∂μ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply matching_integral_le S (Move.seed_matching hLocal d hd) _ _
    (measurable_const.mul hfg) hbg
  have hatt : ∀ᵐ E ∂S.ν, attained d.parameters E := by
    exact (Concrete.seed_marginal d hs).symm ▸ Concrete.exposed_attained hLocal d hd
  filter_upwards [hatt] with E hE
  change Exposed d.parameters at E
  change (∫⁻ x : Concrete.LocalState d.parameters E,
      ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
        codedGroup d hs a side f (Concrete.embedState d.parameters E x,Γ)
        ∂(Concrete.localFiber d.parameters E).μE) ≤
    ∫⁻ x : Concrete.LocalState d.parameters E,
      codedGroup d hs a side (bridgeTest d.duration f) (Concrete.embedState d.parameters E x,Γ)
        ∂(Concrete.localFiber d.parameters E).μE
  by_cases hgood : E ∈ T.good
  · have hc (ff : (R3 × R3) × Path → ℝ≥0∞) :
        (∫⁻ x : Concrete.LocalState d.parameters E,
          codedGroup d hs a side ff (Concrete.embedState d.parameters E x,Γ)
            ∂(Concrete.localFiber d.parameters E).μE) =
        ∫⁻ x : Concrete.LocalState d.parameters E,
          Move.markedSum S E a Γ (Concrete.embedState d.parameters E x) x
            (codedRowSum d hs side ff) ∂(Concrete.localFiber d.parameters E).μE := by
      apply lintegral_congr
      intro x
      exact (codedGroup_embed d hs E x a Γ side ff).trans (if_pos hgood)
    calc
      _ = ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
          (∫⁻ x, codedGroup d hs a side f (Concrete.embedState d.parameters E x,Γ)
            ∂(Concrete.localFiber d.parameters E).μE) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
          (∫⁻ x, Move.markedSum S E a Γ (Concrete.embedState d.parameters E x) x
            (codedRowSum d hs side f) ∂(Concrete.localFiber d.parameters E).μE) :=
        congrArg (ENNReal.ofReal (lowerRowMass d.choices.t.val/2) * ·) (hc f)
      _ ≤ ∫⁻ x, Move.markedSum S E a Γ (Concrete.embedState d.parameters E x) x
          (codedRowSum d hs side (bridgeTest d.duration f))
            ∂(Concrete.localFiber d.parameters E).μE :=
        fiber_occurrence_bound hLocal d hd E hE a Γ side f hf
      _ = _ := (hc (bridgeTest d.duration f)).symm
  · have hz (ff : (R3 × R3) × Path → ℝ≥0∞) (x : Concrete.LocalState d.parameters E) :
        codedGroup d hs a side ff (Concrete.embedState d.parameters E x,Γ) = 0 :=
      (codedGroup_embed d hs E x a Γ side ff).trans (if_neg hgood)
    have hl : (∫⁻ x : Concrete.LocalState d.parameters E,
        ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
          codedGroup d hs a side f (Concrete.embedState d.parameters E x,Γ)
            ∂(Concrete.localFiber d.parameters E).μE) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      exact Filter.Eventually.of_forall fun x => (congrArg
        (ENNReal.ofReal (lowerRowMass d.choices.t.val/2) * ·) (hz f x)).trans (mul_zero _)
    exact hl.le.trans bot_le

def codedIntensityTest (d : Context) (hs : standing d.parameters) (side : Bool)
    (f : (R3 × R3) × Path → ℝ≥0∞) : ℝ≥0∞ :=
  let S := Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)
  let μ : Measure (Concrete.Coordinates d.parameters) :=
    (markedSlab d.parameters).map (Concrete.stateEquiv d.parameters hs)
  let ν : Measure (SFLean.Full.Routes.AreaSeed d.H) := SFLean.Full.Routes.areaLaw d.H
  (S.m : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.Icc 1 S.m,
    ∫⁻ z, codedGroup d hs a side f z ∂μ.prod ν

theorem coded_intensity_bound (hLocal : Local.PackageStatement) (d : Context) (hd : d.ready)
    (side : Bool) (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
      codedIntensityTest d (d.standing hd) side f ≤
        codedIntensityTest d (d.standing hd) side (bridgeTest d.duration f) := by
  let hs := d.standing hd
  let S := Concrete.seed d hs (Concrete.stateEquiv d.parameters hs)
  let μ : Measure (Concrete.Coordinates d.parameters) :=
    (markedSlab d.parameters).map (Concrete.stateEquiv d.parameters hs)
  let ν : Measure (SFLean.Full.Routes.AreaSeed d.H) := SFLean.Full.Routes.areaLaw d.H
  rcases Move.seed_matching hLocal d hd with ⟨_,_,_,_,_,hν,hμ,_⟩
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := SFLean.Full.W.RTW063.areaLaw_probability d.H
  unfold codedIntensityTest
  rw [mul_left_comm, Finset.mul_sum]
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum
  intro a _
  change ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
      (∫⁻ z : Concrete.Coordinates d.parameters × SFLean.Full.Routes.AreaSeed d.H,
        codedGroup d hs a side f z ∂μ.prod ν) ≤
    ∫⁻ z : Concrete.Coordinates d.parameters × SFLean.Full.Routes.AreaSeed d.H,
      codedGroup d hs a side (bridgeTest d.duration f) z ∂μ.prod ν
  rw [lintegral_prod_symm _ (measurable_codedGroup hLocal d hd a side f hf).aemeasurable,
    lintegral_prod_symm _ (measurable_codedGroup hLocal d hd a side _
      (measurable_bridgeTest d.duration f hf)).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (fun Γ => coded_group_bound hLocal d hd a Γ side f hf)

end SFLean.Full.Contrib.CC01.Model.Row
