module

public import SFLean.Full.Response.TranslationNodes
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Algebra.Support

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.WRX031
open SFLean.Full.Operators SFLean.Full.Defs SFLean.Full.Response

theorem circleLaw_eq (L : Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  change (Measure.map (fun x : ℝ => (x : AddCircle L.val))
    ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val))) = _
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem translation_preserves_law (N : ℕ) (L : Length) (z : R3) :
    MeasurePreserving (Paths.translate N L z) (torusLaw N L) (torusLaw N L) := by
  have hlaw : torusLaw N L = (MeasureSpace.volume : Measure (Configuration N L)) := by
    simp only [torusLaw, circleLaw_eq]
    rfl
  rw [hlaw]
  let : Fact (0 < L.val) := ⟨L.property⟩
  let : (MeasureSpace.volume : Measure (Torus L)).IsAddLeftInvariant := by
    rw [volume_pi]
    exact Measure.pi.isAddLeftInvariant _
  let : (MeasureSpace.volume : Measure (Configuration N L)).IsAddLeftInvariant := by
    rw [volume_pi]
    exact Measure.pi.isAddLeftInvariant _
  let : (MeasureSpace.volume : Measure (Configuration N L)).IsAddRightInvariant :=
    IsAddLeftInvariant.isAddRightInvariant
  exact measurePreserving_add_right (MeasureSpace.volume : Measure (Configuration N L))
    (fun _ c => (z c : AddCircle L.val))

theorem derivative_translate {N : ℕ} {L : Length}
    (f : Configuration N L → ℂ) (z : R3) (p : Direction N) :
    torusDerivative N L (fun X => f (Paths.translate N L z X)) p =
      fun X => torusDerivative N L f p (Paths.translate N L z X) := by
  funext X
  let v : Lift N := fun _ c => z c
  have hproject (Y : Lift N) :
      Paths.translate N L z (project N L Y) = project N L (Y + v) := by
    funext i c
    exact (map_add (QuotientAddGroup.mk' _) (Y i c) (v i c)).symm
  have hfun : (fun Y : Lift N => f (Paths.translate N L z (project N L Y))) =
      (fun Y => f (project N L (Y + v))) := funext fun Y => congrArg f (hproject Y)
  unfold torusDerivative
  rw [hfun, fderiv_comp_add_right (f := fun Y : Lift N => f (project N L Y))]
  apply congrArg (fun A : Lift N →L[ℝ] ℂ => A (Pi.single p.1 (Pi.single p.2 1)))
  apply OAI.HardSphere.fderiv_lift_eq
  change project N L (representative N L X + v) =
    project N L (representative N L (Paths.translate N L z X))
  rw [← hproject]
  change Paths.translate N L z (OAI.HardSphere.project N L
    (OAI.HardSphere.representative N L X)) =
    OAI.HardSphere.project N L
      (OAI.HardSphere.representative N L (Paths.translate N L z X))
  simp only [OAI.HardSphere.project_representative]

theorem smooth_translate {N : ℕ} {L : Length} {f : Configuration N L → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => f (project N L Y))) (z : R3) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift N => f (Paths.translate N L z (project N L Y))) := by
  have hproject (Y : Lift N) :
      Paths.translate N L z (project N L Y) = project N L (Y + fun _ c => z c) := by
    funext i c
    exact (map_add (QuotientAddGroup.mk' _) (Y i c) (z c)).symm
  simp_rw [hproject]
  exact hf.comp (contDiff_id.add contDiff_const)

theorem translate_allowed {N : ℕ} {L : Length} (a : ℝ) (z : R3)
    (X : Configuration N L) :
    Paths.translate N L z X ∈ torusAllowed N L a ↔ X ∈ torusAllowed N L a := by
  simp only [torusAllowed, Set.mem_ofPred_eq, torusDistance, Paths.translate, dist_add_right]

theorem support_translate {N : ℕ} {L : Length} {a : ℝ}
    {f : Configuration N L → ℂ} (hf : tsupport f ⊆ torusAllowed N L a) (z : R3) :
    tsupport (fun X => f (Paths.translate N L z X)) ⊆ torusAllowed N L a := by
  have hc : Continuous (Paths.translate N L z) := by
    change Continuous (fun X : Configuration N L => X + fun _ c => (z c : AddCircle L.val))
    exact continuous_id.add continuous_const
  intro X hX
  apply (translate_allowed a z X).mp
  exact hf (tsupport_comp_subset_preimage f hc hX)

theorem translate_toLp {N : ℕ} {L : Length}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (hU : IsTranslation U)
    (z : R3) {f : Configuration N L → ℂ} (hf : MemLp f 2 (torusLaw N L))
    (hg : MemLp (fun X => f (Paths.translate N L (-z) X)) 2 (torusLaw N L)) :
    U z (hf.toLp f) = hg.toLp (fun X => f (Paths.translate N L (-z) X)) := by
  apply Lp.ext
  exact (hU.1 z (hf.toLp f)).trans
    (((translation_preserves_law N L (-z)).quasiMeasurePreserving.ae_eq_comp
      hf.coeFn_toLp).trans hg.coeFn_toLp.symm)

theorem smooth_jet_translate_mem {N : ℕ} {L : Length} {a : ℝ}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (hU : IsTranslation U)
    (z : R3) {u : TorusJet N L} (hu : u ∈ torusSmoothJets N L a) :
    jetTranslate U z u ∈ torusSmoothJets N L a := by
  rcases hu with ⟨f, hfs, hfc, hfa, hfy, hf, hg, rfl⟩
  let g : Configuration N L → ℂ := fun X => f (Paths.translate N L (-z) X)
  have hgf : MemLp g 2 (torusLaw N L) :=
    hf.comp_measurePreserving (translation_preserves_law N L (-z))
  have hgg : ∀ p, MemLp (torusDerivative N L g p) 2 (torusLaw N L) := by
    intro p
    dsimp only [g]
    rw [derivative_translate]
    exact (hg p).comp_measurePreserving (translation_preserves_law N L (-z))
  refine ⟨g, smooth_translate hfs (-z), ?_, support_translate hfa (-z), ?_, hgf, hgg, ?_⟩
  · exact hfc.comp_homeomorph
      (Homeomorph.addRight (fun _ c => ((-z) c : AddCircle L.val)))
  · intro σ X
    exact hfy σ (Paths.translate N L (-z) X)
  · apply PiLp.ext
    intro p
    cases p with
    | none => exact translate_toLp U hU z hf hgf
    | some p =>
      change U z ((hg p).toLp _) = (hgg p).toLp _
      have hgp := (hg p).comp_measurePreserving (translation_preserves_law N L (-z))
      rw [translate_toLp U hU z (hg p) hgp]
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (fun X =>
        (congrFun (derivative_translate f (-z) p) X).symm)

theorem jetTranslate_neg_cancel {N : ℕ} {L : Length}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (hU : IsTranslation U)
    (z : R3) (u : TorusJet N L) :
    jetTranslate U (-z) (jetTranslate U z u) = u := by
  apply PiLp.ext
  intro p
  cases p with
  | none =>
    change U (-z) (U z (scalar u)) = scalar u
    rw [← hU.2.2.1, neg_add_cancel, hU.2.1]
  | some p =>
    change U (-z) (U z (gradient u p)) = gradient u p
    rw [← hU.2.2.1, neg_add_cancel, hU.2.1]

theorem SmoothJetTranslationStatement_holds :
    SFLean.Full.Response.SmoothJetTranslationStatement := by
  intro N L a U hU z u
  constructor
  · exact smooth_jet_translate_mem U hU z
  · intro hu
    have h := smooth_jet_translate_mem U hU (-z) hu
    rw [jetTranslate_neg_cancel U hU z u] at h
    exact h

end SFLean.Full.W.WRX031
