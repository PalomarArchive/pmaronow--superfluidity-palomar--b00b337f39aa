module

public import SFLean.Full.Operators.Foundation
public import OAI.Analysis.HardSphere.Geometry.FirstVariation
public import OAI.Analysis.HardSphere.Cutoffs.SmoothCutoff

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW009
open SFLean.Full.Operators

theorem realLebesgue_eq :
    realLebesgue = (MeasureSpace.volume : Measure ℝ) := rfl

theorem circleLaw_eq (L : Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  unfold circleLaw
  rw [realLebesgue_eq, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq (N : ℕ) (L : Length) :
    torusLaw N L = (MeasureSpace.volume : Measure (Configuration N L)) := by
  simp only [torusLaw, circleLaw_eq]
  rfl

theorem torusPermute_measurePreserving {N : ℕ} {L : Length}
    (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (torusPermute (L := L) σ) (torusLaw N L) (torusLaw N L) := by
  letI : IsFiniteMeasure (circleLaw L) := by rw [circleLaw_eq]; infer_instance
  have h := measurePreserving_piCongrLeft
    (fun _ : Fin N => Measure.pi (fun _ : Fin 3 => circleLaw L)) σ.symm
  convert h using 1
  · funext X i
    simp [torusPermute, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  · rfl
  · rfl

def torusPullback {N : ℕ} {L : Length} (σ : Equiv.Perm (Fin N)) :
    TorusL2 N L →L[ℂ] TorusL2 N L :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (torusPermute_measurePreserving σ)).toContinuousLinearMap

theorem torusPullback_ae {N : ℕ} {L : Length} (σ : Equiv.Perm (Fin N))
    (f : TorusL2 N L) :
    torusPullback σ f =ᵐ[torusLaw N L] fun X => f (torusPermute σ X) :=
  Lp.coeFn_compMeasurePreserving f (torusPermute_measurePreserving σ)

def outsideMultiplier (N : ℕ) (L : Length) (a : ℝ)
    (h : IsOpen (torusAllowed N L a)) : TorusL2 N L →L[ℂ] TorusL2 N L :=
  OAI.L2Multiplier.clm ((torusAllowed N L a)ᶜ.indicator (fun _ => (1 : ℂ)))
    ((memLp_top_const (1 : ℂ)).indicator h.measurableSet.compl)

theorem outsideMultiplier_eq_zero_iff {N : ℕ} {L : Length} {a : ℝ}
    (h : IsOpen (torusAllowed N L a)) (f : TorusL2 N L) :
    outsideMultiplier N L a h f = 0 ↔
      ∀ᵐ X ∂torusLaw N L, X ∉ torusAllowed N L a → f X = 0 := by
  have hc := OAI.L2Multiplier.coe_clm
    ((torusAllowed N L a)ᶜ.indicator (fun _ => (1 : ℂ)))
    ((memLp_top_const (1 : ℂ)).indicator h.measurableSet.compl) f
  change outsideMultiplier N L a h f =ᵐ[torusLaw N L] _ at hc
  constructor
  · intro hz
    filter_upwards [hc, Lp.coeFn_zero ℂ 2 (torusLaw N L)] with X hX h0
    rw [hz, h0] at hX
    intro hnot
    simpa [hnot] using hX.symm
  · intro hz
    apply Lp.ext
    filter_upwards [hc, hz, Lp.coeFn_zero ℂ 2 (torusLaw N L)] with X hX hzero h0
    rw [hX, h0]
    by_cases hmem : X ∈ torusAllowed N L a
    · simp [hmem]
    · simp [hmem, hzero hmem]

def torusPhysicalModule (N : ℕ) (L : Length) (a : ℝ)
    (h : IsOpen (torusAllowed N L a)) : Submodule ℂ (TorusL2 N L) :=
  (outsideMultiplier N L a h).ker ⊓
    ⨅ σ : Equiv.Perm (Fin N), (torusPullback (L := L) σ -
      ContinuousLinearMap.id ℂ (TorusL2 N L)).ker

theorem mem_torusPhysicalModule {N : ℕ} {L : Length} {a : ℝ}
    (h : IsOpen (torusAllowed N L a)) (f : TorusL2 N L) :
    f ∈ torusPhysicalModule N L a h ↔ f ∈ torusPhysical N L a := by
  simp only [torusPhysicalModule, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  change (outsideMultiplier N L a h f = 0 ∧ ∀ σ : Equiv.Perm (Fin N),
    torusPullback σ f - f = 0) ↔
    (_ ∧ ∀ σ : Equiv.Perm (Fin N), _)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    sub_eq_zero, outsideMultiplier_eq_zero_iff]
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨hs, fun σ => ?_⟩
    have hc := torusPullback_ae σ f
    rw [hf σ] at hc
    exact hc.symm
  · rintro ⟨hs, hf⟩
    exact ⟨hs, fun σ => Lp.ext ((torusPullback_ae σ f).trans (hf σ))⟩

theorem isClosed_torusPhysical {N : ℕ} {L : Length} {a : ℝ}
    (h : IsOpen (torusAllowed N L a)) : IsClosed (torusPhysical N L a) := by
  have he : torusPhysical N L a = (torusPhysicalModule N L a h : Set _) := by
    ext f
    exact (mem_torusPhysicalModule h f).symm
  rw [he]
  simp only [torusPhysicalModule, Submodule.coe_inf, Submodule.coe_iInf]
  exact (outsideMultiplier N L a h).isClosed_ker.inter
    (isClosed_iInter fun σ =>
      (torusPullback (L := L) σ - ContinuousLinearMap.id ℂ (TorusL2 N L)).isClosed_ker)

end SFLean.Full.W.OPW009
