module

public import SFLean.W.FRONT202O.TorusRegion
public import SFLean.W.UFK07S.PeriodicGeometry

@[expose] public section

/-! Smooth periodic jets supported in the native torus region correspond to the
flat periodic smooth jets supported in `flatRegion`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.FRONT202O
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.BHYP
open SFLean.Full.Operators (makeJet scalar FormJet)

/-- The curry map as a continuous linear map. -/
def curryCLM : (Direction 1 → ℝ) →L[ℝ] Config 1 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun c =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Direction 1 => ℝ) (i, c)

/-- The uncurry map as a continuous linear map. -/
def uncurryCLM : Config 1 →L[ℝ] (Direction 1 → ℝ) :=
  ContinuousLinearMap.pi fun p =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) p.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => Fin 3 → ℝ) p.1)

theorem curryCLM_apply (x : Direction 1 → ℝ) : curryCLM x = curryEquiv x := rfl

theorem uncurryCLM_apply (X : Config 1) : uncurryCLM X = curryEquiv.symm X := rfl

theorem curryCLM_single (p : Direction 1) :
    curryCLM (Pi.single p 1) = Pi.single p.1 (Pi.single p.2 1) := by
  ext i c
  change (Pi.single p 1 : Direction 1 → ℝ) (i, c) = _
  by_cases hi : i = p.1 <;> by_cases hc : c = p.2 <;>
    simp [Prod.ext_iff, hi, hc]

theorem uncurryCLM_single (p : Direction 1) :
    uncurryCLM (Pi.single p.1 (Pi.single p.2 1)) = Pi.single p 1 := by
  ext q
  change (Pi.single p.1 (Pi.single p.2 1) : Config 1) q.1 q.2 = _
  by_cases hi : q.1 = p.1 <;> by_cases hc : q.2 = p.2 <;>
    simp [Pi.single_apply, Prod.ext_iff, hi, hc]

theorem fderiv_comp_curry {f : Config 1 → ℂ} (hf : Differentiable ℝ f)
    (x : Direction 1 → ℝ) (p : Direction 1) :
    fderiv ℝ (fun y => f (curryEquiv y)) x (Pi.single p 1) =
      derivative 1 f p (curryEquiv x) := by
  have hd := (hf (curryCLM x)).hasFDerivAt.comp x curryCLM.hasFDerivAt
  change fderiv ℝ (f ∘ curryCLM) x _ = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, curryCLM_single]
  rfl

theorem derivative_comp_uncurry {F : (Direction 1 → ℝ) → ℂ} (hF : Differentiable ℝ F)
    (X : Config 1) (p : Direction 1) :
    derivative 1 (fun Y => F (curryEquiv.symm Y)) p X =
      fderiv ℝ F (curryEquiv.symm X) (Pi.single p 1) := by
  have hd := (hF (uncurryCLM X)).hasFDerivAt.comp X uncurryCLM.hasFDerivAt
  change fderiv ℝ (F ∘ uncurryCLM) X _ = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, uncurryCLM_single]
  rfl

/-- Periodic functions are constant along lifts of the representative. -/
theorem periodic_lift_eq (L : OAI.HardSphere.Length) {f : Config 1 → ℂ}
    (hp : periodic (.torus L) 1 f) (x : Direction 1 → ℝ) :
    f (repOne L (periodicProject (Direction 1) L x)) = f (curryEquiv x) := by
  obtain ⟨k, hk⟩ := eq_lift_representative L x
  have he : curryEquiv x = fun i c => repOne L (periodicProject (Direction 1) L x) i c +
      L.val * ((fun i c => k (i, c)) i c : ℝ) := by
    conv_lhs => rw [hk]
    rfl
  rw [he, hp]

/-- The periodic function induced on the flat torus. -/
def flatFunction (L : OAI.HardSphere.Length) (f : Config 1 → ℂ) :
    Periodic (Direction 1) L → ℂ := f ∘ repOne L

theorem flatFunction_lift (L : OAI.HardSphere.Length) {f : Config 1 → ℂ}
    (hp : periodic (.torus L) 1 f) :
    (fun x => flatFunction L f (periodicProject (Direction 1) L x)) =
      fun x => f (curryEquiv x) :=
  funext fun x => periodic_lift_eq L hp x

theorem flatFunction_smooth (L : OAI.HardSphere.Length) {f : Config 1 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : periodic (.torus L) 1 f) :
    ContDiff ℝ ∞ (fun x => flatFunction L f (periodicProject (Direction 1) L x)) := by
  rw [flatFunction_lift L hp]
  exact hf.comp curryCLM.contDiff

theorem flatFunction_derivative (L : OAI.HardSphere.Length) {f : Config 1 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : periodic (.torus L) 1 f) (p : Direction 1) :
    periodicDerivative (Direction 1) L (flatFunction L f) p =
      derivative 1 f p ∘ repOne L := by
  funext θ
  unfold periodicDerivative
  rw [flatFunction_lift L hp, fderiv_comp_curry (hf.differentiable (by simp))]
  rfl

theorem flatFunction_tsupport (L : OAI.HardSphere.Length) (O : Set Point)
    {f : Config 1 → ℂ} (hp : periodic (.torus L) 1 f)
    (hs : tsupport f ⊆ allowed (.torus L) 0 1 (Contrib.RESID321.nativeRegion (.torus L) O)) :
    tsupport (flatFunction L f) ⊆ flatRegion L O := by
  intro θ hθ
  rw [mem_flatRegion_iff]
  let x := periodicRepresentative (Direction 1) L θ
  have hx : curryEquiv x ∈ tsupport f := by
    by_contra hnot
    let V : Set (Direction 1 → ℝ) := curryEquiv ⁻¹' (tsupport f)ᶜ
    have hV : IsOpen V := (isClosed_tsupport f).isOpen_compl.preimage curryCLM.continuous
    have hxV : x ∈ V := hnot
    have hW : IsOpen (periodicProject (Direction 1) L '' V) := periodicProject_isOpenMap L _ hV
    have hθW : θ ∈ periodicProject (Direction 1) L '' V :=
      ⟨x, hxV, UFK07S.project_representative θ⟩
    obtain ⟨θ', ⟨y, hyV, rfl⟩, hy⟩ :=
      mem_closure_iff.mp hθ _ hW hθW
    apply hyV
    apply subset_tsupport
    have hne : flatFunction L f (periodicProject (Direction 1) L y) ≠ 0 := hy
    rw [show flatFunction L f (periodicProject (Direction 1) L y) = f (curryEquiv y) from
      periodic_lift_eq L hp y] at hne
    exact hne
  exact ((hs hx).1 0).2

end SFLean.Full.W.FRONT202O
