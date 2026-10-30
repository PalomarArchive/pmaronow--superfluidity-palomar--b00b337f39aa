module

public import SFLean.W.FRONT202O.TorusJets

@[expose] public section

/-! The jet isometry of the torus carrier and its action on smooth cores and
closed form domains. -/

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
open SFLean.Full.W.THW007

/-- Componentwise transport of torus Hilbert jets. -/
def torusJetIso (L : OAI.HardSphere.Length) :
    HilbertJet (.torus L) 1 ≃ₗᵢ[ℂ] FormJet (PeriodicL2 (Direction 1) L) (Direction 1) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : Option (Direction 1) => torusScalarEquiv L)

/-- The same transport on product jets. -/
def torusJetMap (L : OAI.HardSphere.Length) :
    Jet (.torus L) 1 ≃L[ℂ] FormJet (PeriodicL2 (Direction 1) L) (Direction 1) :=
  (jetEquiv (.torus L) 1).symm.trans (torusJetIso L).toContinuousLinearEquiv

theorem torusJetMap_none (L : OAI.HardSphere.Length) (u : Jet (.torus L) 1) :
    (torusJetMap L u).ofLp none = torusScalarEquiv L u.1 := rfl

theorem torusJetMap_some (L : OAI.HardSphere.Length) (u : Jet (.torus L) 1)
    (p : Direction 1) :
    (torusJetMap L u).ofLp (some p) = torusScalarEquiv L (u.2 p) := rfl

theorem torusCore_forward (L : OAI.HardSphere.Length) (O : Set Point)
    (u : Jet (.torus L) 1)
    (hu : u ∈ smoothCore (.torus L) 0 1 (Contrib.RESID321.nativeRegion (.torus L) O) true) :
    torusJetMap L u ∈ periodicSmoothJets (Direction 1) L (flatRegion L O) := by
  have : Fact (0 < L.val) := ⟨L.property⟩
  rcases hu with ⟨f, hf, hp, -, hs, -, hm, hd, rfl⟩
  have hF : MemLp (flatFunction L f) 2 (periodicLaw (Direction 1) L) :=
    hm.comp_measurePreserving (repOne_preserving L)
  have hD : ∀ p, MemLp (periodicDerivative (Direction 1) L (flatFunction L f) p) 2
      (periodicLaw (Direction 1) L) := by
    intro p
    rw [flatFunction_derivative L hf hp p]
    exact (hd p).comp_measurePreserving (repOne_preserving L)
  refine ⟨flatFunction L f, flatFunction_smooth L hf hp,
    HasCompactSupport.of_compactSpace _, flatFunction_tsupport L O hp hs, hF, hD, ?_⟩
  apply PiLp.ext
  intro p
  cases p with
  | none => rfl
  | some p =>
    change torusScalarEquiv L ((hd p).toLp (derivative 1 f p)) =
      (hD p).toLp (periodicDerivative (Direction 1) L (flatFunction L f) p)
    rw [torusScalarEquiv_toLp]
    exact MemLp.toLp_congr _ _
      (Eventually.of_forall (congrFun (flatFunction_derivative L hf hp p).symm))

theorem torusCore_backward (L : OAI.HardSphere.Length) (O : Set Point)
    (v : FormJet (PeriodicL2 (Direction 1) L) (Direction 1))
    (hv : v ∈ periodicSmoothJets (Direction 1) L (flatRegion L O)) :
    ∃ u ∈ smoothCore (.torus L) 0 1 (Contrib.RESID321.nativeRegion (.torus L) O) true,
      torusJetMap L u = v := by
  rcases hv with ⟨F, hFs, -, hFsupp, hFm, hFd, rfl⟩
  let f : Config 1 → ℂ := F ∘ projOne L
  have hfs : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ ((fun x => F (periodicProject (Direction 1) L x)) ∘ uncurryCLM)
    exact hFs.comp uncurryCLM.contDiff
  have hp : periodic (.torus L) 1 f := by
    intro z X
    change F (periodicProject (Direction 1) L
      (UFK07S.liftEndpoint (Direction 1) L (curryEquiv.symm X) (fun q => z q.1 q.2))) =
      F (periodicProject (Direction 1) L (curryEquiv.symm X))
    rw [UFK07S.project_lift]
  have hderiv : ∀ p, derivative 1 f p =
      periodicDerivative (Direction 1) L F p ∘ projOne L := by
    intro p
    funext X
    change derivative 1 (fun Y => (fun x => F (periodicProject (Direction 1) L x))
      (curryEquiv.symm Y)) p X = _
    rw [derivative_comp_uncurry (hFs.differentiable (by simp))]
    exact (UFK07S.derivative_project F p (curryEquiv.symm X)).symm
  have hfm : MemLp f 2 (configLaw (.torus L) 1) :=
    hFm.comp_measurePreserving (projOne_preserving L)
  have hd : ∀ p, MemLp (derivative 1 f p) 2 (configLaw (.torus L) 1) := by
    intro p
    rw [hderiv p]
    exact (hFd p).comp_measurePreserving (projOne_preserving L)
  refine ⟨(hfm.toLp f, fun p => (hd p).toLp (derivative 1 f p)),
    ⟨f, hfs, hp, trivial, ?_, ?_, hfm, hd, rfl⟩, ?_⟩
  · intro X hX
    have h1 : projOne L X ∈ tsupport F :=
      tsupport_comp_subset_preimage F (continuous_projOne L) hX
    have h2 := (projOne_mem_flatRegion_iff L O X).mp (hFsupp h1)
    refine ⟨fun i => ?_, fun i k hik => absurd (Subsingleton.elim i k) hik⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact ⟨mem_univ _, h2⟩
  · intro _ π X
    have hπ : (fun i => X (π i)) = X := by
      funext i
      exact congrArg X (Subsingleton.elim _ _)
    rw [hπ]
  · apply PiLp.ext
    intro q
    cases q with
    | none =>
      change torusScalarEquiv L (hfm.toLp f) = hFm.toLp F
      rw [torusScalarEquiv_toLp]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun θ =>
        congrArg F (projOne_repOne L θ))
    | some p =>
      change torusScalarEquiv L ((hd p).toLp (derivative 1 f p)) =
        (hFd p).toLp (periodicDerivative (Direction 1) L F p)
      rw [torusScalarEquiv_toLp]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun θ => by
        change derivative 1 f p (repOne L θ) = _
        rw [hderiv p]
        exact congrArg (periodicDerivative (Direction 1) L F p) (projOne_repOne L θ))

theorem torusJetMap_smoothCore (L : OAI.HardSphere.Length) (O : Set Point) :
    torusJetMap L '' smoothCore (.torus L) 0 1
        (Contrib.RESID321.nativeRegion (.torus L) O) true =
      periodicSmoothJets (Direction 1) L (flatRegion L O) := by
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact torusCore_forward L O u hu
  · intro v hv
    exact torusCore_backward L O v hv

theorem torusJetMap_formDomain (L : OAI.HardSphere.Length) (O : Set Point) :
    torusJetMap L '' formDomain (.torus L) 0 1
        (Contrib.RESID321.nativeRegion (.torus L) O) true =
      periodicFormDomain (Direction 1) L (flatRegion L O) := by
  unfold formDomain periodicFormDomain
  exact ((torusJetMap L).toHomeomorph.image_closure _).trans
    (congrArg closure (torusJetMap_smoothCore L O))

end SFLean.Full.W.FRONT202O
