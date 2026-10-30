module

public import SFLean.W.F2MAG001.Translation
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine
public import SFLean.W.OPW011.Geometry

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2MAG001
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Fix2.MAG

def liftAmbient (N : ℕ) : Operators.Lift N ≃L[ℝ] Operators.Ambient N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X => WithLp.toLp 2 (fun d => X d.1 d.2)
      invFun := fun X i c => X (i, c)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def ambientProjection (N : ℕ) (M : Length) (X : Operators.Ambient N) :
    Paths.Configuration N M := Operators.project N M ((liftAmbient N).symm X)

def canonicalAmbient (N : ℕ) (M : Length) (X : Paths.Configuration N M) :
    Operators.Ambient N := startAmbient (Paths.representative N M X)

def ambientCube (N : ℕ) (M : Length) : Set (Operators.Ambient N) :=
  {X | ambientStart X ∈ interiorCube N M}

theorem ambientCube_open (N : ℕ) (M : Length) : IsOpen (ambientCube N M) := by
  change IsOpen {X : Operators.Ambient N | ∀ i c, X (i, c) ∈ Ioo 0 M.val}
  simp only [setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun c =>
    isOpen_Ioo.preimage (by fun_prop)

theorem ambientProjection_continuous (N : ℕ) (M : Length) :
    Continuous (ambientProjection N M) :=
  (OAI.HardSphere.continuous_project N M).comp (liftAmbient N).symm.continuous

theorem ambientProjection_canonical (N : ℕ) (M : Length)
    (X : Paths.Configuration N M) : ambientProjection N M (canonicalAmbient N M X) = X := by
  let : Fact (0 < M.val) := ⟨M.property⟩
  funext i c
  exact AddCircle.coe_equivIco

theorem canonical_ambientProjection {N : ℕ} {M : Length} {X : Operators.Ambient N}
    (hX : X ∈ ambientCube N M) : canonicalAmbient N M (ambientProjection N M X) = X := by
  change startAmbient (Paths.representative N M
    (Paths.projectConfiguration N M (ambientStart X))) = X
  rw [representative_project_of_interior hX, startAmbient_ambientStart]

theorem canonical_mem_cube {N : ℕ} {M : Length} {X : Paths.Configuration N M}
    (hX : X ∈ cell N M) : canonicalAmbient N M X ∈ ambientCube N M := by
  obtain ⟨Y, hY, rfl⟩ := hX
  change ambientStart (startAmbient
    (Paths.representative N M (Paths.projectConfiguration N M Y))) ∈ interiorCube N M
  rw [representative_project_of_interior hY, ambientStart_startAmbient]
  exact hY

theorem canonical_continuousAt {N : ℕ} {M : Length} {X : Paths.Configuration N M}
    (hX : X ∈ cell N M) : ContinuousAt (canonicalAmbient N M) X := by
  let : Fact (0 < M.val) := ⟨M.property⟩
  obtain ⟨Y, hY, rfl⟩ := hX
  apply (PiLp.continuous_toLp 2 _).continuousAt.comp
  apply continuousAt_pi.mpr
  intro d
  change ContinuousAt (fun X : Paths.Configuration N M =>
    (AddCircle.equivIco M.val 0 (X d.1 d.2)).val) (Paths.projectConfiguration N M Y)
  have hne : (Y d.1 d.2 : AddCircle M.val) ≠ 0 := by
    intro hz
    have heq := (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (Ioo_subset_Ico_self (hY d.1 d.2))).mp hz
    exact (ne_of_gt (hY d.1 d.2).1) heq
  have hcoord : ContinuousAt (fun X : Paths.Configuration N M => X d.1 d.2)
      (Paths.projectConfiguration N M Y) :=
    ((continuous_apply d.2).comp (continuous_apply d.1)).continuousAt
  exact continuousAt_subtype_val.comp
    ((AddCircle.continuousAt_equivIco M.val 0 hne).comp_of_eq hcoord rfl)

theorem canonical_mem_domain {p : Problem} (hp : Valid p) {X : State p}
    (hX : X ∈ p.domain) : canonicalAmbient p.N p.M X ∈ euclideanDomain p := by
  refine ⟨canonical_mem_cube (hp.2.2.1 (subset_closure hX)), ?_⟩
  change ambientProjection p.N p.M (canonicalAmbient p.N p.M X) ∈ p.domain
  simpa only [ambientProjection_canonical] using hX

def forwardScalar (N : ℕ) (M : Length) (f : Operators.Ambient N → ℂ) :
    Paths.Configuration N M → ℂ := f ∘ canonicalAmbient N M

theorem forward_tsupport {N : ℕ} {M : Length} {f : Operators.Ambient N → ℂ}
    (hf : HasCompactSupport f) :
    tsupport (forwardScalar N M f) ⊆ ambientProjection N M '' tsupport f := by
  apply closure_minimal
  · intro X hX
    refine ⟨canonicalAmbient N M X, subset_tsupport _ hX, ?_⟩
    exact ambientProjection_canonical N M X
  · exact (hf.image (ambientProjection_continuous N M)).isClosed

theorem forward_compact {N : ℕ} {M : Length} {f : Operators.Ambient N → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (forwardScalar N M f) :=
  (hf.image (ambientProjection_continuous N M)).of_isClosed_subset
    (isClosed_tsupport _) (forward_tsupport hf)

theorem forward_supported {p : Problem} {f : Operators.Ambient p.N → ℂ}
    (hf : HasCompactSupport f) (hs : tsupport f ⊆ euclideanDomain p) :
    tsupport (forwardScalar p.N p.M f) ⊆ p.domain := by
  intro X hX
  obtain ⟨Y, hY, rfl⟩ := forward_tsupport hf hX
  exact (hs hY).2

theorem forward_smooth {N : ℕ} {M : Length} {f : Operators.Ambient N → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ ambientCube N M) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift N => forwardScalar N M f (Operators.project N M Y)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro Y
  by_cases hY : Operators.project N M Y ∈ ambientProjection N M '' tsupport f
  · obtain ⟨Z, hZ, hproj⟩ := hY
    let v := (liftAmbient N).symm Z - Y
    have heq : Y + v = (liftAmbient N).symm Z := by dsimp [v]; abel
    have hproj' (W : Operators.Lift N) :
        Operators.project N M (W + v) = Operators.project N M W := by
      change OAI.HardSphere.project N M (W + v) = OAI.HardSphere.project N M W
      rw [OAI.HardSphere.project_add, OAI.HardSphere.project_sub]
      change OAI.HardSphere.project N M W +
        (ambientProjection N M Z - Operators.project N M Y) = _
      rw [hproj, sub_self, add_zero]
    have hn : ∀ᶠ W in 𝓝 Y, liftAmbient N (W + v) ∈ ambientCube N M := by
      have hcont : Continuous (fun W : Operators.Lift N => liftAmbient N (W + v)) :=
        (liftAmbient N).continuous.comp (continuous_id.add continuous_const)
      have hz : liftAmbient N (Y + v) ∈ ambientCube N M := by
        rw [heq, ContinuousLinearEquiv.apply_symm_apply]
        exact hs hZ
      exact hcont.continuousAt.eventually ((ambientCube_open N M).mem_nhds hz)
    have hlocal : (fun W : Operators.Lift N =>
        forwardScalar N M f (Operators.project N M W)) =ᶠ[𝓝 Y]
        (fun W => f (liftAmbient N (W + v))) := by
      filter_upwards [hn] with W hW
      change f (canonicalAmbient N M (Operators.project N M W)) = _
      rw [← hproj' W]
      change f (canonicalAmbient N M (ambientProjection N M (liftAmbient N (W + v)))) = _
      rw [canonical_ambientProjection hW]
    exact ((hf.comp ((liftAmbient N).contDiff.comp
      (contDiff_id.add contDiff_const))).contDiffAt).congr_of_eventuallyEq hlocal
  · have hn : ∀ᶠ W in 𝓝 Y,
        Operators.project N M W ∉ ambientProjection N M '' tsupport f :=
      ((OAI.HardSphere.continuous_project N M).continuousAt.eventually
        ((hc.image (ambientProjection_continuous N M)).isClosed.isOpen_compl.mem_nhds hY))
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hn] with W hW
    exact image_eq_zero_of_notMem_tsupport (fun h => hW (forward_tsupport hc h))

end SFLean.Full.W.F2MAG001
