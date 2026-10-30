module

public import SFLean.W.ARM1801.NormalizedRegularity

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.ARM1801

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ARM1801

theorem raw_orbital_project_congr {j : ℕ} {L : OAI.HardSphere.Length}
    (r : ℝ) (w : Orbital) {X Z : Config j} {y z : Point}
    (hX : OAI.HardSphere.project j L X = OAI.HardSphere.project j L Z)
    (hy : (fun c => (y c : AddCircle L.val)) = (fun c => (z c : AddCircle L.val)))
    (hw : w.value y = w.value z) :
    rawOrbital (.torus L) r w X y = rawOrbital (.torus L) r w Z z := by
  have hd (i : Fin j) : distance (.torus L) y (X i) = distance (.torus L) z (Z i) := by
    change OAI.HardSphere.torusDistance L (fun c => (y c : AddCircle L.val))
      (fun c => (X i c : AddCircle L.val)) = OAI.HardSphere.torusDistance L
        (fun c => (z c : AddCircle L.val)) (fun c => (Z i c : AddCircle L.val))
    rw [hy, show (fun c => (X i c : AddCircle L.val)) =
      (fun c => (Z i c : AddCircle L.val)) from congrFun hX i]
  simp only [rawOrbital, hw, hd]

theorem fiber_mass_project_congr {j : ℕ} {L : OAI.HardSphere.Length}
    (r : ℝ) (w : Orbital) {X Z : Config j}
    (hX : OAI.HardSphere.project j L X = OAI.HardSphere.project j L Z) :
    fiberMass (.torus L) r w X = fiberMass (.torus L) r w Z := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y =>
    congrArg (fun x : ℝ => x^2) (raw_orbital_project_congr r w hX rfl rfl)

theorem insertion_multiplier_periodic {j : ℕ} {L : OAI.HardSphere.Length}
    (r : ℝ) (w : Orbital) (hw : orbitalValid (.torus L) w) :
    periodic (.torus L) (j+1) (insertionMultiplier (.torus L) r w) := by
  intro z Y
  let Z : Config (j+1) := fun i c => Y i c + L.val * (z i c : ℝ)
  have hp := SFLean.Full.W.THW003.project_period (j+1) L z Y
  have ht : OAI.HardSphere.project j L (Fin.tail Z) =
      OAI.HardSphere.project j L (Fin.tail Y) := by
    funext i
    exact congrFun hp i.succ
  have hhead : (fun c => (Z 0 c : AddCircle L.val)) =
      (fun c => (Y 0 c : AddCircle L.val)) := congrFun hp 0
  have hraw := raw_orbital_project_congr r w ht hhead (hw.2.1 (z 0) (Y 0))
  have hmass := fiber_mass_project_congr r w ht
  change (normalizedOrbital (.torus L) r w (Fin.tail Z) (Z 0) : ℂ) = _
  simp only [normalizedOrbital, hraw, hmass, insertionMultiplier]

def quotientMultiplier {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (Z : OAI.HardSphere.Configuration (j+1) L) : ℂ :=
  insertionMultiplier (.torus L) r w (OAI.HardSphere.representative (j+1) L Z)

theorem quotientMultiplier_project {j : ℕ} {L : OAI.HardSphere.Length}
    (r : ℝ) (w : Orbital) (hw : orbitalValid (.torus L) w) (Y : Config (j+1)) :
    quotientMultiplier L r w (OAI.HardSphere.project (j+1) L Y) =
      insertionMultiplier (.torus L) r w Y :=
  SFLean.Full.W.THW003.periodic_descent (insertion_multiplier_periodic r w hw) Y

theorem quotientMultiplier_derivative {j : ℕ} {L : OAI.HardSphere.Length}
    (r : ℝ) (w : Orbital) (hw : orbitalValid (.torus L) w)
    (p : Direction (j+1)) (Y : Config (j+1)) :
    SFLean.Full.Operators.torusDerivative (j+1) L (quotientMultiplier L r w) p
      (OAI.HardSphere.project (j+1) L Y) =
        derivative (j+1) (insertionMultiplier (.torus L) r w) p Y := by
  change OAI.HardSphere.coordDerivative (j+1) L (quotientMultiplier L r w) p _ = _
  rw [OAI.HardSphere.coordDerivative_project]
  have he : (fun Y : Config (j+1) => quotientMultiplier L r w
      (OAI.HardSphere.project (j+1) L Y)) = insertionMultiplier (.torus L) r w :=
    funext (quotientMultiplier_project r w hw)
  rw [he]
  rfl

theorem quotientMultiplier_lift_lipschitz {j : ℕ} {L : OAI.HardSphere.Length}
    {r : ℝ} (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.torus L) w) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (j+1) =>
      quotientMultiplier L r w (OAI.HardSphere.project (j+1) L Y)) := by
  obtain ⟨K, hK⟩ := NormalizedMultiplierLipschitzStatement_holds L r w j hr hw
  exact ⟨K, by simpa only [quotientMultiplier_project r w hw] using hK⟩

end SFLean.Full.W.ARM1801
