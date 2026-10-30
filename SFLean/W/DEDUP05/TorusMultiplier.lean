module

public import SFLean.W.DEDUP05.TorusNormalization
public import OAI.Analysis.HardSphere.Geometry.FlattenLinear

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP05
open SFLean.Full.Thermal.Energy

theorem raw_eq_of_project_eq {n : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (hw : orbitalValid (.torus L) w) {X X' : Config n} {y y' : Point}
    (hX : OAI.HardSphere.project n L X = OAI.HardSphere.project n L X')
    (hy : (fun c => (y c : AddCircle L.val)) = (fun c => (y' c : AddCircle L.val))) :
    rawOrbital (.torus L) r w X y = rawOrbital (.torus L) r w X' y' := by
  have hwv : w.value y = w.value y' :=
    (quotientValue_project L w hw y).symm.trans
      ((congrArg (quotientValue L w) hy).trans (quotientValue_project L w hw y'))
  have hd (i : Fin n) : distance (.torus L) y (X i) = distance (.torus L) y' (X' i) := by
    change OAI.HardSphere.torusDistance L (fun c => (y c : AddCircle L.val))
      (OAI.HardSphere.project n L X i) = _
    rw [hy, hX]
    rfl
  simp only [rawOrbital, hwv, hd]

theorem mass_eq_of_project_eq {n : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (hw : orbitalValid (.torus L) w) {X X' : Config n}
    (hX : OAI.HardSphere.project n L X = OAI.HardSphere.project n L X') :
    fiberMass (.torus L) r w X = fiberMass (.torus L) r w X' := by
  apply integral_congr_ae
  exact Eventually.of_forall fun y => congrArg (fun t : ℝ => t^2)
    (raw_eq_of_project_eq L r w hw hX (y := y) rfl)

theorem normalized_eq_of_project_eq {n : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (hw : orbitalValid (.torus L) w) {X X' : Config n} {y y' : Point}
    (hX : OAI.HardSphere.project n L X = OAI.HardSphere.project n L X')
    (hy : (fun c => (y c : AddCircle L.val)) = (fun c => (y' c : AddCircle L.val))) :
    normalizedOrbital (.torus L) r w X y = normalizedOrbital (.torus L) r w X' y' := by
  unfold normalizedOrbital
  rw [raw_eq_of_project_eq L r w hw hX hy, mass_eq_of_project_eq L r w hw hX]

def quotientMultiplier (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital) (n : ℕ)
    (Z : OAI.HardSphere.Configuration (n+1) L) : ℂ :=
  (normalizedOrbital (.torus L) r w (OAI.HardSphere.representative n L (Fin.tail Z))
    (OAI.HardSphere.representative (n+1) L Z 0) : ℂ)

theorem quotientMultiplier_project (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (hw : orbitalValid (.torus L) w) (n : ℕ) (Y : Config (n+1)) :
    quotientMultiplier L r w n (OAI.HardSphere.project (n+1) L Y) =
      (normalizedOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ) := by
  apply congrArg Complex.ofReal
  apply normalized_eq_of_project_eq L r w hw
  · exact OAI.HardSphere.project_representative n L _
  · exact congrFun (OAI.HardSphere.project_representative (n+1) L
      (OAI.HardSphere.project (n+1) L Y)) 0

theorem quotientMultiplier_continuous (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (hw : orbitalValid (.torus L) w) (n : ℕ) : Continuous (quotientMultiplier L r w n) := by
  apply OAI.HardSphere.continuous_of_continuous_lift
  simp_rw [quotientMultiplier_project L r w hw n]
  exact Complex.continuous_ofReal.comp ((THW036.continuous_normalizedOrbital (.torus L) r w hw).comp
    ((continuous_pi fun i => continuous_apply i.succ).prodMk (continuous_apply 0)))

theorem flat_config_lipschitz (n : ℕ) : LipschitzWith 1
    (fun x : OAI.HardSphere.EuclideanConfiguration (Fin n) => fun i c => x (i,c)) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro c
  exact PiLp.norm_apply_le (X-Y) (i,c)

theorem quotientMultiplier_lipschitz_lift (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (hw : orbitalValid (.torus L) w) (n : ℕ) : ∃ K : ℝ≥0, LipschitzWith K
      (fun x : OAI.HardSphere.EuclideanConfiguration (Fin (n+1)) =>
        quotientMultiplier L r w n (OAI.HardSphere.euclideanProject L x)) := by
  obtain ⟨K,hK⟩ := normalized_lipschitz L r w hw n
  refine ⟨K, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  have he (x : OAI.HardSphere.EuclideanConfiguration (Fin (n+1))) :
      quotientMultiplier L r w n (OAI.HardSphere.euclideanProject L x) =
        (normalizedOrbital (.torus L) r w (Fin.tail (fun i c => x (i,c)))
          (fun c => x (0,c)) : ℂ) :=
    quotientMultiplier_project L r w hw n (fun i c => x (i,c))
  rw [he X, he Y, Complex.isometry_ofReal.dist_eq]
  exact (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (by simpa only [NNReal.coe_one, one_mul] using (flat_config_lipschitz (n+1)).dist_le_mul X Y)
    K.coe_nonneg)

theorem quotientMultiplier_clearance (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (hr : 0 < r) (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ Z : OAI.HardSphere.Configuration (n+1) L, (∃ i : Fin n,
      OAI.HardSphere.torusDistance L (Z 0) (Z i.succ) < r+δ) →
        quotientMultiplier L r w n Z = 0 := by
  refine ⟨r/10, by positivity, ?_⟩
  rintro Z ⟨i,hi⟩
  have hd : distance (.torus L) (OAI.HardSphere.representative (n+1) L Z 0)
      (OAI.HardSphere.representative n L (Fin.tail Z) i) =
        OAI.HardSphere.torusDistance L (Z 0) (Z i.succ) := by
    change OAI.HardSphere.torusDistance L
      (OAI.HardSphere.project (n+1) L (OAI.HardSphere.representative (n+1) L Z) 0)
      (OAI.HardSphere.project n L (OAI.HardSphere.representative n L (Fin.tail Z)) i) = _
    rw [OAI.HardSphere.project_representative, OAI.HardSphere.project_representative]
    rfl
  unfold quotientMultiplier
  rw [THW036.normalizedOrbital_eq_zero_of_near hr w _ _ i (by rw [hd]; linarith),
    Complex.ofReal_zero]

end SFLean.Full.W.DEDUP05
