module

public import SFLean.W.PATH011.BridgeCore

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH011

open SFLean.Full.Defs.Paths

def reverseCoordinates (N : ℕ) (b : BridgeCoordinates N) : BridgeCoordinates N :=
  fun d => OAI.HardSphere.Wiener.bridgeReverse (b d)

theorem reverseCoordinates_preserving (N : ℕ) :
    MeasurePreserving (reverseCoordinates N) (coordinateLaw N) (coordinateLaw N) :=
  measurePreserving_pi _ _ (fun _ => OAI.HardSphere.Wiener.bridgeReverse_preserving)

def permuteCoordinates (N : ℕ) (π : Equiv.Perm (Fin N))
    (b : BridgeCoordinates N) : BridgeCoordinates N := fun d => b (π d.1, d.2)

theorem permuteCoordinates_preserving (N : ℕ) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (permuteCoordinates N π) (coordinateLaw N) (coordinateLaw N) := by
  have h := measurePreserving_piCongrLeft
    (fun _ : Direction N => OAI.HardSphere.Wiener.bridgeLaw)
    (π.symm.prodCongr (Equiv.refl (Fin 3)))
  convert h using 1 <;> try rfl
  funext b d
  simp [permuteCoordinates, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast]
  rfl

theorem period_mul_zero (L : Length) (k : ℤ) :
    ((L.val * (k : ℝ) : ℝ) : AddCircle L.val) = 0 := by
  rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

theorem projected_affine_reverse (N : ℕ) (L : Length) (β : Duration) (X Y : Start N)
    (k : Sector N) (b : BridgeCoordinates N) (t : Time) :
    projectedPath N L (affinePaths N β Y (liftedEndpoint N L X (-k))
      (reverseCoordinates N b)) t =
    projectedPath N L (affinePaths N β X (liftedEndpoint N L Y k) b)
      (OAI.HardSphere.Wiener.reverseTime t) := by
  ext i c
  change ((Y i c + t.val * (X i c + L.val * ((-k i c : ℤ) : ℝ) - Y i c) +
    Real.sqrt (2 * β.val) * b (i, c) (OAI.HardSphere.Wiener.reverseTime t) : ℝ) :
    AddCircle L.val) =
    ((X i c + (1 - t.val) * (Y i c + L.val * (k i c : ℝ) - X i c) +
    Real.sqrt (2 * β.val) * b (i, c) (OAI.HardSphere.Wiener.reverseTime t) : ℝ) :
    AddCircle L.val)
  rw [Int.cast_neg]
  have he : Y i c + t.val * (X i c + L.val * (-(k i c : ℝ)) - Y i c) +
      Real.sqrt (2 * β.val) * b (i, c) (OAI.HardSphere.Wiener.reverseTime t) =
      (X i c + (1 - t.val) * (Y i c + L.val * (k i c : ℝ) - X i c) +
      Real.sqrt (2 * β.val) * b (i, c) (OAI.HardSphere.Wiener.reverseTime t)) -
      L.val * (k i c : ℝ) := by ring
  rw [he, AddCircle.coe_sub, period_mul_zero, sub_zero]

theorem survivalMass_reverse (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Start N) (k : Sector N) :
    survivalMass N L a β X (liftedEndpoint N L Y k) =
      survivalMass N L a β Y (liftedEndpoint N L X (-k)) := by
  have hB : MeasurableSet {b | projectedPath N L
      (affinePaths N β Y (liftedEndpoint N L X (-k)) b) ∈ survives N L a} :=
    (survives_open N L a).measurableSet.preimage
      ((continuous_projectedPath N L).comp
        (continuous_affinePaths N β Y (liftedEndpoint N L X (-k)))).measurable
  unfold survivalMass
  rw [← (reverseCoordinates_preserving N).measure_preimage hB.nullMeasurableSet]
  congr 1
  ext b
  change (∀ t, _ ∈ allowed N L a) ↔ (∀ t, _ ∈ allowed N L a)
  simp_rw [projected_affine_reverse]
  constructor
  · intro h t
    exact h _
  · intro h t
    simpa only [OAI.HardSphere.Wiener.reverseTime_reverse] using
      h (OAI.HardSphere.Wiener.reverseTime t)

theorem allowed_permute (N : ℕ) (L : Length) (a : ℝ)
    (π : Equiv.Perm (Fin N)) (X : Configuration N L) :
    (fun i => X (π i)) ∈ allowed N L a ↔ X ∈ allowed N L a := by
  constructor
  · intro h i j hij
    simpa only [π.apply_symm_apply] using
      h (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  · intro h i j hij
    exact h (π i) (π j) (π.injective.ne hij)

theorem survivalMass_permute (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (π : Equiv.Perm (Fin N)) (X Y : Start N) :
    survivalMass N L a β (fun i => X (π i)) (fun i => Y (π i)) =
      survivalMass N L a β X Y := by
  have hB : MeasurableSet {b | projectedPath N L
      (affinePaths N β (fun i => X (π i)) (fun i => Y (π i)) b) ∈ survives N L a} :=
    (survives_open N L a).measurableSet.preimage
      ((continuous_projectedPath N L).comp
        (continuous_affinePaths N β (fun i => X (π i)) (fun i => Y (π i)))).measurable
  unfold survivalMass
  rw [← (permuteCoordinates_preserving N π).measure_preimage hB.nullMeasurableSet]
  congr 1
  ext b
  change (∀ t, (fun i => projectedPath N L (affinePaths N β X Y b) t (π i)) ∈
    allowed N L a) ↔ (∀ t, projectedPath N L (affinePaths N β X Y b) t ∈ allowed N L a)
  simp_rw [allowed_permute]

theorem endpointWeight_reverse (N : ℕ) (L : Length) (β : Duration)
    (X Y : Start N) (k : Sector N) :
    endpointWeight N β X (liftedEndpoint N L Y k) =
      endpointWeight N β Y (liftedEndpoint N L X (-k)) := by
  have he (i : Fin N) : liftedEndpoint N L X (-k) i - Y i =
      -(liftedEndpoint N L Y k i - X i) := by
    ext c
    simp [liftedEndpoint, integerVector]
    ring
  unfold endpointWeight
  apply Finset.prod_congr rfl
  intro i _
  rw [he]
  simp only [heatDensity, norm_neg]

theorem endpointWeight_permute (N : ℕ) (β : Duration)
    (π : Equiv.Perm (Fin N)) (X Y : Start N) :
    endpointWeight N β (fun i => X (π i)) (fun i => Y (π i)) =
      endpointWeight N β X Y := by
  exact Equiv.prod_comp π (fun i => ENNReal.ofReal (heatDensity β (Y i - X i)))

end SFLean.Full.W.PATH011
