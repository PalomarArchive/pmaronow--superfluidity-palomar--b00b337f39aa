module

public import SFLean.Full.Winding.MomentNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.PATH030
open SFLean.Full.Defs.Paths SFLean.Full.Winding

def signedConfiguration (N : ℕ) (L : Length) (S : SignedPermutation)
    (X : Configuration N L) : Configuration N L :=
  fun i => signedTorusPoint L S (X i)

def signedPath (N : ℕ) (L : Length) (S : SignedPermutation)
    (x : ConfigurationPath N L) : ConfigurationPath N L :=
  ⟨fun t => signedConfiguration N L S (x t), by
    unfold signedConfiguration signedTorusPoint
    apply continuous_pi; intro i
    apply continuous_pi; intro c
    split_ifs <;> fun_prop⟩

theorem continuous_signedAction (S : SignedPermutation) : Continuous (signedAction S) := by
  unfold signedAction
  fun_prop

theorem continuous_signedEuclideanPath (N : ℕ) (S : SignedPermutation) :
    Continuous (signedEuclideanPath N S) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time =>
    fun i => signedAction S (p.1 p.2 i))
  unfold signedAction
  fun_prop

theorem continuous_projectedPath (N : ℕ) (L : Length) : Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

theorem continuous_signedPath (N : ℕ) (L : Length) (S : SignedPermutation) :
    Continuous (signedPath N L S) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ConfigurationPath N L × Time =>
    signedConfiguration N L S (p.1 p.2))
  unfold signedConfiguration signedTorusPoint
  apply continuous_pi; intro i
  apply continuous_pi; intro c
  split_ifs <;> fun_prop

theorem measurable_signedSample (N : ℕ) (L : Length) (S : SignedPermutation) :
    Measurable (signedSample N L S) :=
  measurable_fst.prodMk ((continuous_signedPath N L S).measurable.comp measurable_snd)

theorem project_signed (N : ℕ) (L : Length) (S : SignedPermutation) (X : Start N) :
    projectConfiguration N L (fun i => signedAction S (X i)) =
      signedConfiguration N L S (projectConfiguration N L X) := by
  funext i c
  change (((if S.2 c then -1 else 1 : ℝ) * X i (S.1 c) : ℝ) : AddCircle L.val) = _
  cases h : S.2 c <;> simp [signedConfiguration, signedTorusPoint, projectConfiguration,
    project, h]

theorem projected_signedPath (N : ℕ) (L : Length) (S : SignedPermutation)
    (x : ContainerPath N) :
    projectedPath N L (signedEuclideanPath N S x) = signedPath N L S (projectedPath N L x) := by
  ext t i c
  exact congrFun (congrFun (project_signed N L S (x t)) i) c

def signedSector (N : ℕ) (S : SignedPermutation) : Sector N ≃ Sector N where
  toFun k i c := if S.2 c then -k i (S.1 c) else k i (S.1 c)
  invFun k i c := if S.2 (S.1.symm c) then -k i (S.1.symm c) else k i (S.1.symm c)
  left_inv k := by
    funext i c
    dsimp
    split_ifs <;> simp_all
  right_inv k := by
    funext i c
    dsimp
    split_ifs <;> simp_all

theorem signed_liftedEndpoint (N : ℕ) (L : Length) (S : SignedPermutation)
    (Y : Start N) (k : Sector N) :
    (fun i => signedAction S (liftedEndpoint N L Y k i)) =
      liftedEndpoint N L (fun i => signedAction S (Y i)) (signedSector N S k) := by
  ext i c
  change (if S.2 c then -1 else 1 : ℝ) *
      (Y i (S.1 c) + L.val * (k i (S.1 c) : ℝ)) =
    (if S.2 c then -1 else 1 : ℝ) * Y i (S.1 c) +
      L.val * ((if S.2 c then -k i (S.1 c) else k i (S.1 c) : ℤ) : ℝ)
  cases S.2 c <;> simp <;> ring

theorem signed_torusDistance (L : Length) (S : SignedPermutation) (x y : Torus L) :
    torusDistance L (signedTorusPoint L S x) (signedTorusPoint L S y) =
      torusDistance L x y := by
  have h (c : Fin 3) : dist (signedTorusPoint L S x c) (signedTorusPoint L S y c) =
      dist (x (S.1 c)) (y (S.1 c)) := by
    unfold signedTorusPoint
    cases S.2 c <;> simp
  simp only [torusDistance, h]
  exact congrArg Real.sqrt (Equiv.sum_comp S.1 (fun c => dist (x c) (y c) ^ 2))

theorem signed_allowed (N : ℕ) (L : Length) (a : ℝ) (S : SignedPermutation)
    (X : Configuration N L) :
    signedConfiguration N L S X ∈ allowed N L a ↔ X ∈ allowed N L a := by
  simp only [allowed, mem_ofPred_eq, signedConfiguration, signed_torusDistance]

theorem signed_survives (N : ℕ) (L : Length) (a : ℝ) (S : SignedPermutation)
    (x : ConfigurationPath N L) :
    signedPath N L S x ∈ survives N L a ↔ x ∈ survives N L a := by
  simp only [survives, mem_ofPred_eq, signedPath, ContinuousMap.coe_mk, signed_allowed]

end SFLean.Full.W.PATH030
