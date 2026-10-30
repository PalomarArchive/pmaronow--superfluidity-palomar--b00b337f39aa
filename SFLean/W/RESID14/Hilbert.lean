module

public import SFLean.Full.Contrib.RESID14.Coordinates
public import SFLean.W.THX006.Covariance
public import SFLean.W.SDX035.Basis
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

noncomputable section
open Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID14
open SFLean.Full.Entropy SFLean.Full.Contrib.RESID14

theorem countable_embedding (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] :
    Nonempty (E →ₗᵢ[ℂ] Hilbert (ℕ × ℕ)) := by
  classical
  obtain ⟨A, a, _⟩ := exists_hilbertBasis ℂ E
  let := THX006.hilbertBasis_index_countable a
  obtain ⟨f, hf⟩ := exists_injective_nat A
  let e : A → ℕ × ℕ := fun i => (f i, 0)
  have he : Function.Injective e := fun i j h => hf (congrArg Prod.fst h)
  have h := (coordinateBasis (ℕ × ℕ)).orthonormal.comp e he
  exact ⟨h.orthogonalFamily.linearIsometry.comp a.repr.toLinearIsometry⟩

def finiteSingle {A H : Type*} [Fintype A] [DecidableEq A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a : A) :
    H →ₗᵢ[ℂ] PiLp 2 (fun _ : A => H) where
  toFun := fun x : H => PiLp.single (β := fun _ : A => H) 2 a x
  map_add' x y := by
    change PiLp.single (β := fun _ : A => H) 2 a (x+y) =
      PiLp.single 2 a x + PiLp.single 2 a y
    exact PiLp.single_add 2 a
  map_smul' z x := by
    apply PiLp.ext
    intro i
    change (Pi.single a (z • x) : A → H) i = z • (Pi.single a x : A → H) i
    by_cases hi : i = a <;> simp only [Pi.single_apply, hi, ite_true, ite_false, smul_zero]
  norm_map' x := by
    change ‖PiLp.single (β := fun _ : A => H) 2 a x‖ = ‖x‖
    exact PiLp.norm_single 2 (fun _ : A => H) a x

abbrev RegisterSpace (k : ℕ) := PiLp 2 (fun _ : Fin k × Bool => Hilbert (ℕ × ℕ))

def registerProjection {k : ℕ} (j : Fin k) : RegisterSpace k →L[ℂ] RegisterSpace k :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun p : Fin k × Bool =>
      if p.1 = j then PiLp.proj 2 _ p else 0)

theorem registerProjection_apply {k : ℕ} (j : Fin k) (x : RegisterSpace k)
    (p : Fin k × Bool) : registerProjection j x p = if p.1 = j then x p else 0 := by
  classical
  by_cases hp : p.1 = j <;> simp [registerProjection, hp]

theorem registerProjection_orthogonal (k : ℕ) : OrthogonalSectors (@registerProjection k) := by
  classical
  refine ⟨fun j => ⟨?_, ?_⟩, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.1 = j <;> simp [registerProjection_apply, hp]
  · apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro p
    by_cases hp : p.1 = j <;>
      simp [registerProjection_apply, hp]
  · intro i j hij
    ext x p
    by_cases hi : p.1 = i
    · simp [registerProjection_apply, hi, hij]
    · simp [registerProjection_apply, hi]
  · ext x p
    simp [registerProjection_apply]

theorem register_equiv (k : ℕ) (hk : 0 < k) :
    Nonempty (RegisterSpace k ≃ₗᵢ[ℂ] Hilbert ℕ) := by
  classical
  let A := Fin k × Bool
  let : Nonempty A := ⟨(⟨0, hk⟩, true)⟩
  let b := SDX035.finiteSumBasis (fun _ : A => coordinateBasis (ℕ × ℕ))
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℕ ≃ (Σ _ : A, ℕ × ℕ)))
  let c : HilbertBasis ℕ ℂ (RegisterSpace k) := HilbertBasis.mk
    (b.orthonormal.comp e e.injective) (by
      rw [e.surjective.range_comp, b.dense_span])
  exact ⟨c.repr⟩

theorem sectors_conjugate {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : E ≃ₗᵢ[ℂ] F) {k : ℕ} (P : Fin k → E →L[ℂ] E) (hP : OrthogonalSectors P) :
    OrthogonalSectors (fun j => U.conjStarAlgEquiv (P j)) := by
  refine ⟨fun j => ⟨?_, ?_⟩, ?_, ?_⟩
  · change star (U.conjStarAlgEquiv (P j)) = U.conjStarAlgEquiv (P j)
    exact ((U.conjStarAlgEquiv).map_star' (P j)).symm.trans
      (congrArg (fun T => U.conjStarAlgEquiv T) (hP.1 j).1)
  · rw [← map_mul, (hP.1 j).2]
  · intro i j hij
    rw [← map_mul, hP.2.1 i j hij, map_zero]
  · rw [← map_sum, hP.2.2, map_one]

end SFLean.Full.W.RESID14
