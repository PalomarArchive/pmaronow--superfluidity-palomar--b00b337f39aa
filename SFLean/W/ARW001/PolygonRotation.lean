module

public import SFLean.Full.Area.AlgebraNodes
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

noncomputable section

namespace SFLean.Full.W.ARW001

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem inner_cross3_eq_det (w u v : R3) :
    inner ℝ w (cross3 u v) = (PiLp.basisFun 2 ℝ (Fin 3)).det ![w, u, v] := by
  simp [PiLp.inner_apply, cross3, cross_apply, Fin.sum_univ_three,
    Module.Basis.det_apply, Module.Basis.toMatrix_apply, PiLp.basisFun_repr,
    Matrix.det_fin_three]
  ring

theorem inner_cross3_rotation (Q : Orthogonal) (w u v : R3) :
    inner ℝ (Q w) (cross3 (Q u) (Q v)) =
      determinant Q * inner ℝ w (cross3 u v) := by
  rw [inner_cross3_eq_det, inner_cross3_eq_det, determinant]
  have hvec : Q.toLinearEquiv.toLinearMap ∘ ![w, u, v] = ![Q w, Q u, Q v] := by
    funext i
    fin_cases i <;> rfl
  simpa only [hvec] using
    (PiLp.basisFun 2 ℝ (Fin 3)).det_comp Q.toLinearEquiv.toLinearMap ![w, u, v]

theorem cross3_rotation (Q : Orthogonal) (u v : R3) :
    cross3 (Q u) (Q v) = determinant Q • Q (cross3 u v) := by
  apply ext_inner_left ℝ
  intro z
  obtain ⟨w, rfl⟩ := Q.surjective z
  rw [inner_cross3_rotation, inner_smul_right, Q.inner_map_map]

theorem PolygonRotationStatement_holds : SFLean.Full.Area.PolygonRotationStatement := by
  intro n v a Q
  simp only [polygonSum, ← Q.map_sub, cross3_rotation, ← Finset.smul_sum,
    ← map_sum, map_smul]
  exact smul_comm _ _ _

end SFLean.Full.W.ARW001
