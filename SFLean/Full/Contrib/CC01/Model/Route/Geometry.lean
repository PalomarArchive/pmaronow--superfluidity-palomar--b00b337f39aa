module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Coding
public import SFLean.W.LNX026.Geometry
public import SFLean.W.LNX033.ActiveCells

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI SFLean.Full.NCRI.Local
open Concrete

def lowerCorner (d : Context) : Cell :=
  fun i => round ((d.scale.val : ℝ)*d.point i - ((d.H : ℝ)-1)/2)

theorem height_ready (d : Context) (hd : d.ready) : 2^14 ≤ d.H :=
  le_trans hd.1.1.2.2.2.2.2.1 hd.2.2.2.2.1.2.2.1

theorem corner_nearest (d : Context) :
    dist (center (lowerCorner d) + (((d.H : ℝ)-1)/2) •
      (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ))))
      ((d.scale.val : ℝ) • d.point) ≤ Real.sqrt 3/2 := by
  rw [dist_eq_norm]
  let a : ℝ := ((d.H : ℝ)-1)/2
  let z : R3 := center (lowerCorner d) + a •
    (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ))) - (d.scale.val : ℝ) • d.point
  change ‖z‖ ≤ Real.sqrt 3/2
  have hz (i : Fin 3) : |z i| ≤ 1/2 := by
    have h := abs_sub_round ((d.scale.val : ℝ)*d.point i-a)
    change |(round ((d.scale.val : ℝ)*d.point i-a) : ℝ)+a*1-
      (d.scale.val : ℝ)*d.point i| ≤ 1/2
    rw [← abs_neg]
    convert h using 1 <;> congr 1 <;> ring
  have hs (i : Fin 3) : (z i)^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (z i)) (by norm_num : (0 : ℝ) ≤ 1/2)).mpr (hz i)
  have hn : ‖z‖^2 ≤ (3 : ℝ)/4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three]
    linarith [hs 0, hs 1, hs 2]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    norm_nonneg z, Real.sqrt_nonneg (3 : ℝ)]

theorem cubeCells_dictionary (d : Context) :
    SFLean.Full.Routes.cubeCells d.H (corner d) =
      (innerCells (lowerCorner d) d.H).image routeCellEquiv := by
  simp only [SFLean.Full.Routes.cubeCells, innerCells, Finset.image_image]
  rfl

theorem cube_active (d : Context) (hd : d.ready) :
    SFLean.Full.Routes.cubeCells d.H (corner d) ⊆
      (active d.parameters).image routeCellEquiv := by
  have h64 : 64 ≤ d.radius*(d.scale.val : ℝ) := hd.2.2.2.2.1.2.1
  have hregion := SFLean.Full.W.LNX026.CubeRadiusStatement_holds d.point d.radius
    d.scale.val (lowerCorner d) hd.2.2.1 (by linarith) (corner_nearest d)
  have hdepth := SFLean.Full.NCRI.cube_active SFLean.Full.W.LNX026.CubeDepthStatement_holds
    d.container d.point d.radius d.scale (lowerCorner d) hd.2.2.1 hd.2.2.2.1 hregion h64
  rw [cubeCells_dictionary]
  apply Finset.image_mono
  intro v hv
  apply (SFLean.Full.W.LNX033.ActiveCellsStatement_holds d.parameters hd.2.1 v).mpr
  exact hdepth v hv

end SFLean.Full.Contrib.CC01.Model.Route
