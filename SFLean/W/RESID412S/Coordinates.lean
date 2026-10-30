module

public import SFLean.W.RESID307.Geometry
public import SFLean.W.RESID202.Density
public import SFLean.W.PATH012.Tiling

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID412S
open SFLean.Full.Thermal.Energy
open SFLean.Full.Defs.Paths (Start Length configurationLebesgue startLaw Sector)

def latticeShift (L : Length) (x : Point) (k : Fin 3 → ℤ) : Point :=
  fun c => x c + L.val * (k c : ℝ)

theorem latticeShift_add (L : Length) (x : Point) (a b : Fin 3 → ℤ) :
    latticeShift L (latticeShift L x a) b = latticeShift L x (a + b) := by
  ext c
  simp only [latticeShift, Pi.add_apply, Int.cast_add]
  ring

theorem latticeShift_zero (L : Length) (x : Point) : latticeShift L x 0 = x := by
  ext c
  simp [latticeShift]

theorem singleton_euclidean_lintegral (f : Point → ℝ≥0∞) :
    (∫⁻ Y : Start 1, f (fun c => Y 0 c) ∂configurationLebesgue 1) =
      ∫⁻ y, f y ∂euclideanLaw := by
  calc
    _ = ∫⁻ Y : Config 1, f (Y 0) ∂configLaw (.container univ) 1 :=
      ((RESID307.configurationChart_preserving 1).lintegral_comp_emb
        (RESID307.configurationChart 1).toHomeomorph.measurableEmbedding
        (fun Y : Start 1 => f (fun c => Y 0 c))).symm
    _ = _ := RESID202.oneParticle_lintegral (.container univ) f

theorem singleton_torus_lintegral (L : Length) (f : Point → ℝ≥0∞) :
    (∫⁻ Y : Start 1, f (fun c => Y 0 c) ∂startLaw 1 L) =
      ∫⁻ y, f y ∂pointLaw (.torus L) := by
  have h := RESID307.configurationChart_torus 1 L
  rw [RESID307.cubeLaw_torus] at h
  calc
    _ = ∫⁻ Y : Config 1, f (Y 0) ∂configLaw (.torus L) 1 :=
      (h.lintegral_comp_emb
        (RESID307.configurationChart 1).toHomeomorph.measurableEmbedding
        (fun Y : Start 1 => f (fun c => Y 0 c))).symm
    _ = _ := RESID202.oneParticle_lintegral (.torus L) f

theorem point_lintegral_tiling (L : Length) (f : Point → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂euclideanLaw) =
      ∑' k : Fin 3 → ℤ, ∫⁻ y, f (latticeShift L y k) ∂pointLaw (.torus L) := by
  rw [← singleton_euclidean_lintegral]
  rw [PATH012.lintegral_configuration_tiling 1 L
    (fun Y : Start 1 => f (fun c => Y 0 c)) (hf.comp (by fun_prop))]
  calc
    _ = ∑' k : Sector 1, ∫⁻ y, f (latticeShift L y (k 0)) ∂pointLaw (.torus L) := by
      apply tsum_congr
      intro k
      exact singleton_torus_lintegral L (fun y => f (latticeShift L y (k 0)))
    _ = _ := by
      simpa using (Equiv.funUnique (Fin 1) (Fin 3 → ℤ)).tsum_eq
        (fun k => ∫⁻ y, f (latticeShift L y k) ∂pointLaw (.torus L))

end SFLean.Full.W.RESID412S
