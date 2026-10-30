module

public import SFLean.W.RESID401S.Average
public import SFLean.W.RESID401S.Kernel
public import SFLean.W.RESID401S.Native

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID401S
open Operators Contrib Contrib.CFD Contrib.RESID301 Thermal.Energy

theorem permutationAverage_eq_native (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (t : Defs.Paths.Duration) (X Y : Ambient J) :
    permutationAverage (coordinateKernel q J W t) X Y =
      averagedCoordinateKernel q J W t (CFD04.coordinates J X) (CFD04.coordinates J Y) := by
  unfold permutationAverage averagedCoordinateKernel
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  congr 1

theorem coordinate_row_transport (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (t : Defs.Paths.Duration) (f g : nativeSpace q J)
    (hrow : ∀ᵐ X ∂ambientLaw J,
      Integrable (fun Y => permutationAverage (coordinateKernel q J W t) X Y *
        (nativeCarrierEquiv q J f : ContainerL2 J) Y) (ambientLaw J) ∧
      (nativeCarrierEquiv q J g : ContainerL2 J) X =
        ∫ Y, permutationAverage (coordinateKernel q J W t) X Y *
          (nativeCarrierEquiv q J f : ContainerL2 J) Y ∂ambientLaw J) :
    ∀ᵐ X ∂configLaw (energy q).geometry J,
      Integrable (fun Y => averagedCoordinateKernel q J W t X Y * f.val Y)
        (configLaw (energy q).geometry J) ∧
      g.val X = ∫ Y, averagedCoordinateKernel q J W t X Y * f.val Y
        ∂configLaw (energy q).geometry J := by
  have hf := nativeCarrier_rep q J f
  have hge := nativeCarrier_rep q J g
  have hall : ∀ᵐ X ∂ambientLaw J,
      Integrable (fun Y => averagedCoordinateKernel q J W t
        (CFD04.coordinates J X) (CFD04.coordinates J Y) *
          f.val (CFD04.coordinates J Y)) (ambientLaw J) ∧
      g.val (CFD04.coordinates J X) =
        ∫ Y, averagedCoordinateKernel q J W t
          (CFD04.coordinates J X) (CFD04.coordinates J Y) *
            f.val (CFD04.coordinates J Y) ∂ambientLaw J := by
    filter_upwards [hrow, hge] with X hX hgX
    have he : (fun Y => permutationAverage (coordinateKernel q J W t) X Y *
        (nativeCarrierEquiv q J f : ContainerL2 J) Y) =ᵐ[ambientLaw J]
        (fun Y => averagedCoordinateKernel q J W t
          (CFD04.coordinates J X) (CFD04.coordinates J Y) *
            f.val (CFD04.coordinates J Y)) := by
      filter_upwards [hf] with Y hY
      rw [hY, permutationAverage_eq_native]
    exact ⟨hX.1.congr he, hgX.symm.trans (hX.2.trans (integral_congr_ae he))⟩
  have hnative := (CFD04.coordinates_symm_preserving J).quasiMeasurePreserving.ae hall
  filter_upwards [hnative] with X hX
  have hi := (CFD04.coordinates_preserving J).integrable_comp_emb
    (CFD04.coordinateEquiv J).measurableEmbedding
    (g := fun Y : Config J => averagedCoordinateKernel q J W t X Y * f.val Y)
  refine ⟨hi.mp hX.1, ?_⟩
  exact hX.2.trans ((CFD04.coordinates_preserving J).integral_comp
    (CFD04.coordinateEquiv J).measurableEmbedding
    (fun Y : Config J => averagedCoordinateKernel q J W t X Y * f.val Y))

end SFLean.Full.W.RESID401S
