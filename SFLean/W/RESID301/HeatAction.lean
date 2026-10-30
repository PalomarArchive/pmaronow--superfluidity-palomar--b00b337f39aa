module

public import SFLean.W.RESID301.Native
public import SFLean.W.RESID301.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID301
open Contrib Contrib.CFD Contrib.RESID301 Thermal.Energy

theorem WeakFieldHeatActionStatement_of_residual
    (htransport : NativeFieldFormTransportStatement) :
    SFLean.Full.Contrib.CFD08.WeakFieldHeatActionStatement := by
  intro hFK hCore q hp J hJ hJN hn W hW e u hu
  obtain ⟨M, hM, hsource⟩ := CFD23.coordinateKernel_energy hFK q hp
    (radius (energy q)) J (fieldOnCell W) (CFD08.fieldOnCell_bounded _ W hW)
  obtain ⟨P, hP, hrep⟩ := htransport hCore q hp J hJ hJN hn W hW M hM hsource
  let f : nativeSpace q J := ⟨u.1, eigenvector_mem_nativeSpace q J u hu.1⟩
  let t : Defs.Paths.Duration :=
    ⟨(energy q).T⁻¹/2, div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)⟩
  have he : -t.val*e = -e / (2 * (energy q).T) := by
    dsimp only [t]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hs : (P t.val f).val = (Real.exp (-e / (2 * (energy q).T)) : ℂ) • u.1 := by
    simpa only [he] using native_family_weakEigenvector q J W
      (CFD08.fieldOnCell_bounded _ W hW) P M hP e u hu f rfl t.val t.property.le
  have hr := hrep t f
  rw [hs] at hr
  filter_upwards [hr, Lp.coeFn_smul (Real.exp (-e / (2 * (energy q).T)) : ℂ) u.1]
    with X hX hc
  calc
    (∫ Y, ((halfWeight (energy q) J W X Y).toReal : ℂ) * u.1 Y
      ∂configLaw (energy q).geometry J) =
        ∫ Y, averagedCoordinateKernel q J W t X Y * f.val Y
          ∂configLaw (energy q).geometry J := by
      apply integral_congr_ae
      exact ae_of_all _ fun Y => congrArg (fun z : ℂ => z * u.1 Y)
        (halfWeight_eq_coordinate q hp J W hW X Y)
    _ = ((Real.exp (-e / (2 * (energy q).T)) : ℂ) • u.1) X := hX.2.symm
    _ = (Real.exp (-e / (2 * (energy q).T)) : ℂ) * u.1 X := hc

theorem FieldRowsStatement_of_residual
    (htransport : NativeFieldFormTransportStatement) :
    SFLean.Full.Contrib.CFD.FieldRowsStatement :=
  CFD08.FieldRowsStatement_of_residual (WeakFieldHeatActionStatement_of_residual htransport)

end SFLean.Full.W.RESID301
