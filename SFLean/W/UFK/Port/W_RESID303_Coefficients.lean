module

public import SFLean.W.RESID303.Coefficients
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD23_Residuals
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_RESID303_Energy

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.RESID303


set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib
open SFLean.Full.Contrib.CFD23 SFLean.Full.Contrib.RESID303

theorem P_W_RESID303_ProjectedCoefficientsStatement_of_energyTransport
    (htransport : SFLean.Full.Contrib.UFK.P_Contrib_RESID303_ProjectedEnergyTransportStatement) : SFLean.Full.Contrib.UFK.P_Contrib_CFD23_ProjectedCoefficientsStatement := by
  intro hfk hcore q hp n hn hne b W hW a v hv hLp k
  let D := _root_.SFLean.Full.Contrib.CFD23.projectedForm (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) n b
  let : _root_.CompleteSpace (_root_.SFLean.Full.Contrib.RESID303.energyCarrier D) :=
    (_root_.Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨M, P, _hM, hP, hrep⟩ := htransport hfk hcore q hp n hn hne b W hW
  let f : _root_.SFLean.Full.Contrib.RESID303.energyCarrier D := ⟨(v k).1, _root_.SFLean.Full.W.RESID303.scalar_mem_energyCarrier D _ (hv.2.2.2.2 k).1⟩
  have hfn : ‖f‖ = 1 := hv.2.2.1.norm_eq_one k
  have ht : 0 ≤ (_root_.SFLean.Full.Contrib.CFD.energy q).T⁻¹ / 2 :=
    (_root_.div_pos (_root_.inv_pos.mpr hp.2.2.2.1) (by norm_num)).le
  have ha := _root_.SFLean.Full.W.RESID303.form_semigroup_weak_action D hW hP (v k) (hv.2.2.2.2 k).1
    (a k) (hv.2.2.2.2 k).2 f _root_.rfl hfn ((_root_.SFLean.Full.Contrib.CFD.energy q).T⁻¹/2) ht
  have hscalar :
      ((P ((_root_.SFLean.Full.Contrib.CFD.energy q).T⁻¹/2) f : _root_.SFLean.Full.Contrib.RESID303.energyCarrier D) :
        _root_.SFLean.Full.Thermal.Energy.Scalar (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1)) =
      (_root_.Real.exp (-((_root_.SFLean.Full.Contrib.CFD.energy q).T⁻¹/2) * a k) : ℂ) • (v k).1 :=
    _root_.congrArg _root_.Subtype.val ha
  have hco := _root_.MeasureTheory.Lp.coeFn_smul
    (_root_.Real.exp (-((_root_.SFLean.Full.Contrib.CFD.energy q).T⁻¹/2) * a k) : ℂ) (v k).1
  apply _root_.SFLean.Full.W.RESID303.projected_coefficient_of_action (_root_.SFLean.Full.Contrib.CFD.energy q) (_root_.SFLean.Full.Contrib.CFD23.containerFieldKernel q)
    n W b hLp (v k).1 (a k)
  filter_upwards [hrep hLp f, hco] with X hX hcoeff
  rw [hscalar] at hX
  rw [hcoeff] at hX
  have he : -((_root_.SFLean.Full.Contrib.CFD.energy q).T⁻¹/2) * a k = -a k/(2*(_root_.SFLean.Full.Contrib.CFD.energy q).T) := by
    ring
  simpa only [he, _root_.Pi.smul_apply, _root_.smul_eq_mul] using hX.symm

end SFLean.Full.W.UFK
