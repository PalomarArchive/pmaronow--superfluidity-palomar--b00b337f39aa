module

public import SFLean.W.RESID303.Semigroup
public import SFLean.W.RESID303.Rows

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID303
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib
open SFLean.Full.Contrib.CFD23 SFLean.Full.Contrib.RESID303

theorem ProjectedCoefficientsStatement_of_energyTransport
    (htransport : ProjectedEnergyTransportStatement) : ProjectedCoefficientsStatement := by
  intro hfk hcore q hp n hn hne b W hW a v hv hLp k
  let D := projectedForm (CFD.energy q).geometry (radius (CFD.energy q)) n b
  let : CompleteSpace (energyCarrier D) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨M, P, _hM, hP, hrep⟩ := htransport hfk hcore q hp n hn hne b W hW
  let f : energyCarrier D := ⟨(v k).1, scalar_mem_energyCarrier D _ (hv.2.2.2.2 k).1⟩
  have hfn : ‖f‖ = 1 := hv.2.2.1.norm_eq_one k
  have ht : 0 ≤ (CFD.energy q).T⁻¹ / 2 :=
    (div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)).le
  have ha := form_semigroup_weak_action D hW hP (v k) (hv.2.2.2.2 k).1
    (a k) (hv.2.2.2.2 k).2 f rfl hfn ((CFD.energy q).T⁻¹/2) ht
  have hscalar :
      ((P ((CFD.energy q).T⁻¹/2) f : energyCarrier D) :
        Scalar (CFD.energy q).geometry (n+1)) =
      (Real.exp (-((CFD.energy q).T⁻¹/2) * a k) : ℂ) • (v k).1 :=
    congrArg Subtype.val ha
  have hco := Lp.coeFn_smul
    (Real.exp (-((CFD.energy q).T⁻¹/2) * a k) : ℂ) (v k).1
  apply projected_coefficient_of_action (CFD.energy q) (containerFieldKernel q)
    n W b hLp (v k).1 (a k)
  filter_upwards [hrep hLp f, hco] with X hX hcoeff
  rw [hscalar] at hX
  rw [hcoeff] at hX
  have he : -((CFD.energy q).T⁻¹/2) * a k = -a k/(2*(CFD.energy q).T) := by
    ring
  simpa only [he, Pi.smul_apply, smul_eq_mul] using hX.symm

end SFLean.Full.W.RESID303
