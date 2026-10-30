module

public import SFLean.Full.Contrib.CFD.Penalty
public import SFLean.W.AFD37.Sectors

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD38
open Thermal.Energy Thermal.Spatial SFLean.Full.W.AFD37

theorem ShellEstimateStatement_holds : SFLean.Full.Contrib.CFD.ShellEstimateStatement := by
  intro hretainCell hretainClose Cinc Cmask Centropy hCinc hCmask hCentropy hmasks hentropy
  refine ⟨shellA, Cinc+3, shellE Centropy Cmask, shellA_pos,
    by linarith, shellE_pos Centropy Cmask hCentropy hCmask, ?_⟩
  intro p b hp hdec hn hheat hvar htwo hcount hcell hnear A hA hsites J hJ W hW σ hσ hk h hh
  obtain ⟨O, m, hm⟩ := hmasks p.geometry hp.1.1 A hA hsites h hh
  have hmask : Fix2.THM1.ShellMaskBoundsStatementV2 p.geometry A h Cmask O m := hm
  have hS := (hentropy (by norm_num) p.geometry hp.1.1
    (radius p) J univ σ isOpen_univ
    (region_finite _ hp.1.1 univ) hσ hk p.T hp.1.2.2.2.1).1
  obtain ⟨l, hl, hv, hcolor⟩ := htwo J O m σ hm.1 hm.2.1 hσ hk hS
  have hlow := color_lower p b Cinc Centropy hp hentropy
    hdec hn hheat hvar hcell hnear hJ hm.1 hσ l hv hcount hm.2.1 hl hW
    (hcolor W (smallField_bounded hW))
  have hP := hretainCell p hp.1 J A h Cmask O m σ l
    hA hsites hh hmask hσ hk hl hv
  have hN : (if 8 ≤ h then expect σ
      (localizedClose p.geometry A (scale p b)) else 0) ≤
      ∑ j, l.weight j * expect (l.inside j)
        (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ)) := by
    by_cases hh8 : 8 ≤ h
    · simpa only [ite_eq_left hh8] using
        hretainClose p b hp J A h Cmask O m σ l
          hA hsites hh8 hmask hσ hk hl hv
    · simp only [ite_eq_right hh8]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hv.1 j)
        (integral_nonneg fun _ => Nat.cast_nonneg _)
  have hr : 0 < radius p := div_pos hp.1.2.2.1 hp.1.2.2.2.2
  have hP' := mul_le_mul_of_nonneg_left hP
    (mul_nonneg shellA_pos.le hr.le)
  have hN' := mul_le_mul_of_nonneg_left hN
    (show 0 ≤ shellA*p.alpha*b⁻¹^3 by
      exact mul_nonneg (mul_nonneg shellA_pos.le hp.1.2.2.1.le)
        (pow_nonneg (inv_nonneg.mpr hp.2.2.2.2.1.le) 3))
  have herror := shell_entropy_error p b Centropy Cmask hp
    hCentropy hCmask A hA h hh O hm.2.2.1
  refine ⟨O, m, hmask, ?_⟩
  linarith only [hlow, hP', hN', herror]

end SFLean.Full.W.CFD38
