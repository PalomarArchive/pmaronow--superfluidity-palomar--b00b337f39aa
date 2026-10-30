module

public import SFLean.W.RESID315.Labelled
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_Kernel

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.RESID315


set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib CRM
open SFLean.Full.W CRM14

/-- Kernel pairings on any labelled weak eigenvector, at every positive time. -/
theorem P_W_RESID315_labelled_weak_pairing (hfk : SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKStatement) (h : SFLean.Full.Contrib.UFK.BasisStatement)
    (U : _root_.Set _root_.SFLean.Full.Thermal.Energy.Point) (hU : _root_.SFLean.Full.Thermal.Energy.geometryValid (.container U)) (r : ℝ) (hr : 0 < r)
    (j : ℕ) (u : _root_.SFLean.Full.Thermal.Energy.Jet (.container U) j)
    (hu : u ∈ _root_.SFLean.Full.Thermal.Energy.formDomain (.container U) r j _root_.Set.univ _root_.Bool.false) (E : ℝ)
    (hw : ∀ v ∈ _root_.SFLean.Full.Thermal.Energy.formDomain (.container U) r j _root_.Set.univ _root_.Bool.false,
      _root_.SFLean.Full.Thermal.Energy.formPair (fun _ => 0) v u = (E : ℂ) * _root_.Inner.inner ℂ v.1 u.1)
    (t : ℝ) (ht : 0 < t)
    (g : _root_.SFLean.Full.Operators.physicalSpace (_root_.SFLean.Full.Contrib.CRM.labelledJets U r j)) :
    _root_.MeasureTheory.Integrable (_root_.SFLean.Full.Contrib.BHYP.kernelPair (_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) j)
      (fun X Y => (_root_.SFLean.Full.W.CRM14.nativeKernel U r j t X Y : ℂ)) u.1 g)
        ((_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) j).prod (_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) j)) ∧
    _root_.Inner.inner ℂ (g : _root_.SFLean.Full.Thermal.Energy.Scalar (.container U) j)
      ((_root_.Real.exp (-t*E) : ℂ) • u.1) =
      ∫ z, _root_.SFLean.Full.Contrib.BHYP.kernelPair (_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) j)
        (fun X Y => (_root_.SFLean.Full.W.CRM14.nativeKernel U r j t X Y : ℂ)) u.1 g z
        ∂((_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) j).prod (_root_.SFLean.Full.Thermal.Energy.configLaw (.container U) j)) := by
  let D := _root_.SFLean.Full.W.RESID315.labelledSubmodule U r j
  have hD := _root_.SFLean.Full.W.RESID315.labelledSubmodule_eq U r j
  have hdata := hfk h U hU r j hr
  rw [← hD] at hdata
  let G := _root_.SFLean.Full.Operators.physicalSpace (D : _root_.Set (_root_.SFLean.Full.W.THW007.HilbertJet (.container U) j))
  obtain ⟨P, hK, hz, hm, hc, hs, hn, he, hd⟩ := hdata
  have hP : _root_.SFLean.Full.W.RESID315.EnergyFamily D G P := by
    refine ⟨hz, hm, hc, hs, ?_, ?_, hd⟩
    · intro t ht x
      simpa only [_root_.MulZeroClass.zero_mul, _root_.Real.exp_zero, _root_.one_mul] using hn t ht x
    · simpa only [D, G, _root_.SetLike.mem_coe, _root_.neg_zero, _root_.MulZeroClass.zero_mul, _root_.Real.exp_zero, _root_.one_mul] using he
  let x : G := ⟨u.1, by
    change u.1 ∈ _root_.SFLean.Full.Operators.physicalSpace (_root_.SFLean.Full.W.RESID315.labelledSubmodule U r j : _root_.Set (_root_.SFLean.Full.W.THW007.HilbertJet (.container U) j))
    rw [hD]
    exact _root_.SFLean.Full.W.RESID315.labelled_scalar_mem U r j u hu⟩
  let w := _root_.SFLean.Full.Operators.makeJet u.1 u.2
  have hwD : w ∈ D := by
    change w ∈ (_root_.SFLean.Full.W.RESID315.labelledSubmodule U r j : _root_.Set (_root_.SFLean.Full.W.THW007.HilbertJet (.container U) j))
    rw [hD]
    exact ⟨u, hu, _root_.rfl⟩
  have hweak : ∀ v ∈ D, _root_.SFLean.Full.Operators.kineticPair v w =
      (E : ℂ) * _root_.Inner.inner ℂ (_root_.SFLean.Full.Operators.scalar v) (_root_.SFLean.Full.Operators.scalar w) := by
    intro v hv
    have hh := hw (_root_.SFLean.Full.W.THW007.jetEquiv (.container U) j v) hv
    simp only [_root_.SFLean.Full.Thermal.Energy.formPair, _root_.SFLean.Full.Thermal.Energy.particleSum, _root_.Finset.sum_const_zero,
      _root_.Complex.ofReal_zero, _root_.MulZeroClass.zero_mul, _root_.MeasureTheory.integral_zero, _root_.sub_zero] at hh
    exact hh
  have ha := _root_.SFLean.Full.W.RESID315.weak_semigroup_action D G P hP w hwD x _root_.rfl E hweak t ht.le
  let g' : G := ⟨(g : _root_.SFLean.Full.Thermal.Energy.Scalar (.container U) j), by
    change (g : _root_.SFLean.Full.Thermal.Energy.Scalar (.container U) j) ∈ _root_.SFLean.Full.Operators.physicalSpace (_root_.SFLean.Full.W.RESID315.labelledSubmodule U r j : _root_.Set (_root_.SFLean.Full.W.THW007.HilbertJet (.container U) j))
    rw [hD]
    exact g.property⟩
  obtain ⟨hi, hp⟩ := hK t ht x g'
  refine ⟨hi, ?_⟩
  rw [ha] at hp
  exact hp

end SFLean.Full.W.UFK
