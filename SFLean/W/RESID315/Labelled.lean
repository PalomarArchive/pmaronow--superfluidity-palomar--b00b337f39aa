module

public import SFLean.W.RESID315.Evolution
public import SFLean.W.RESID315.Averaging

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID315
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib CRM
open SFLean.Full.W CRM14

def labelledSubmodule (U : Set Point) (r : ℝ) (j : ℕ) :
    Submodule ℂ (Operators.FormJet (Scalar (.container U) j) (Direction j)) :=
  (THW019.formSubmodule (.container U) r j univ false).comap
    (THW007.jetEquiv (.container U) j).toLinearMap

theorem labelledSubmodule_eq (U : Set Point) (r : ℝ) (j : ℕ) :
    (labelledSubmodule U r j : Set (THW007.HilbertJet (.container U) j)) = labelledJets U r j := by
  ext u
  constructor
  · intro hu
    refine ⟨THW007.jetEquiv (.container U) j u, hu, ?_⟩
    ext p
    cases p <;> rfl
  · rintro ⟨u, hu, rfl⟩
    exact hu

theorem labelled_scalar_mem (U : Set Point) (r : ℝ) (j : ℕ)
    (u : Jet (.container U) j) (hu : u ∈ formDomain (.container U) r j univ false) :
    u.1 ∈ Operators.physicalSpace (labelledJets U r j) :=
  (Submodule.le_topologicalClosure _) (Submodule.subset_span
    ⟨Operators.makeJet u.1 u.2, ⟨u, hu, rfl⟩, rfl⟩)

/-- Kernel pairings on any labelled weak eigenvector, at every positive time. -/
theorem labelled_weak_pairing (hfk : LabelledFKStatement) (h : BHYP.FeynmanKacStatement)
    (U : Set Point) (hU : geometryValid (.container U)) (r : ℝ) (hr : 0 < r)
    (j : ℕ) (u : Jet (.container U) j)
    (hu : u ∈ formDomain (.container U) r j univ false) (E : ℝ)
    (hw : ∀ v ∈ formDomain (.container U) r j univ false,
      formPair (fun _ => 0) v u = (E : ℂ) * inner ℂ v.1 u.1)
    (t : ℝ) (ht : 0 < t)
    (g : Operators.physicalSpace (labelledJets U r j)) :
    Integrable (BHYP.kernelPair (configLaw (.container U) j)
      (fun X Y => (nativeKernel U r j t X Y : ℂ)) u.1 g)
        ((configLaw (.container U) j).prod (configLaw (.container U) j)) ∧
    inner ℂ (g : Scalar (.container U) j)
      ((Real.exp (-t*E) : ℂ) • u.1) =
      ∫ z, BHYP.kernelPair (configLaw (.container U) j)
        (fun X Y => (nativeKernel U r j t X Y : ℂ)) u.1 g z
        ∂((configLaw (.container U) j).prod (configLaw (.container U) j)) := by
  let D := labelledSubmodule U r j
  have hD := labelledSubmodule_eq U r j
  have hdata := hfk h U hU r j hr
  rw [← hD] at hdata
  let G := Operators.physicalSpace (D : Set (THW007.HilbertJet (.container U) j))
  obtain ⟨P, hK, hz, hm, hc, hs, hn, he, hd⟩ := hdata
  have hP : EnergyFamily D G P := by
    refine ⟨hz, hm, hc, hs, ?_, ?_, hd⟩
    · intro t ht x
      simpa only [zero_mul, Real.exp_zero, one_mul] using hn t ht x
    · simpa only [D, G, SetLike.mem_coe, neg_zero, zero_mul, Real.exp_zero, one_mul] using he
  let x : G := ⟨u.1, by
    change u.1 ∈ Operators.physicalSpace (labelledSubmodule U r j : Set (THW007.HilbertJet (.container U) j))
    rw [hD]
    exact labelled_scalar_mem U r j u hu⟩
  let w := Operators.makeJet u.1 u.2
  have hwD : w ∈ D := by
    change w ∈ (labelledSubmodule U r j : Set (THW007.HilbertJet (.container U) j))
    rw [hD]
    exact ⟨u, hu, rfl⟩
  have hweak : ∀ v ∈ D, Operators.kineticPair v w =
      (E : ℂ) * inner ℂ (Operators.scalar v) (Operators.scalar w) := by
    intro v hv
    have hh := hw (THW007.jetEquiv (.container U) j v) hv
    simp only [formPair, particleSum, Finset.sum_const_zero,
      Complex.ofReal_zero, zero_mul, integral_zero, sub_zero] at hh
    exact hh
  have ha := weak_semigroup_action D G P hP w hwD x rfl E hweak t ht.le
  let g' : G := ⟨(g : Scalar (.container U) j), by
    change (g : Scalar (.container U) j) ∈ Operators.physicalSpace (labelledSubmodule U r j : Set (THW007.HilbertJet (.container U) j))
    rw [hD]
    exact g.property⟩
  obtain ⟨hi, hp⟩ := hK t ht x g'
  refine ⟨hi, ?_⟩
  rw [ha] at hp
  exact hp

end SFLean.Full.W.RESID315
