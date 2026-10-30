module

public import SFLean.W.CRM03.TorusDimension
public import SFLean.W.CRM03.ContainerDimension
public import SFLean.Full.Contrib.CRM.Spectral

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace SFLean.Full.W.CRM03
open SFLean.Full.Thermal.Energy

theorem carrier_infinite (g : Geometry) (hg : geometryValid g) (r : ℝ) (j : ℕ)
    (hj : 0 < j) (hne : nonzeroSector g r j) :
    ¬ FiniteDimensional ℂ (carrier g r j) := by
  cases g with
  | torus L => exact torus_carrier_infinite L hg r j hj hne
  | container U => exact container_carrier_infinite U hg r j hj hne

theorem WeakBasisStatement_holds : SFLean.Full.Contrib.CRM.WeakBasisStatement := by
  classical
  intro p _ hg
  have hex (j : ℕ) (W : Point → ℝ) :
      ∃ (a : ℕ → ℝ) (v : ℕ → Jet p.geometry j),
        0 < j → nonzeroSector p.geometry (radius p) j → boundedField W →
          Monotone a ∧ Tendsto a atTop atTop ∧
          Orthonormal ℂ (fun k => (v k).1) ∧
          closure (Submodule.span ℂ (range (fun k => (v k).1)) :
            Set (Scalar p.geometry j)) = scalarCarrier p.geometry (radius p) j true ∧
          ∀ k, weakEigenvector p.geometry (radius p) j W (a k) (v k) := by
    by_cases h : 0 < j ∧ nonzeroSector p.geometry (radius p) j ∧ boundedField W
    · obtain ⟨a, v, hv⟩ := weak_basis_at p.geometry hg (radius p) j
        (carrier_infinite p.geometry hg (radius p) j h.1 h.2.1) W h.2.2
      exact ⟨a, v, fun _ _ _ => hv⟩
    · exact ⟨0, 0, fun hj hn hW => (h ⟨hj, hn, hW⟩).elim⟩
  choose a v hv using hex
  exact ⟨⟨a, v⟩, fun j hj hn W hW => hv j W hj hn hW⟩

end SFLean.Full.W.CRM03
