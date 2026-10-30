module

public import SFLean.W.DEDUP01.Spectral
public import SFLean.W.DEDUP01.Torus
public import SFLean.W.DEDUP01.ContainerInfinite
public import SFLean.Full.Contrib.ACAL.Energy

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP01
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

theorem infinite_form (g : Geometry) (hg : geometryValid g) (r : ℝ) (j : ℕ)
    (hj : 0 < j) (hn : nonzeroSector g r j) :
    SFLean.Full.Operators.InfiniteFormDimensionStatement
      (hilbertForm g r j : Set (HilbertJet g j)) := by
  cases g with
  | torus L => exact torus_infinite L hg r j hj hn
  | container U => exact container_infinite U hg r j hj hn

theorem WeakBasisStatement_holds : SFLean.Full.Contrib.ACAL.WeakBasisStatement := by
  classical
  intro p hg
  have hselect (j : ℕ) (W : Point → ℝ) :
      ∃ (a : ℕ → ℝ) (v : ℕ → Jet p.geometry j),
        0 < j → nonzeroSector p.geometry (radius p) j → boundedField W →
          Monotone a ∧ Tendsto a atTop atTop ∧
          Orthonormal ℂ (fun k => (v k).1) ∧
          closure (Submodule.span ℂ (range (fun k => (v k).1)) :
            Set (Scalar p.geometry j)) = scalarCarrier p.geometry (radius p) j true ∧
          ∀ k, weakEigenvector p.geometry (radius p) j W (a k) (v k) := by
    by_cases h : 0 < j ∧ nonzeroSector p.geometry (radius p) j ∧ boundedField W
    · obtain ⟨a, v, hv⟩ := weak_basis_of_infinite p.geometry hg (radius p) j
        (infinite_form p.geometry hg (radius p) j h.1 h.2.1) W h.2.2
      exact ⟨a, v, fun _ _ _ => hv⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun hj hn hW => (h ⟨hj, hn, hW⟩).elim⟩
  choose a v hv using hselect
  exact ⟨⟨a, v⟩, fun j hj hn W hW => hv j W hj hn hW⟩

end SFLean.Full.W.DEDUP01
