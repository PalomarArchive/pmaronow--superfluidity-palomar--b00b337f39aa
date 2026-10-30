module

public import SFLean.W.ARM03.Torus
public import SFLean.Full.Contrib.ARM.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM03
open SFLean.Full.Thermal.Energy

theorem TorusWeakBasisStatement_holds :
    SFLean.Full.Contrib.ARM.TorusWeakBasisStatement := by
  classical
  intro q hp _
  let p := SFLean.Full.Contrib.ARM.energyParameters q
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have hselect (j : ℕ) (W : Point → ℝ) :
      ∃ (a : ℕ → ℝ) (v : ℕ → Jet p.geometry j),
        0 < j → nonzeroSector p.geometry (radius p) j → boundedField W →
          Monotone a ∧ Tendsto a atTop atTop ∧
          Orthonormal ℂ (fun k => (v k).1) ∧
          closure (Submodule.span ℂ (range (fun k => (v k).1)) :
            Set (Scalar p.geometry j)) = scalarCarrier p.geometry (radius p) j true ∧
          ∀ k, weakEigenvector p.geometry (radius p) j W (a k) (v k) := by
    by_cases h : 0 < j ∧ nonzeroSector p.geometry (radius p) j ∧ boundedField W
    · obtain ⟨a, v, hv⟩ := weak_basis_of_infinite _ (radius p) j
        (torus_infinite _ hp.1 (radius p) hr j h.1 h.2.1) W h.2.2
      exact ⟨a, v, fun _ _ _ => hv⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun hj hn hW => (h ⟨hj, hn, hW⟩).elim⟩
  choose a v hv using hselect
  exact ⟨⟨a, v⟩, fun j hj hn W hW => hv j W hj hn hW⟩

end SFLean.Full.W.ARM03
