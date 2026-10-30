module

public import SFLean.W.CCAL68.Projection
public import SFLean.W.THX001.Minmax

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL68
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW018

theorem half_heat_norm_sq (T E : ℝ) (_hT : 0 < T) :
    ‖(Real.exp (-(T⁻¹ / 2) * E) : ℂ)‖ ^ 2 = Real.exp (-E / T) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    pow_two, ← Real.exp_add]
  congr 1
  ring

theorem projected_row_trace (p : Parameters) (hT : 0 < p.T) (j : ℕ) (hj : j ≠ 0)
    (W : Point → ℝ) (hW : boundedField W)
    (E : ℕ → ℝ) (v : ℕ → Jet p.geometry j)
    (hE : Monotone E) (hv : Orthonormal ℂ (fun k => (v k).1))
    (hs : closure (Submodule.span ℂ (range (fun k => (v k).1)) :
      Set (Scalar p.geometry j)) = scalarCarrier p.geometry (radius p) j true)
    (he : ∀ k, weakEigenvector p.geometry (radius p) j W (E k) (v k))
    (F : Config j → Scalar p.geometry j)
    (hF : ∀ᵐ X ∂configLaw p.geometry j,
      F X ∈ scalarCarrier p.geometry (radius p) j true)
    (hc : ∀ k, ∀ᵐ X ∂configLaw p.geometry j,
      inner ℂ (F X) (v k).1 =
        (Real.exp (-(p.T⁻¹ / 2) * E k) : ℂ) * (v k).1 X) :
    (∫⁻ X, ENNReal.ofReal (‖F X‖ ^ 2) ∂configLaw p.geometry j) = partition p j W := by
  let S := carrierSubmodule p.geometry (radius p) j true
  let : IsClosed (S : Set (Scalar p.geometry j)) :=
    Submodule.isClosed_topologicalClosure _
  let : CompleteSpace S := inferInstance
  have hclosure :
      (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure = S := by
    apply SetLike.ext
    intro u
    change u ∈ closure (Submodule.span ℂ (range (fun k => (v k).1)) :
      Set (Scalar p.geometry j)) ↔ u ∈ S
    rw [hs]
    exact (mem_carrierSubmodule _ _ _ _ u).symm
  obtain ⟨e, heq⟩ := SFLean.Full.Contrib.CC01.HalfTrace.carrier_basis S
    (fun k => (v k).1) hv hclosure
  have hFS : ∀ᵐ X ∂configLaw p.geometry j, F X ∈ S := by
    filter_upwards [hF] with X hX
    exact (mem_carrierSubmodule _ _ _ _ _).mpr hX
  have hcoeff (k : ℕ) : ∀ᵐ X ∂configLaw p.geometry j,
      inner ℂ (F X) (e k : Scalar p.geometry j) =
        (Real.exp (-(p.T⁻¹ / 2) * E k) : ℂ) * (e k : Scalar p.geometry j) X := by
    simpa only [heq k] using hc k
  rw [integrated_carrier_parseval p.geometry j S e F _ hFS hcoeff]
  have hlevel (k : ℕ) : spectralLevel p.geometry (radius p) j W k = (E k : EReal) :=
    le_antisymm (THW005.minmax_upper_of_ordered_weak_eigenvectors hW hv he hE k)
      (THX001.minmax_lower_of_ordered_weak_eigenvectors hW hv hs hE he k)
  simp only [partition, ite_eq_right hj]
  apply tsum_congr
  intro k
  rw [hlevel k, half_heat_norm_sq _ _ hT]
  simp [heatWeight]

end SFLean.Full.W.CCAL68
