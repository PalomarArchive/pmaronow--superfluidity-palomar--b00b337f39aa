module

public import SFLean.W.RESID324.Averaging
public import SFLean.Full.Contrib.RESID324.Rows

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID324
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID221
open SFLean.Full.Contrib.RESID324

/-- Empty labelled sectors have zero rows, hence square integrable rows. -/
theorem labelled_rows_memLp_of_empty (g : Geometry) (h : HeatKernelData g)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h)
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ)
    (hr : 0 < r) (hj : 0 < j) (hW : boundedField W) (ht : 0 < t)
    (hn : ¬ ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) :
    ∀ᵐ X ∂configLaw g j,
      MemLp (fun Y => (h.labelled r j W t X Y : ℂ)) 2 (configLaw g j) := by
  filter_upwards [(hres.2 r j W hr hj hW).2.1 hn t ht] with X hX
  have hz : (fun Y => (h.labelled r j W t X Y : ℂ)) =ᵐ[configLaw g j] 0 := by
    filter_upwards [hX] with Y hY
    simp [hY]
  exact (memLp_congr_ae hz).mpr MemLp.zero

/-- Carrier membership requires only labelled row square integrability beyond the given inputs. -/
theorem bose_rows_of_labelled_rows (g : Geometry) (hg : geometryValid g)
    (h : HeatKernelData g)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h)
    (hpos : KernelPositivityStatement g h)
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ)
    (hr : 0 < r) (hj : 0 < j) (hW : boundedField W) (ht : 0 < t)
    (hrow : ∀ᵐ X ∂configLaw g j,
      MemLp (fun Y => (h.labelled r j W t X Y : ℂ)) 2 (configLaw g j)) :
    ∀ᵐ X ∂configLaw g j,
      ∃ hx : MemLp (boseKernel g h r j W t X) 2 (configLaw g j),
        hx.toLp (boseKernel g h r j W t X) ∈ scalarCarrier g r j true := by
  filter_upwards [hrow, labelled_row_support g hg h hres hpos r j W t hr hj hW ht]
    with X hX hs
  exact ⟨boseKernel_memLp g h r j W t X hX,
    boseKernel_mem_carrier g hg h r j W t X hs _⟩

/-- No additional analytic node is needed when the labelled form sector is empty. -/
theorem bose_rows_of_labelled_empty (g : Geometry) (hg : geometryValid g)
    (h : HeatKernelData g)
    (hres : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h)
    (hpos : KernelPositivityStatement g h)
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ)
    (hr : 0 < r) (hj : 0 < j) (hW : boundedField W) (ht : 0 < t)
    (hn : ¬ ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) :
    ∀ᵐ X ∂configLaw g j,
      ∃ hx : MemLp (boseKernel g h r j W t X) 2 (configLaw g j),
        hx.toLp (boseKernel g h r j W t X) ∈ scalarCarrier g r j true :=
  bose_rows_of_labelled_rows g hg h hres hpos r j W t hr hj hW ht
    (labelled_rows_memLp_of_empty g h hres r j W t hr hj hW ht hn)

/-- The exact leaf follows from the remaining nonempty labelled-row L2 node. -/
theorem BoseRowRegularityStatement_of_labelledRowL2
    (hrows : LabelledRowL2Statement) : BoseRowRegularityStatement := by
  intro g hg h hres hpos r j W t hr hj hW ht
  apply bose_rows_of_labelled_rows g hg h hres hpos r j W t hr (by omega) hW ht
  by_cases hn : ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1
  · exact hrows g hg h hres hpos r j W t hr hj hW ht hn
  · exact labelled_rows_memLp_of_empty g h hres r j W t hr (by omega) hW ht hn

end SFLean.Full.W.RESID324
