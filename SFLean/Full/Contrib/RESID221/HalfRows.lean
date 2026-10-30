module

public import SFLean.Full.Contrib.DEDUP12.TraceNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.Contrib.RESID221
open SFLean.Full.Thermal.Energy

/-- The labelled kernel averaged over permutations of its second endpoint. -/
def boseKernel (g : Geometry) (h : HeatKernelData g) (r : ℝ) (j : ℕ)
    (W : Point → ℝ) (t : ℝ) (X Y : Config j) : ℂ :=
  ((Nat.factorial j : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin j),
    h.labelled r j W t X (fun i => Y (π i)) : ℝ)

/-- Almost every averaged row is square integrable and lies in the Bose carrier. -/
def BoseRowRegularityStatement : Prop :=
  ∀ (g : Geometry), geometryValid g → ∀ (h : HeatKernelData g),
    SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h →
    KernelPositivityStatement g h →
    ∀ (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ),
      0 < r → 2 ≤ j → boundedField W → 0 < t →
      ∀ᵐ X ∂configLaw g j,
        ∃ hr : MemLp (boseKernel g h r j W t X) 2 (configLaw g j),
          hr.toLp (boseKernel g h r j W t X) ∈ scalarCarrier g r j true

/-- The averaged row acts on each symmetric weak eigenvector by its heat weight. -/
def BoseRowEigenvectorStatement : Prop :=
  ∀ (g : Geometry), geometryValid g → ∀ (h : HeatKernelData g),
    SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h →
    KernelPositivityStatement g h →
    ∀ (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ),
      0 < r → 2 ≤ j → boundedField W → 0 < t →
      ∀ (a : ℝ) (v : Jet g j), weakEigenvector g r j W a v →
        ∀ᵐ X ∂configLaw g j,
          ∀ hr : MemLp (boseKernel g h r j W t X) 2 (configLaw g j),
            inner ℂ (hr.toLp (boseKernel g h r j W t X)) v.1 =
              (Real.exp (-t * a) : ℂ) * v.1 X

/-- Local half-time factorization of the permutation average of split kernels. -/
def PermutationHalfSquareStatement : Prop :=
  ∀ (g : Geometry), geometryValid g → ∀ (h : HeatKernelData g),
    SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 g h →
    KernelPositivityStatement g h →
    ∀ (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ),
      0 < r → 2 ≤ j → boundedField W → 0 < t →
      ∀ᵐ X ∂configLaw g j,
        (∀ π : Equiv.Perm (Fin j), Integrable
          (fun Z => h.labelled r j W (t/2) X Z *
            h.labelled r j W (t/2) Z (fun i => X (π i))) (configLaw g j)) ∧
        ENNReal.ofReal ((Nat.factorial j : ℝ)⁻¹) *
          ∑ π : Equiv.Perm (Fin j), ENNReal.ofReal
            (splitKernel g h r j W t X (fun i => X (π i))) =
          ∫⁻ Y, ENNReal.ofReal (‖boseKernel g h r j W (t/2) X Y‖ ^ 2)
            ∂configLaw g j

end SFLean.Full.Contrib.RESID221
