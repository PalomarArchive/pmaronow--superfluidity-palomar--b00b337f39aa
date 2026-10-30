module

public import SFLean.Full.Fix2.THM1.Spectral

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.THM1
open SFLean.Full.Thermal.Energy

/-- Identification on the full labelled carrier, including empty sectors and the vacuum. -/
def LabelledHeatResolutionStatementV2 (g : Geometry) (h : HeatKernelData g) : Prop :=
  (∀ r W t, 0 < r → boundedField W → 0 < t → ∀ X Y : Config 0,
    h.labelled r 0 W t X Y = 1) ∧
  ∀ r j W, 0 < r → 0 < j → boundedField W →
    (∀ t, 0 < t → Measurable (Function.uncurry (h.labelled r j W t))) ∧
    ((¬ ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) →
      ∀ t, 0 < t → ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
        h.labelled r j W t X Y = 0) ∧
    ((∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1) →
      ∃ E : ℕ → ℝ, ∃ v : ℕ → Jet g j,
        Monotone E ∧ Tendsto E atTop atTop ∧
        Orthonormal ℂ (fun k => (v k).1) ∧
        closure (Submodule.span ℂ (Set.range (fun k => (v k).1)) : Set (Scalar g j)) =
          scalarCarrier g r j false ∧
        (∀ k, minmaxOn (formDomain g r j univ false) (fieldEnergy W) k = (E k : EReal)) ∧
        (∀ k, v k ∈ formDomain g r j univ false ∧
          ∀ u ∈ formDomain g r j univ false,
            formPair W u (v k) = (E k : ℂ) * inner ℂ u.1 (v k).1) ∧
        ∀ t, 0 < t → ∀ u w : Scalar g j,
          Integrable (fun Z : Config j × Config j => star (u Z.1) *
            (h.labelled r j W t Z.1 Z.2 : ℂ) * w Z.2)
            ((configLaw g j).prod (configLaw g j)) ∧
          Summable (fun k => (Real.exp (-t*E k) : ℂ) *
            inner ℂ u (v k).1 * inner ℂ (v k).1 w) ∧
          (∫ Z : Config j × Config j, star (u Z.1) *
            (h.labelled r j W t Z.1 Z.2 : ℂ) * w Z.2
            ∂((configLaw g j).prod (configLaw g j))) =
          ∑' k, (Real.exp (-t*E k) : ℂ) * inner ℂ u (v k).1 * inner ℂ (v k).1 w)

/-- Select a nonnegative measurable representative of the identified labelled operator. -/
def KernelPositivityStatementV2 (g : Geometry) : Prop :=
  geometryValid g → ∃ h : HeatKernelData g,
    LabelledHeatResolutionStatementV2 g h ∧ KernelPositivityStatement g h

/-- The open-domain manuscript uses equality almost everywhere for kernel representatives. -/
def KernelSemigroupStatementV2 (g : Geometry) (h : HeatKernelData g) : Prop :=
  geometryValid g → LabelledHeatResolutionStatementV2 g h →
  ∀ r j W s t, 0 < r → boundedField W → 0 < s → 0 < t →
    ∀ᵐ X ∂configLaw g j, ∀ᵐ Y ∂configLaw g j,
      Integrable (fun Z => h.labelled r j W s X Z*h.labelled r j W t Z Y) (configLaw g j) ∧
      h.labelled r j W (s+t) X Y =
        ∫ Z, h.labelled r j W s X Z*h.labelled r j W t Z Y ∂configLaw g j

/-- The distinguished trace is the minmax trace on the old-label symmetric form domain. -/
def DistinguishedTraceStatementV2 (p : Parameters) (h : HeatKernelData p.geometry) : Prop :=
  parametersValid p → LabelledHeatResolutionStatementV2 p.geometry h →
    DistinguishedTraceStatement p h (distinguishedPartition p)

def SymmetricKernelTraceStatementV2 (p : Parameters) (h : HeatKernelData p.geometry) : Prop :=
  parametersValid p → LabelledHeatResolutionStatementV2 p.geometry h →
    SymmetricKernelTraceStatement p h

def KernelHeatIdentificationStatementV2 (p : Parameters) (d : ThermalData p.geometry)
    (h : HeatKernelData p.geometry) : Prop :=
  parametersValid p → MinmaxBasisStatement p d →
    LabelledHeatResolutionStatementV2 p.geometry h → KernelHeatIdentificationStatement p d h

theorem negativeKernel_not_positive_v2 (g : Geometry) :
    ¬ KernelPositivityStatement g ⟨fun _ _ _ _ _ _ => -1⟩ := by
  intro h
  have hh := (h 1 0 (fun _ => 0) 1 (by norm_num) zeroField_bounded (by norm_num)).2
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  norm_num at hh

end SFLean.Full.Fix2.THM1
