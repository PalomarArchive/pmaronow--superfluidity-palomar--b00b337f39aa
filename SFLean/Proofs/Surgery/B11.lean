module

public import SFLean.Proofs.Surgery.B11_Integrated

@[expose] public section

/-!
Lemma 7.9(3) and equation (7.14), with the frozen (H1)–(H3) hypotheses.
Source: `06-surgery.tex`, lines 385–405, frozen manuscript commit edaf382.
-/
noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- The exact conditional comparison and incoming-density identity at zero encounters. -/
theorem node_b11 (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : NodeB11Statement G D F RM p := by
  intro hComb hChecks _hFactor hInsert hMeasure hSystem hp h1 h2 h3 _h5 hR a b u v hJ
  have hgeom := hSystem.1
  have hRone : 1 ≤ p.R := (le_max_right _ _).trans hR
  have hRint : p.Rint ≤ p.R := (le_max_left _ _).trans hR
  have hsep := hComb hgeom p.R hRone a b u v hJ
  have hcheck := hChecks hgeom p.Rint p.R hRint h1 a b u v hJ
  constructor
  · intro σ ω ha hω
    exact B11.conditional_exact F hInsert hMeasure hSystem hp h2 h3 u v hsep.1 hcheck σ ω ha hω
  · intro Γ Γ'
    exact B11.integrated_exact F hInsert hMeasure hSystem hp h2 h3 RM u v hsep.1 hcheck
      hsep.2.2.1 Γ Γ'

end SFLean.Surgery
