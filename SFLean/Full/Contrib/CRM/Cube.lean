module

public import SFLean.Full.Contrib.CRM.Insertion

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CRM
open SFLean.Full.Thermal.Energy

def ContainingCubeStatement : Prop :=
  ∀ U : Set Point, Bornology.IsBounded U →
    ∃ (K : ℕ) (c : Point), 100 ≤ K ∧ U ⊆ cube c (K : ℝ)

def ContainerModesStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ U : Set Point, geometryValid (.container U) →
    ∃ (L : SFLean.Full.Defs.Paths.Length) (modes : Finset Point),
      geometryValid (.torus L) ∧
      (∃ center : Point, U ⊆ cube center L.val) ∧
      SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 (.torus L) modes ∧
      c*L.val^3 ≤ (modes.card : ℝ)

/-- Parseval on the auxiliary cube; its volume will cancel against the mode count. -/
def CubeFrameBoundStatement : Prop :=
  ∀ p : Parameters, parametersValid p → ∀ L : SFLean.Full.Defs.Paths.Length,
    (match p.geometry with
    | .torus K => L.val = K.val
    | .container U => ∃ center : Point, U ⊆ cube center L.val) →
    ∀ w, orbitalValid p.geometry w → w.bound ≤ 2/size p.geometry →
    ∀ j, 1 ≤ j → ∀ f : FrameData p.geometry j,
      SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 (.torus L) f.frequencies →
      PlaneWaveInsertionStatement p j f w →
      FrameBoundStatement p j f (8*L.val^3/size p.geometry)

def ContainerFrameBoundStatement : Prop :=
  ∀ p : Parameters, parametersValid p → ∀ U, p.geometry = .container U →
    ∀ (L : SFLean.Full.Defs.Paths.Length),
    (∃ center : Point, U ⊆ cube center L.val) →
    ∀ w, orbitalValid p.geometry w → w.bound ≤ 2/size p.geometry →
    ∀ j, 1 ≤ j → ∀ f : FrameData p.geometry j,
      SFLean.Full.Fix2.THM1.LowModeLatticeStatementV2 (.torus L) f.frequencies →
      PlaneWaveInsertionStatement p j f w →
      FrameBoundStatement p j f (8*L.val^3/size p.geometry)

theorem containerFrameBound_of_shared (h : CubeFrameBoundStatement) :
    ContainerFrameBoundStatement := by
  intro p hp U hU L hc w hw hb j hj f hlat hf
  apply h p hp L _ w hw hb j hj f hlat hf
  rw [hU]
  exact hc

end SFLean.Full.Contrib.CRM
