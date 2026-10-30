module

public import SFLean.W.AFD08.Rows
public import SFLean.Full.Contrib.AFD08.HeatAction

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD08
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy

theorem fieldOnCell_bounded (q : SUPT.Job) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) :
    boundedField (fieldOnCell W) :=
  ⟨hW.1.comp (WithLp.measurable_toLp 2 Point),
    1, zero_le_one, fun x => hW.2.1 (WithLp.toLp 2 x)⟩

theorem FieldRowsStatement_of_residual
    (hAction : SFLean.Full.Contrib.AFD08.WeakFieldHeatActionStatement) :
    SFLean.Full.Contrib.AFD.FieldRowsStatement := by
  intro hFK q hp d hd _hheat J hJ hJN hne W hW
  have he := (hd J hJ hne (fieldOnCell W) (fieldOnCell_bounded q W hW)).2.1
  have hc (k : ℕ) : ∀ᵐ X ∂configLaw (energy q).geometry J,
      (∫ Y, rawRow q J W X Y * (d.eigenjet J (fieldOnCell W) k).1 Y
        ∂configLaw (energy q).geometry J) =
      (Real.exp (-(spectralLevel (energy q).geometry (radius (energy q)) J
        (fieldOnCell W) k).toReal / (2 * q.T.val)) : ℂ) *
          (d.eigenjet J (fieldOnCell W) k).1 X :=
    hAction hFK q hp J hJ hJN hne W hW _ _ (he k)
  refine ⟨heatRow q J W hW, heatRow_represents q J W hW, ?_⟩
  filter_upwards [ae_all_iff.mpr hc] with X hX
  exact ⟨heatRow_mem_carrier q hp J W hW X, fun k =>
    (heatRow_inner q J W hW X (d.eigenjet J (fieldOnCell W) k).1).trans (hX k)⟩

end SFLean.Full.W.AFD08
