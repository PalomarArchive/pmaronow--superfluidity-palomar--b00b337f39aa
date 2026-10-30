module

public import SFLean.W.CFD.Cells
public import SFLean.W.CFD.Shared
public import SFLean.W.THW061.ColorEnergy

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD
open SFLean.Full.Contrib SFLean.Full.Contrib.CFD SFLean.Full.Thermal.Energy

theorem colorEnergy_of_balances (hk : CFD.ColorKineticStatement)
    (hf : CFD.ColorFieldStatement) (p : Parameters) (hp : parametersValid p) :
    Thermal.Spatial.ColorEnergyStatement p := by
  apply (THW061.colorEnergy_iff_balances p).mpr
  intro J O m σ l hm hσ hfin hl hv
  exact ⟨hk p hp J O m σ l hm hσ hfin hl hv,
    hf p hp J O m σ l hm hσ hfin hl hv⟩

theorem fieldOnCell_small (q : SUPC.Job) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPC.native q).geometry W) :
    smallField (fieldOnCell W) :=
  ⟨hW.1.comp (WithLp.measurable_toLp 2 Point), fun x => hW.2.1 (pointEquiv x)⟩

theorem transfer_density (q : SUPC.Job) (d : ThermalData (energy q).geometry) (C : ℝ)
    (hlaw : ∀ J, J ≤ q.N → ∀ W,
      Thermal.Slab.boundedField (SUPC.native q).geometry W →
      (positionLaw (gibbs (energy q) d J (fieldOnCell W))).map (configEquiv J) =
        Thermal.Slab.fieldEquilibrium (SUPC.native q) J W)
    (hden : Thermal.Spatial.FieldDensityStatement (energy q) d C) :
    Thermal.Slab.FieldDensityStatement (SUPC.native q) C := by
  intro J hJ W hW A _
  obtain ⟨hsites, hcounts⟩ := CellDictionaryStatement_holds q J A
  obtain ⟨hint, hbound⟩ := hden A hsites J hJ (fieldOnCell W) (fieldOnCell_small q W hW)
  rw [← hlaw J hJ W hW, (configEquiv J).measurableEmbedding.lintegral_map]
  simp_rw [hcounts]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun X => by
      unfold Thermal.Spatial.cellTotal
      positivity)]
  change _ ≤ ENNReal.ofReal (C*SUPC.density q*A.card)
  rw [← energy_density q]
  exact ENNReal.ofReal_le_ofReal hbound

end SFLean.Full.W.CFD
