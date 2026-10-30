module

public import SFLean.W.AFD.Basic
public import SFLean.W.THW061.ColorEnergy

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Thermal.Energy

theorem colorEnergy_of_balances
    (hk : SFLean.Full.Contrib.AFD.ColorKineticStatement)
    (hf : SFLean.Full.Contrib.AFD.ColorFieldStatement)
    (q : SUPT.Job) (hp : parametersValid (energy q)) :
    Thermal.Spatial.ColorEnergyStatement (energy q) := by
  apply (THW061.colorEnergy_iff_balances (energy q)).mpr
  intro J O m σ l hm hσ hfin hl hv
  exact ⟨hk q hp J O m σ l hm hσ hfin hl hv,
    hf q hp J O m σ l hm hσ hfin hl hv⟩

theorem transfer_density (hcell : SFLean.Full.Contrib.AFD.CellDictionaryStatement)
    (q : SUPT.Job) (hK : 100 ≤ q.K.val) (d : ThermalData (energy q).geometry) (C : ℝ)
    (hlaw : ∀ J, J ≤ q.N → ∀ W,
      Thermal.Slab.boundedField (SUPT.native q).geometry W →
      (positionLaw (gibbs (energy q) d J (fieldOnCell W))).map (configEquiv J) =
        Thermal.Slab.fieldEquilibrium (SUPT.native q) J W)
    (hden : Thermal.Spatial.FieldDensityStatement (energy q) d C) :
    Thermal.Slab.FieldDensityStatement (SUPT.native q) C := by
  intro J hJ W hW A hA
  obtain ⟨hsites, hcounts⟩ := hcell q hK J A hA
  obtain ⟨hint, hbound⟩ := hden A hsites J hJ (fieldOnCell W) (fieldOnCell_small q W hW)
  rw [← hlaw J hJ W hW, (configEquiv J).measurableEmbedding.lintegral_map]
  simp_rw [hcounts]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun X => by
      unfold Thermal.Spatial.cellTotal
      positivity)]
  exact ENNReal.ofReal_le_ofReal hbound

end SFLean.Full.W.AFD
