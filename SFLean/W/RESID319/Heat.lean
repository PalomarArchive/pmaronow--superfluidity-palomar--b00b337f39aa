module

public import SFLean.Full.Contrib.RESID319.Residuals
public import SFLean.W.RESID319.Maps
public import SFLean.W.RESID319.Pairing
public import SFLean.W.RESID319.Permutation
public import SFLean.W.WSFK.Law

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID319
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Contrib.RESID06 SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

theorem labelledPotential_measurable (q : SUPT.Job) (J : ℕ)
    (W : Defs.Paths.R3 → ℝ) (hW : Measurable W) :
    Measurable (labelledPotential q J W) := by
  apply Measurable.neg
  exact Finset.measurable_sum _ fun i _ =>
    hW.comp ((measurable_pi_apply i).comp (PATH012.measurable_representative J (SUPT.length q)))

theorem labelledPotential_bound (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W)
    (X : Defs.Paths.Configuration J (SUPT.length q)) :
    |labelledPotential q J W X| ≤ J := by
  rw [labelledPotential, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun i _ => (hW.2.1 _).1)]
  calc
    _ ≤ ∑ _i : Fin J, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hW.2.1 _).2
    _ = _ := by simp

theorem native_labelled_heat_intertwining
    (hweak : NativeWeakFieldExtensionStatement)
    (q : SUPT.Job) (hp : parametersValid (energy q)) (J : ℕ) (hJ : 0 < J) (hJN : J ≤ q.N)
    (hn : nonzeroSector (energy q).geometry (radius (energy q)) J)
    (W : Defs.Paths.R3 → ℝ) (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W)
    (D : Fix2.SAND.SectorData (d := 3) (labelledGeometry q J))
    (L : Thermal.Sandwich.Hamiltonian (LabelledSpace q J) (D.index (uncoloured J)))
    (hmodel : LinkedFieldModel q J W D L)
    [CompleteSpace (nativeCarrier q J)]
    (K : Thermal.Sandwich.Hamiltonian (nativeCarrier q J) ℕ)
    (hK : Thermal.Sandwich.HeatRegular K) (hbasis : NativeEigenbasis q J W K)
    (t : ℝ) (ht : 0 < t) :
    (carrierRestriction q J).comp (Thermal.Sandwich.heat K t) =
      (Thermal.Sandwich.heat L t).comp (carrierRestriction q J) := by
  apply SDX036.heat_intertwining K L hK hmodel.2.2.1 (carrierRestriction q J) _ t ht
  intro k j hne
  obtain ⟨u, hu, hs⟩ := hbasis k
  have he := (hweak q hp J hJ hJN hn W hW D L hmodel (K.energy k) u hu (K.basis k) hs).2
    (L.basis j) (SDX036.basis_mem_formDomain L j)
  rw [SDX036.formPair_basis_left] at he
  have hz : ((L.energy j : ℂ) - (K.energy k : ℂ)) *
      inner ℂ (L.basis j) (carrierRestriction q J (K.basis k)) = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))

theorem NativeFieldHeatPairingStatement_of_residuals
    (hreal : NativeLabelledFieldRealizationStatement)
    (hweak : NativeWeakFieldExtensionStatement)
    (hpath : NativeFieldPathTransportStatement) : NativeFieldHeatPairingStatement := by
  intro hFK q hp J hJ hJN hn W hW
  let : IsClosed (nativeCarrier q J : Set (Scalar (energy q).geometry J)) :=
    Submodule.isClosed_topologicalClosure _
  let : CompleteSpace (nativeCarrier q J) := inferInstance
  intro K hK hbasis f g
  obtain ⟨D, L, hmodel⟩ := hreal q hp J hJ hJN hn W hW
  have hrep := hFK J 0 (SUPT.length q) (labelledGeometry q J) D hmodel.1
    (labelledGeometry_colorBounds q J) hmodel.2.1 (uncoloured J) (labelledPotential q J W)
    (labelledPotential_measurable q J W hW.1) ⟨J, labelledPotential_bound q J W hW⟩
    L hmodel.2.2.1 hmodel.2.2.2 (halfTime q)
  let : IsFiniteMeasure (labelledGeometry q J).law :=
    WSFK.sector_law_finite (labelledGeometry q J) hmodel.1
  have hheat := congrArg (fun T : nativeCarrier q J →L[ℂ] LabelledSpace q J => T f)
    (native_labelled_heat_intertwining hweak q hp J hJ hJN hn W hW D L hmodel K hK hbasis
      (halfTime q).val (halfTime q).property)
  let μ := (labelledGeometry q J).law.restrict
    (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))
  let k := fun X Y : Defs.Paths.Configuration J (SUPT.length q) =>
    (SUPT.colorPathKernel (SUPT.length q) (labelledGeometry q J) (uncoloured J)
      (labelledPotential q J W) (halfTime q) X Y).toReal
  have hpair := represented_pairing μ (Thermal.Sandwich.heat L (halfTime q).val) k hrep.2
    (labelledRestriction q J f.val) (labelledRestriction q J g)
  have hi := kernel_pair_integrable μ k hrep.2.1
    (labelledRestriction q J f.val) (labelledRestriction q J g)
  have hpath' := hpath q J W hW f.val g hi
  calc
    _ = ∫ XY : Config J × Config J,
        star (g XY.1) * labelledKernel q J W XY.1 XY.2 * f.val XY.2
        ∂(configLaw (energy q).geometry J).prod (configLaw (energy q).geometry J) :=
      halfWeight_pairing_eq_labelled q hp J W hW f g
    _ = inner ℂ (labelledRestriction q J g)
        (Thermal.Sandwich.heat L (halfTime q).val (carrierRestriction q J f)) :=
      hpath'.trans hpair
    _ = inner ℂ (labelledRestriction q J g)
        (carrierRestriction q J (Thermal.Sandwich.heat K (halfTime q).val f)) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hheat
      rw [hheat]
    _ = _ := restriction_pairing q hp J g (Thermal.Sandwich.heat K (halfTime q).val f)

end SFLean.Full.W.RESID319
