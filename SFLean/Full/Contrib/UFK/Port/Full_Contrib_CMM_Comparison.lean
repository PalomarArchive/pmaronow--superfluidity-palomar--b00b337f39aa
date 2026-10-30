module

public import SFLean.Full.Contrib.CMM.Comparison
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_Dict
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CMM_OperatorLeaves

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CMM


open MeasureTheory Set
open scoped ENNReal BigOperators
open Thermal.Slab

theorem P_Contrib_CMM_truncated_comparison
    (hFK : SFLean.Full.Contrib.UFK.BasisStatement)
    (horiginal : SFLean.Full.Contrib.UFK.P_Contrib_CMM_OriginalSpectrumStatement) (hsector : _root_.SFLean.Full.Contrib.CMM.SectorSpectrumStatement)
    (hFKdict : SFLean.Full.Contrib.UFK.P_Contrib_CMM_SectorFKDictionaryStatement) (htrace : _root_.SFLean.Full.Contrib.CMM.OriginalTraceDictionaryStatement)
    (hmaps : _root_.SFLean.Full.Contrib.CMM.ColorMapsStatement) (hcolor : _root_.SFLean.Full.Contrib.CMM.ColorSpectrumStatement)
    (hgrad : _root_.SFLean.Full.Contrib.CMM.GradientOperatorStatement) (hproduct : _root_.SFLean.Full.Contrib.CMM.WeakProductStatement)
    (htilt : _root_.SFLean.Full.Contrib.CMM.TiltedSpectrumStatement) (hrealize : _root_.SFLean.Full.Contrib.CMM.ProductRealizationStatement)
    (hnative : _root_.SFLean.Full.Contrib.CMM.NativeProductTraceStatement) (hloop : SFLean.Full.Contrib.UFK.P_Contrib_CMM_TiltedLoopTraceStatement)
    (henum : _root_.SFLean.Full.Contrib.CMM.OccupationEnumerationStatement) (hfactor : _root_.SFLean.Full.Contrib.CMM.OccupationFactorizationStatement)
    (a : _root_.SFLean.Full.Contrib.CMM.Application) (ha : a.Valid)
    (hkernel : _root_.SFLean.Full.Thermal.Slab.MarkedKernelStatement a.s a.constants)
    (hW : _root_.SFLean.Full.Thermal.Slab.boundedField a.q.geometry (_root_.SFLean.Full.Contrib.CMM.field a)) :
    _root_.SFLean.Full.Thermal.Slab.truncatedMoment a.s a.q a.event (a.sites) a.lam a.nstar ≤
      (_root_.SFLean.Full.Thermal.Slab.coloredPartition a.constants a.q a.event a.lam (a.sites) a.nstar /
        _root_.SFLean.Full.Thermal.Slab.partition a.q)^(_root_.SFLean.Full.Thermal.Slab.delta a.q*a.q.T) := by
  have hv := ha
  obtain ⟨hkv, hq, hα, hsc, hfloor, hA, hlat, hlam, hZq⟩ := hv
  obtain ⟨I, hI, K₀, h₀⟩ := horiginal hFK a ha
  let : _root_.Countable I := hI
  obtain ⟨D, _, hD⟩ := hsector a ha
  obtain ⟨J, hJ, K, hK⟩ := hcolor a ha D hD
  let : _root_.Countable J := hJ
  obtain ⟨M, hM⟩ := hmaps a ha
  obtain ⟨G, hG⟩ := hgrad a ha
  have ht : 0 < _root_.SFLean.Full.Thermal.Slab.delta a.q := by
    change 0 < 2*a.q.t
    exact _root_.mul_pos (by norm_num) (_root_.SFLean.Full.W.CMM.time_pos a ha)
  have hprod := hproduct a ha M hM D hD J K hK G hG
  obtain ⟨L, hL, htilted⟩ := htilt a ha M hM D hD J K hK G hG
    hK.1 ht hM.2.1 hG.1
  have hbind : _root_.SFLean.Full.Fix2.SAND.SlabPathBinding (_root_.SFLean.Full.Contrib.CMM.slabData a M K₀ K L G) a :=
    ⟨_root_.rfl, htrace a ha I K₀ h₀, _root_.rfl, _root_.rfl⟩
  have hfinite := _root_.SFLean.Full.W.F2SAN009.PathKernelFinitenessStatementV2_holds a ha
  obtain ⟨B, hB, hsf, b, T₀, T₁, hreal⟩ := hrealize a ha M hM D hD
    (hFKdict hFK a ha D hD _ ht) I J K₀ K L h₀ hK G
  have hm := _root_.SFLean.Full.Fix2.SAND.slabMomentTraceDominationV2 (_root_.SFLean.Full.Contrib.CMM.slabData a M K₀ K L G) a
    b (_root_.SFLean.Full.Contrib.CMM.originalInclusion a) T₀ T₁ _ _ hB hsf hbind ha hfinite hkernel
    (_root_.SFLean.Full.W.F2SAN005.MarkedColorDominationStatementV2_holds a)
    (_root_.SFLean.Full.W.F2SAN006.KernelMomentIdentityStatementV2_holds a)
    hreal (hnative a ha) (_root_.SFLean.Full.W.SDX027.SymmetricTraceRestrictionStatement_holds _ _)
  have hZ := _root_.SFLean.Full.W.F2SAN006.partitionReal_pos a ha
  have hvalid : _root_.SFLean.Full.Thermal.Sandwich.SlabValid (_root_.SFLean.Full.Contrib.CMM.slabData a M K₀ K L G) :=
    ⟨⟨ht, hK.1, hL, hM.2.1, hG.1, hprod, htilted⟩, h₀.1,
      hq.2.2.2.2.2.2.2.2, by simpa only [hbind.2.1] using hZ, hM.2.2.1⟩
  have hbound := _root_.SFLean.Full.W.AMM.operatorComparison (_root_.SFLean.Full.Contrib.CMM.slabData a M K₀ K L G) hm hvalid
  obtain ⟨hloopfin, hlooptrace⟩ := hloop hFK a ha hW M hM D hD J K L hK G hG hL htilted
  have hspecies := _root_.SFLean.Full.Contrib.CMM.species_partition henum hfactor a ha hW
  rw [hspecies] at hloopfin hlooptrace
  have hZp : _root_.SFLean.Full.Thermal.Slab.partition a.q ≠ 0 := hZq.1.ne'
  have hratiofin : _root_.SFLean.Full.Thermal.Slab.coloredPartition a.constants a.q a.event a.lam
      (a.sites) a.nstar / _root_.SFLean.Full.Thermal.Slab.partition a.q ≠ ⊤ :=
    _root_.ENNReal.div_ne_top hloopfin hZp
  have hpowfin := _root_.ENNReal.rpow_ne_top_of_nonneg (_root_.mul_nonneg ht.le (_root_.SFLean.Full.W.CMM.temperature_pos a ha).le)
    hratiofin
  apply (_root_.ENNReal.toReal_le_toReal
    (_root_.SFLean.Full.W.F2SAN006.truncatedMoment_finite a ha) hpowfin).mp
  rw [← _root_.ENNReal.toReal_rpow, _root_.ENNReal.toReal_div]
  have hexp : _root_.SFLean.Full.Thermal.Slab.delta a.q/_root_.SFLean.Full.Thermal.Slab.beta a.q =
      _root_.SFLean.Full.Thermal.Slab.delta a.q*a.q.T := by simp [_root_.SFLean.Full.Thermal.Slab.beta, _root_.div_eq_mul_inv]
  change a.moment ≤
    (_root_.SFLean.Full.Thermal.Sandwich.heatTrace L (_root_.SFLean.Full.Thermal.Slab.beta a.q) /
      _root_.SFLean.Full.Thermal.Sandwich.heatTrace K₀ (_root_.SFLean.Full.Thermal.Slab.beta a.q)) ^
      (_root_.SFLean.Full.Thermal.Slab.delta a.q/_root_.SFLean.Full.Thermal.Slab.beta a.q) at hbound
  rw [hlooptrace, htrace a ha I K₀ h₀, hexp] at hbound
  exact hbound

end SFLean.Full.Contrib.UFK
