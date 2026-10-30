module

public import SFLean.Full.Contrib.AMM.TraceLeaves
public import SFLean.W.AMM.Operators

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AMM
open Thermal.Slab

theorem species_partition (henum : OccupationEnumerationStatement)
    (hfactor : OccupationFactorizationStatement) (a : Application) (ha : a.Valid)
    (hW : boundedField (SUPT.native a.q).geometry (field a)) :
    coloredLoop a (field a) = coloredPartition a.k (SUPT.native a.q) a.E a.lam
      (sites a.q a.A) a.nstar := by
  rw [henum a ha (field a) hW]
  apply Finset.sum_congr rfl
  intro o _
  change (if occupationTotal a o ≤ a.q.N then occupationLoop a (field a) o else 0) =
    if occupationTotal a o ≤ a.q.N then
      fieldPartition (SUPT.native a.q) (a.q.N-occupationTotal a o) (field a) *
        ∏ n : Fin (a.nstar+1), idealCanonical (SUPT.native a.q).geometry (sites a.q a.A)
          n (o n) (beta (SUPT.native a.q)) (gap a.k (SUPT.native a.q) n) (field a) else 0
  split_ifs with h
  · exact hfactor a ha (field a) hW o h
  · rfl

theorem truncated_comparison
    (hFK : SUPT.ScalarFKStatement) (hTR : SUPT.ProductTraceStatement)
    (horiginal : OriginalSpectrumStatement) (hsector : SectorSpectrumStatement)
    (hFKdict : SectorFKDictionaryStatement) (htrace : OriginalTraceDictionaryStatement)
    (hmaps : ColorMapsStatement) (hcolor : ColorSpectrumStatement)
    (hgrad : GradientOperatorStatement) (hproduct : WeakProductStatement)
    (htilt : TiltedSpectrumStatement) (hrealize : ProductRealizationStatement)
    (hnative : NativeProductTraceStatement) (hloop : TiltedLoopTraceStatement)
    (henum : OccupationEnumerationStatement) (hfactor : OccupationFactorizationStatement)
    (a : Application) (ha : a.Valid)
    (hkernel : MarkedKernelStatement (SUPT.spatial a.s) a.k)
    (hW : boundedField (SUPT.native a.q).geometry (field a)) :
    truncatedMoment (SUPT.spatial a.s) (SUPT.native a.q) a.E (sites a.q a.A) a.lam a.nstar ≤
      (coloredPartition a.k (SUPT.native a.q) a.E a.lam (sites a.q a.A) a.nstar /
        partition (SUPT.native a.q))^(delta (SUPT.native a.q)*a.q.T.val) := by
  obtain ⟨hkv, hq, hα, hsc, hfloor, hA, hlat, hlam, hZq⟩ := ha.2.2
  obtain ⟨I, hI, K₀, h₀⟩ := horiginal hFK a ha
  let : Countable I := hI
  obtain ⟨D, _, hD⟩ := hsector a ha
  obtain ⟨J, hJ, K, hK⟩ := hcolor a ha D hD
  let : Countable J := hJ
  obtain ⟨M, hM⟩ := hmaps a ha
  obtain ⟨G, hG⟩ := hgrad a ha
  have ht : 0 < delta (SUPT.native a.q) := by
    change 0 < 2*a.q.t.val
    exact mul_pos (by norm_num) a.q.t.property
  have hprod := hproduct a ha M hM D hD J K hK G hG
  obtain ⟨L, hL, htilted⟩ := htilt a ha M hM D hD J K hK G hG
    hK.1 ht hM.2.1 hG.1
  have hbind : Fix2.SAND.SlabPathBinding (slabData a M K₀ K L G) a.pathJob :=
    ⟨rfl, htrace hTR a ha I K₀ h₀, rfl, rfl⟩
  have hfinite := SFLean.Full.W.F2SAN009.PathKernelFinitenessStatementV2_holds a.pathJob ha.2.2
  obtain ⟨B, hB, hsf, b, T₀, T₁, hreal⟩ := hrealize a ha M hM D hD
    (hFKdict hFK a ha D hD _ ht) I J K₀ K L h₀ hK G
  have hm := Fix2.SAND.slabMomentTraceDominationV2 (slabData a M K₀ K L G) a.pathJob
    b (originalInclusion a) T₀ T₁ _ _ hB hsf hbind ha.2.2 hfinite hkernel
    (SFLean.Full.W.F2SAN005.MarkedColorDominationStatementV2_holds a.pathJob)
    (SFLean.Full.W.F2SAN006.KernelMomentIdentityStatementV2_holds a.pathJob)
    hreal (hnative hTR a ha) (SFLean.Full.W.SDX027.SymmetricTraceRestrictionStatement_holds _ _)
  have hZ := SFLean.Full.W.F2SAN006.partitionReal_pos a.pathJob ha.2.2
  have hvalid : Thermal.Sandwich.SlabValid (slabData a M K₀ K L G) :=
    ⟨⟨ht, hK.1, hL, hM.2.1, hG.1, hprod, htilted⟩, h₀.1,
      hq.2.2.2.2.2.2.2.2, by simpa only [hbind.2.1] using hZ, hM.2.2.1⟩
  have hbound := SFLean.Full.W.AMM.operatorComparison (slabData a M K₀ K L G) hm hvalid
  obtain ⟨hloopfin, hlooptrace⟩ := hloop hFK hTR a ha hW M hM D hD J K L hK G hG hL htilted
  have hspecies := species_partition henum hfactor a ha hW
  rw [hspecies] at hloopfin hlooptrace
  have hZp : partition (SUPT.native a.q) ≠ 0 := hZq.1.ne'
  have hratiofin : coloredPartition a.k (SUPT.native a.q) a.E a.lam
      (sites a.q a.A) a.nstar / partition (SUPT.native a.q) ≠ ⊤ :=
    ENNReal.div_ne_top hloopfin hZp
  have hpowfin := ENNReal.rpow_ne_top_of_nonneg (mul_nonneg ht.le a.q.T.property.le)
    hratiofin
  apply (ENNReal.toReal_le_toReal
    (SFLean.Full.W.F2SAN006.truncatedMoment_finite a.pathJob ha.2.2) hpowfin).mp
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_div]
  have hexp : delta (SUPT.native a.q)/beta (SUPT.native a.q) =
      delta (SUPT.native a.q)*a.q.T.val := by simp [beta, div_eq_mul_inv, SUPT.native]
  change a.pathJob.moment ≤
    (Thermal.Sandwich.heatTrace L (beta (SUPT.native a.q)) /
      Thermal.Sandwich.heatTrace K₀ (beta (SUPT.native a.q))) ^
      (delta (SUPT.native a.q)/beta (SUPT.native a.q)) at hbound
  rw [hlooptrace, htrace hTR a ha I K₀ h₀, hexp] at hbound
  exact hbound

end SFLean.Full.Contrib.AMM
