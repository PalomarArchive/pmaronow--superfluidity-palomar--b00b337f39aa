module

public import SFLean.Full.Contrib.AMM.Comparison
public import SFLean.Full.Contrib.AMM.Payments
public import SFLean.Full.Contrib.AMM.Selection
public import SFLean.W.AMM.Field
public import SFLean.W.AMM.Truncation
public import SFLean.W.AMM.Response
public import SFLean.W.AMM.Free
public import SFLean.W.AMM.Stopping

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AMM
open Thermal.Slab

theorem markedMoment_of_leaves
    (hcommon : CommonSlabDictionaryStatement)
    (hdiameter : DiameterDictionaryStatement) (hregular : RegularDictionaryStatement)
    (hmeas : FrozenStatisticMeasurabilityStatement)
    (hmaximum : GaussianMaximumStatement)
    (hfinite : ExitCountFiniteStatement) (hdet : DeterministicMarkovStatement)
    (hadapt : ExitStopAdaptedStatement)
    (hgrid : GridMarkovFromDeterministicStatement) (hlimit : ExitMarkovFromGridStatement)
    (hlaplace : ExitLaplaceReductionStatement) (hbin : BinGeometryReductionStatement)
    (hexit : ExitKernelSelectionStatement) (hrare : RareKernelSelectionStatement)
    (htube : TubeSelectionStatement) (hinterpolate : InterpolationReductionStatement)
    (hcover : NeighborhoodCoverSupplyStatement)
    (horiginal : OriginalSpectrumStatement) (hsector : SectorSpectrumStatement)
    (hFKdict : SectorFKDictionaryStatement) (htrace : OriginalTraceDictionaryStatement)
    (hmaps : ColorMapsStatement) (hcolor : ColorSpectrumStatement)
    (hgradient : GradientOperatorStatement) (hproduct : WeakProductStatement)
    (htilt : TiltedSpectrumStatement) (hrealize : ProductRealizationStatement)
    (hloop : TiltedLoopTraceStatement)
    (hfieldbound : Fix2.THM2.ColorFieldBoundStatementV2)
    (henvelope : FieldEnvelopeStatement) (hexpect : FieldExpectationStatement)
    (hderivative : FieldDerivativeSupplyStatement)
    (henumerate : OccupationEnumerationStatement) (hfactor : OccupationFactorizationStatement)
    (hheat : AuxiliaryHeatTraceStatement) (hcanonical : CanonicalCycleStatement)
    (hindex : CycleIndexStatement) (hexponential : GrandExponentialStatement)
    (hseries : CycleSeriesBoundStatement) : SUPT.MarkedMomentStatement := by
  intro hFK hTR hSSA hremove hdensity hfree hlaw s hs
  have hprob := SFLean.Full.W.AMM.FreeLawProbabilityStatement_holds
  obtain ⟨Ci, Di, hCi, _, hrem⟩ := hremove hFK hTR hSSA s hs.1
  obtain ⟨Cd, Dd, hCd, _, hden⟩ := hdensity hFK hTR hSSA hremove s hs.1
  obtain ⟨Dl, _, hslab⟩ := hlaw hFK hTR s hs
  obtain ⟨m0, hm0, hgap⟩ := Fix2.THM2.selectGapBase (SUPT.spatial s) Ci
  have hstrong := strongMarkovExit_assembly hprob hdet hadapt
    SFLean.Full.W.AMM.ExitStopApproximationStatement_holds hgrid hlimit
  have hLap := hlaplace hprob hmaximum hstrong
  have hBin := hbin hfinite
  have hlocal := hinterpolate hBin hLap hmaximum hexit hrare htube (SUPT.spatial s) (hfree s hs.1)
  obtain ⟨k₀, hk₀, hkm0, _, hker₀⟩ := Fix2.THM2.selectKernelV2 (SUPT.spatial s)
    (SFLean.Full.W.AMM.spatial_ranges hs) hs.1.2.1 m0 hm0 hlocal hBin
  let D := max 3 (max Di (max Dd Dl))
  let k := raiseFloor k₀ D
  have hk : kernelConstantsValid k := raiseFloor_valid k₀ D hk₀
  have hker : MarkedKernelStatement (SUPT.spatial s) k := raiseFloor_marked _ k₀ D hker₀
  obtain ⟨Cm, hCm, hideal⟩ := ideal_bound hheat hcanonical hindex hexponential hseries
  obtain ⟨C0, hC0, hWbound⟩ := hfieldbound
  let C := max (100000000*Cd) Cm
  have hC : 0 < C := lt_of_lt_of_le hCm (le_max_right _ _)
  refine ⟨k, C, C0, hk, hC, hC0, ?_⟩
  intro q hq hscale hfloor E lam A hlam hsmall
  have hD : D ≤ SUPT.density q := (le_max_right _ _).trans hfloor
  have hDi : SUPT.InRange s Di q := inRange_floor hq
    ((le_max_left Di _).trans ((le_max_right 3 _).trans hD))
  have hDd : SUPT.InRange s Dd q := inRange_floor hq
    ((le_max_left Dd _).trans ((le_max_right Di _).trans ((le_max_right 3 _).trans hD)))
  have hDl : SUPT.InRange s Dl q := inRange_floor hq
    ((le_max_right Dd _).trans ((le_max_right Di _).trans ((le_max_right 3 _).trans hD)))
  obtain ⟨hZ, hremq⟩ := hrem q hDi
  obtain ⟨_, hdenq⟩ := hden q hDd
  have hpart := Fix2.THM2.canonicalPositivity_partition (SUPT.native q) hZ
  have hthermal : ThermalInputsStatement (SUPT.spatial s) k C (SUPT.native q) := by
    apply Fix2.THM2.thermalInputsV2 (SUPT.spatial s) k Ci Cd C hCi hCd
    · change Ci*(2*s.alpha0)+1 ≤ k₀.m0/4
      simpa only [hkm0, SUPT.spatial] using hgap
    · exact le_max_left _ _
    · exact hZ
    · exact hdenq
    · exact hremq
  have hqbasic := SUPT.native_basic s hs q hq
  by_cases hA : A.Nonempty
  · have hnative : markedMoment (SUPT.spatial s) (SUPT.native q) E (sites q A) lam ≤
        ENNReal.ofReal (Real.exp (momentCost k (SUPT.native q) E lam C (sites q A))) := by
      rw [SFLean.Full.W.AMM.MomentTruncationStatement_holds (SUPT.spatial s) _ E (sites q A) lam hlam]
      apply iSup_le
      intro n
      let a : Application := ⟨s, q, k, E, lam, A, n⟩
      have ha : a.Valid := application_valid s hs q hq k hk hscale hfloor hpart E lam hlam A hA n
      have hW : boundedField (SUPT.native q).geometry (field a) :=
        hWbound (SUPT.spatial s) k hk C0 le_rfl (SUPT.native q) E lam (sites q A) n
          hqbasic ((SFLean.Full.W.AMM.sites_nonempty q A).mpr hA) hlam hsmall
      have hfield := SFLean.Full.W.AMM.FieldIntegrationStatement_holds a ha C hthermal hW (hderivative q hqbasic hZ)
        (fun J hJ u hu => (hexpect hcover henvelope a ha C hthermal hW J hJ u hu).2)
      have hratio := colored_ratio a ha C hC.le hthermal hW
        (fun Ci hCi => SFLean.Full.W.AMM.CanonicalPaymentStatement_holds
          SFLean.Full.W.AMM.TimePotentialBoundStatement_holds a ha Ci hCi)
        hfield (hideal C (le_max_right _ _) a ha) hsmall
      have hcmp := truncated_comparison hFK hTR horiginal hsector hFKdict htrace hmaps hcolor
        hgradient hproduct htilt hrealize SFLean.Full.W.AMM.NativeProductTraceStatement_holds
        hloop henumerate hfactor a ha hker hW
      apply hcmp.trans
      have ht : 0 < delta (SUPT.native q) := mul_pos (by norm_num) q.t.property
      have hp := ENNReal.rpow_le_rpow hratio (mul_nonneg ht.le q.T.property.le)
      exact hp.trans_eq (powerCancellation a.k (SUPT.native a.q) a.E a.lam C
        (sites a.q a.A) a.q.T.property a.q.t.property)
    have hmeasure : (purifiedPaths (SUPT.native q)).map (projected q) = SUPT.slab q := by
      rw [SFLean.Full.W.F2SAN006.purifiedPaths_eq_commonPaths _ hqbasic isOpen_univ]
      exact hcommon s hs q hq
    rw [← hmeasure]
    have hmap : (∫⁻ x, ENNReal.ofReal (Real.exp (lam*SUPT.statistic s q E A x))
        ∂(purifiedPaths (SUPT.native q)).map (projected q)) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (lam*SUPT.statistic s q E A (projected q x)))
        ∂purifiedPaths (SUPT.native q) :=
      lintegral_map (((hmeas s hs q hq E A).const_mul lam).exp.ennreal_ofReal)
        (SFLean.Full.W.AMM.projected_measurable q)
    rw [hmap]
    have hdictionary := SFLean.Full.W.AMM.StatisticDictionaryStatement_holds
      hdiameter hregular s hs q hq hscale E A
    have hn := hnative
    simp only [markedMoment, momentCost, SFLean.Full.W.AMM.sites_card, SUPT.native_density] at hn
    dsimp only [SUPT.native] at hdictionary hn ⊢
    simpa only [hdictionary] using hn
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    let : IsProbabilityMeasure (SUPT.slab q) := (hslab q hDl).2.2.1
    simp [hA0, SUPT.statistic]

end SFLean.Full.Contrib.AMM
