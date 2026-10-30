module

public import SFLean.W.RESID409S.Smooth
public import SFLean.W.F2SAN001.Forms
public import SFLean.W.RESID220.Forms
public import SFLean.W.THW018.CarrierDensity
public import SFLean.W.RESID319.Maps

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID409S
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

abbrev closedCore (q : SUPT.Job) (J : ℕ) : Set (QuotientJet q J) :=
  closure (Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
    (SUPT.torusCharts (SUPT.length q)) (uncoloured J))

theorem nativeJet_mem (q : SUPT.Job) (J : ℕ) {z : QuotientJet q J}
    (hz : z ∈ closedCore q J) :
    nativeJet q J z ∈ formDomain (energy q).geometry (radius (energy q)) J univ false := by
  rw [← nativeJet_closed_image]
  exact ⟨z, hz, rfl⟩

theorem quotientJet_mem (q : SUPT.Job) (J : ℕ) {v : Jet (energy q).geometry J}
    (hv : v ∈ formDomain (energy q).geometry (radius (energy q)) J univ false) :
    quotientJet q J v ∈ closedCore q J ∧ nativeJet q J (quotientJet q J v) = v := by
  rw [← nativeJet_closed_image] at hv
  obtain ⟨z, hz, rfl⟩ := hv
  rw [quotient_native]
  exact ⟨hz, rfl⟩

theorem closedCore_scalar_injective (q : SUPT.Job) (J : ℕ) :
    Set.InjOn (fun z : QuotientJet q J => z none) (closedCore q J) := by
  intro u hu v hv he
  have hn : nativeJet q J u = nativeJet q J v :=
    THX001.form_scalar_injOn _ _ _ _ false (nativeJet_mem q J hu) (nativeJet_mem q J hv)
      (congrArg (labelledExtension q J) he)
  have hh := congrArg (quotientJet q J) hn
  simpa only [quotient_native] using hh

theorem quotient_closedForm (q : SUPT.Job) (J : ℕ) :
    Operators.IsClosedForm (closedCore q J)
      (F2SAN001.sectorJetValue (labelledGeometry q J) 3 (uncoloured J)) :=
  F2SAN001.sectorClosedForm_of_injective _ _ 3 (by norm_num) _
    (closedCore_scalar_injective q J)

theorem nativeJet_pair (q : SUPT.Job) (J : ℕ) (z w : QuotientJet q J) :
    F2SAN001.sectorJetPair (labelledGeometry q J) 3 (uncoloured J) z w =
      formPair (fun _ => 0) (nativeJet q J z) (nativeJet q J w) := by
  simp only [F2SAN001.sectorJetPair, Thermal.Sandwich.kineticCoefficient,
    Thermal.Sandwich.sectorGap, uncoloured, Finset.sum_const_zero,
    Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul,
    formPair, particleSum, zero_mul, integral_zero, sub_zero, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro c _
  exact ((labelledExtension q J).inner_map_map _ _).symm

theorem extension_mem_labelledCarrier (q : SUPT.Job) (hp : parametersValid (energy q))
    (J : ℕ) (f : LabelledSpace q J) :
    labelledExtension q J f ∈ scalarCarrier (energy q).geometry (radius (energy q)) J false := by
  rw [THW018.CarrierDensityStatement_holds _ hp.1]
  refine ⟨?_, by simp⟩
  let Z := Challenge.V2.L2Correspondence.zeroExtension (labelledGeometry q J).law
    (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))
    (labelledAllowed_measurable q J) f
  have hcoe : labelledExtension q J f =ᵐ[configLaw (energy q).geometry J]
      (fun X => Z (OAI.HardSphere.project J (SUPT.length q) X)) :=
    Lp.coeFn_compMeasurePreserving Z (THW003.project_preserving J (SUPT.length q))
  have hz := (THW003.project_preserving J (SUPT.length q)).quasiMeasurePreserving.ae
    (Challenge.V2.L2Correspondence.zeroExtension_supported (labelledGeometry q J).law
      (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))
      (labelledAllowed_measurable q J) f)
  filter_upwards [hcoe, hz] with X hx hX hnot
  rw [hx]
  exact hX (fun h => hnot ((RESID319.labelledAllowed_project q J X).mp h))

end SFLean.Full.W.RESID409S
