module

public import SFLean.W.ACAL35.Localization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL35
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def siteBox (v : Site) : Set Point :=
  Set.univ.pi (fun c => Ioo ((v c : ℝ)-1/2) ((v c : ℝ)+1/2))

theorem siteBox_measurable (v : Site) : MeasurableSet (siteBox v) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

theorem siteBox_measure (v : Site) : euclideanLaw (siteBox v) = 1 := by
  change (Measure.pi (fun _ : Fin 3 => (MeasureTheory.volume : Measure ℝ))) (siteBox v) = 1
  rw [siteBox, Measure.pi_pi]
  have h (c : Fin 3) : (MeasureTheory.volume : Measure ℝ)
      (Ioo ((v c : ℝ)-1/2) ((v c : ℝ)+1/2)) = 1 := by
    rw [Real.volume_Ioo]
    norm_num
  simp only [h, Finset.prod_const_one]

theorem siteBox_disjoint {v w : Site} (hvw : v ≠ w) : Disjoint (siteBox v) (siteBox w) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hvw
  funext c
  have hv := hx c (mem_univ c)
  have hw := hy c (mem_univ c)
  have h1 : (v c : ℝ) < (w c : ℝ)+1 := by linarith [hv.1, hv.2, hw.1, hw.2]
  have h2 : (w c : ℝ) < (v c : ℝ)+1 := by linarith [hv.1, hv.2, hw.1, hw.2]
  have h1' : v c < w c+1 := by exact_mod_cast h1
  have h2' : w c < v c+1 := by exact_mod_cast h2
  omega

theorem container_card_le_size (U : Set Point) (hg : geometryValid (.container U))
    (A : Finset Site) (hA : interiorSites (.container U) A) : (A.card : ℝ) ≤ size (.container U) := by
  have hdis : (A : Set Site).PairwiseDisjoint siteBox := by
    intro v _ w _ hvw
    exact siteBox_disjoint hvw
  have hsum : euclideanLaw (⋃ v ∈ A, siteBox v) = (A.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset hdis (fun v _ => siteBox_measurable v)]
    simp only [siteBox_measure, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : (⋃ v ∈ A, siteBox v) ⊆ U := by
    intro x hx
    obtain ⟨v, hv, hx⟩ := Set.mem_iUnion₂.mp hx
    apply hA.2 v hv x
    intro c
    have hh := hx c (mem_univ c)
    apply abs_le.mpr
    constructor <;> linarith [hh.1, hh.2]
  have hm := measure_mono (μ:=euclideanLaw) hsub
  rw [hsum] at hm
  have hh := ENNReal.toReal_mono hg.1.2.2.2.2 hm
  simpa only [ENNReal.toReal_natCast, size] using hh

theorem torus_card_le_size (L : OAI.HardSphere.Length) (hg : geometryValid (.torus L))
    (A : Finset Site) (hA : sitesValid (.torus L) A) : (A.card : ℝ) ≤ size (.torus L) := by
  obtain ⟨K, _, hK⟩ := hg.1
  have hbounds (v : A) (c : Fin 3) : 0 ≤ v.val c ∧ v.val c < (K : ℤ) := by
    have hh := hA v.val v.property c
    rw [hK] at hh
    exact ⟨hh.1, by exact_mod_cast hh.2⟩
  let f : A → (Fin 3 → Fin K) := fun v c =>
    ⟨(v.val c).toNat, by have hh := hbounds v c; omega⟩
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext c
    have hh := congrArg (fun z => (z c).val) h
    have hv := hbounds v c
    have hw := hbounds w c
    dsimp only [f] at hh
    omega
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hc
  have hc' : (A.card : ℝ) ≤ (K : ℝ)^3 := by exact_mod_cast hc
  simpa only [size, hK] using hc'

theorem coordinate_closed_measure_le_one (g : Geometry) (v : Site) (c : Fin 3) :
    (match g with
    | .torus L => realLaw.restrict (Ico 0 L.val)
    | .container _ => realLaw)
      {x : ℝ | coordinateDistance g (Function.update (sitePoint v) c x) (sitePoint v) c ≤ 1/2} ≤ 1 := by
  cases g with
  | container U =>
    simp only [coordinateDistance, Function.update_self, sitePoint]
    have heq : {x : ℝ | |x-(v c : ℝ)| ≤ 1/2} = Icc ((v c : ℝ)-1/2) ((v c : ℝ)+1/2) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [heq]
    change (MeasureTheory.volume : Measure ℝ) _ ≤ 1
    rw [Real.volume_Icc]
    norm_num
  | torus L =>
    let : Fact (0 < L.val) := ⟨L.property⟩
    have hp : MeasurePreserving (fun x : ℝ => (x : AddCircle L.val))
        (realLaw.restrict (Ico 0 L.val)) (MeasureSpace.volume : Measure (AddCircle L.val)) := by
      change MeasurePreserving _ ((MeasureTheory.volume : Measure ℝ).restrict (Ico 0 L.val)) _
      rw [restrict_Ico_eq_restrict_Ioc]
      simpa only [zero_add] using AddCircle.measurePreserving_mk L.val 0
    simp only [coordinateDistance, Function.update_self, sitePoint]
    change (realLaw.restrict (Ico 0 L.val))
      ((fun x : ℝ => (x : AddCircle L.val)) ⁻¹' Metric.closedBall ((v c : ℝ) : AddCircle L.val) (1/2)) ≤ 1
    rw [hp.measure_preimage measurableSet_closedBall.nullMeasurableSet]
    rw [AddCircle.volume_closedBall]
    exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (by norm_num)

theorem central_block_measure_le_one (g : Geometry) (v : Site) :
    pointLaw g {x : Point | ∀ c, coordinateDistance g x (sitePoint v) c ≤ 1/2} ≤ 1 := by
  let laws : Fin 3 → Measure ℝ := fun _ => match g with
    | .torus L => realLaw.restrict (Ico 0 L.val)
    | .container _ => realLaw
  let intervals : Fin 3 → Set ℝ := fun c =>
    {x | coordinateDistance g (Function.update (sitePoint v) c x) (sitePoint v) c ≤ 1/2}
  have heq : {x : Point | ∀ c, coordinateDistance g x (sitePoint v) c ≤ 1/2} =
      Set.univ.pi intervals := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, intervals]
    cases g <;> simp [coordinateDistance]
  have hlaw : pointLaw g = Measure.pi laws := by cases g <;> rfl
  have hfinite : ∀ c, SigmaFinite (laws c) := by
    intro c
    cases g <;> dsimp only [laws, realLaw] <;>
      rw [(stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume] <;> infer_instance
  rw [heq, hlaw, @Measure.pi_pi _ _ _ _ laws hfinite intervals]
  exact (Finset.prod_le_prod (fun c _ => coordinate_closed_measure_le_one g v c)).trans (by simp)

theorem centralRegion_volume_le_card (g : Geometry) (A : Finset Site) :
    regionSize g (centralRegion g A (1/2)) ≤ (A.card : ℝ) := by
  have hs : physicalRegion g ∩ centralRegion g A (1/2) ⊆
      ⋃ v ∈ A, {x : Point | ∀ c, coordinateDistance g x (sitePoint v) c ≤ 1/2} := by
    intro x hx
    obtain ⟨v, hv, hh⟩ := hx.2
    exact Set.mem_iUnion₂.mpr ⟨v, hv, fun c => (hh c).le⟩
  have hm : pointLaw g (physicalRegion g ∩ centralRegion g A (1/2)) ≤ (A.card : ℝ≥0∞) := by
    calc
      _ ≤ _ := measure_mono hs
      _ ≤ ∑ v ∈ A, pointLaw g {x : Point | ∀ c, coordinateDistance g x (sitePoint v) c ≤ 1/2} :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ A, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun v _ => central_block_measure_le_one g v)
      _ = _ := by simp
  exact_mod_cast ENNReal.toReal_mono (by simp : (A.card : ℝ≥0∞) ≠ ⊤) hm

theorem CellVolumeStatement_holds : SFLean.Full.Contrib.ACAL35.CellVolumeStatement := by
  intro g hg A _ hA
  refine ⟨?_, centralRegion_volume_le_card g A⟩
  cases g with
  | container U => exact container_card_le_size U hg A hA
  | torus L => exact torus_card_le_size L hg A hA.1

end SFLean.Full.W.ACAL35
