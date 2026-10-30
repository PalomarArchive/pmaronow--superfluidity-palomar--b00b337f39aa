module

public import SFLean.W.UFK07S.CutDensity
public import SFLean.W.UFK07S.PeriodicGeometry
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Contrib.BHYP SFLean.Full.Operators

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

def cell : Set (ι → ℝ) := Set.univ.pi (fun _ => Ico 0 L.val)

def cellLaw : Measure (ι → ℝ) :=
  Measure.pi (fun _ => realLebesgue.restrict (Ico 0 L.val))

def liftEndpoint (x : ι → ℝ) (k : ι → ℤ) : ι → ℝ := fun i => x i+L.val*(k i : ℝ)

def tileIndex (x : ι → ℝ) : ι → ℤ := fun i => ⌊x i/L.val⌋

theorem cellLaw_eq_restrict : cellLaw ι L = (coverLaw ι).restrict (cell ι L) := by
  let : SigmaFinite realLebesgue := by unfold realLebesgue; infer_instance
  exact (Measure.restrict_pi_pi _ _).symm

theorem measurableSet_cell : MeasurableSet (cell ι L) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem cellLaw_ae_mem : ∀ᵐ x ∂cellLaw ι L, x ∈ cell ι L := by
  rw [cellLaw_eq_restrict]
  exact ae_restrict_mem (measurableSet_cell ι L)

theorem cellLaw_project : (cellLaw ι L).map (periodicProject ι L) = periodicLaw ι L := by
  let : IsLocallyFiniteMeasure realLebesgue := by unfold realLebesgue; infer_instance
  let : IsFiniteMeasure (realLebesgue.restrict (Ico 0 L.val)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  exact Measure.pi_map_pi fun _ => (AddCircle.continuous_mk' L.val).measurable.aemeasurable

theorem representative_project {x : ι → ℝ} (hx : x ∈ cell ι L) :
    periodicRepresentative ι L (periodicProject ι L x) = x := by
  funext i
  exact AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using hx i (mem_univ i))

theorem tileIndex_lift {x : ι → ℝ} (hx : x ∈ cell ι L) (k : ι → ℤ) :
    tileIndex ι L (liftEndpoint ι L x k) = k := by
  funext i
  apply Int.floor_eq_iff.mpr
  have hh := hx i (mem_univ i)
  change (k i : ℝ) ≤ (x i+L.val*(k i : ℝ))/L.val ∧
    (x i+L.val*(k i : ℝ))/L.val < (k i : ℝ)+1
  constructor
  · apply (le_div_iff₀ L.property).mpr
    nlinarith [hh.1]
  · apply (div_lt_iff₀ L.property).mpr
    nlinarith [hh.2]

theorem tile_eq_image (k : ι → ℤ) :
    tileIndex ι L ⁻¹' {k} = (fun x => liftEndpoint ι L x k) '' cell ι L := by
  ext x
  constructor
  · intro hx
    have hk : tileIndex ι L x = k := hx
    let y : ι → ℝ := fun i => x i-L.val*(k i : ℝ)
    refine ⟨y, ?_, ?_⟩
    · intro i _
      have hf := Int.floor_le (x i/L.val)
      have hg := Int.lt_floor_add_one (x i/L.val)
      have hki : ⌊x i/L.val⌋ = k i := congrFun hk i
      rw [hki] at hf hg
      change 0 ≤ x i-L.val*(k i : ℝ) ∧ x i-L.val*(k i : ℝ) < L.val
      constructor
      · nlinarith [(le_div_iff₀ L.property).mp hf]
      · nlinarith [(div_lt_iff₀ L.property).mp hg]
    · funext i
      change x i-L.val*(k i : ℝ)+L.val*(k i : ℝ) = x i
      ring
  · rintro ⟨y, hy, rfl⟩
    exact tileIndex_lift ι L hy k

theorem coverLaw_tiling :
    Measure.sum (fun k : ι → ℤ => (cellLaw ι L).map (fun x => liftEndpoint ι L x k)) =
      coverLaw ι := by
  let : Measure.IsAddRightInvariant (coverLaw ι) := by
    unfold coverLaw realLebesgue
    infer_instance
  have htile (k : ι → ℤ) :
      (cellLaw ι L).map (fun x => liftEndpoint ι L x k) =
        (coverLaw ι).restrict (tileIndex ι L ⁻¹' {k}) := by
    let f := Homeomorph.addRight (fun i => L.val*(k i : ℝ))
    have hf : MeasurePreserving f (coverLaw ι) (coverLaw ι) := measurePreserving_add_right _ _
    rw [tile_eq_image, cellLaw_eq_restrict]
    change ((coverLaw ι).restrict (cell ι L)).map f =
      (coverLaw ι).restrict (f '' cell ι L)
    have he := f.measurableEmbedding.restrict_map (coverLaw ι) (f '' cell ι L)
    rw [hf.map_eq, f.injective.preimage_image] at he
    exact he.symm
  simp_rw [htile]
  have hd : Pairwise (fun k l : ι → ℤ => Disjoint (tileIndex ι L ⁻¹' {k}) (tileIndex ι L ⁻¹' {l})) :=
    fun k l hkl => (disjoint_singleton.mpr hkl).preimage _
  have hc : (⋃ k : ι → ℤ, tileIndex ι L ⁻¹' {k}) = univ := by ext x; simp
  rw [← Measure.restrict_iUnion hd (fun k =>
    (by unfold tileIndex; fun_prop : Measurable (tileIndex ι L)) (measurableSet_singleton k)),
    hc, Measure.restrict_univ]

theorem lintegral_cover_tiling (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂coverLaw ι) =
      ∑' k : ι → ℤ, ∫⁻ x, f (liftEndpoint ι L x k) ∂cellLaw ι L := by
  rw [← coverLaw_tiling ι L, lintegral_sum_measure]
  exact tsum_congr fun k => lintegral_map hf (by unfold liftEndpoint; fun_prop)

theorem project_lift (x : ι → ℝ) (k : ι → ℤ) :
    periodicProject ι L (liftEndpoint ι L x k) = periodicProject ι L x := by
  funext i
  change ((x i+L.val*(k i : ℝ) : ℝ) : AddCircle L.val) = (x i : AddCircle L.val)
  rw [mul_comm L.val, ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

end SFLean.Full.W.UFK07S
