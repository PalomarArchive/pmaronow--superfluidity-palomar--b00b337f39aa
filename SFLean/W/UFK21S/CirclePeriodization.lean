module

public import SFLean.W.HFKA06.KernelBounds
public import SFLean.W.OPW001.NamedLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK21S

open Contrib.BHYP

def circleRepresentative (L : Operators.Length) (x : AddCircle L.val) : ℝ :=
  (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 x).val

theorem measurable_circleRepresentative (L : Operators.Length) :
    Measurable (circleRepresentative L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco L.val 0).measurable

theorem circleRepresentative_preserving (L : Operators.Length) :
    MeasurePreserving (circleRepresentative L) (Operators.circleLaw L)
      (Operators.realLebesgue.restrict (Ico 0 L.val)) := by
  refine ⟨measurable_circleRepresentative L, ?_⟩
  rw [Operators.circleLaw, Measure.map_map (measurable_circleRepresentative L)
    AddCircle.measurable_mk']
  calc
    _ = (Operators.realLebesgue.restrict (Ico 0 L.val)).map id := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (by simpa using hx))
    _ = _ := Measure.map_id

theorem realLebesgue_tiling (L : Operators.Length) :
    Measure.sum (fun k : ℤ =>
      (Operators.realLebesgue.restrict (Ico 0 L.val)).map
        (fun x : ℝ => x + L.val * (k : ℝ))) = Operators.realLebesgue := by
  let : Measure.IsAddRightInvariant Operators.realLebesgue := by
    unfold Operators.realLebesgue
    infer_instance
  let idx (x : ℝ) : ℤ := ⌊x / L.val⌋
  have hidx : Measurable idx := by dsimp [idx]; fun_prop
  have htile (k : ℤ) :
      idx ⁻¹' {k} = (fun x : ℝ => x + L.val * (k : ℝ)) '' Ico 0 L.val := by
    ext x
    constructor
    · intro hx
      have hk : ⌊x / L.val⌋ = k := hx
      have hl := (Int.floor_eq_iff.mp hk).1
      have hr := (Int.floor_eq_iff.mp hk).2
      refine ⟨x - L.val * (k : ℝ), ⟨?_, ?_⟩, by ring⟩
      · nlinarith [(le_div_iff₀ L.property).mp hl]
      · nlinarith [(div_lt_iff₀ L.property).mp hr]
    · rintro ⟨y, hy, rfl⟩
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ L.property).mpr
        nlinarith [hy.1]
      · apply (div_lt_iff₀ L.property).mpr
        nlinarith [hy.2]
  have hm (k : ℤ) :
      (Operators.realLebesgue.restrict (Ico 0 L.val)).map
        (fun x : ℝ => x + L.val * (k : ℝ)) =
        Operators.realLebesgue.restrict (idx ⁻¹' {k}) := by
    let e := Homeomorph.addRight (L.val * (k : ℝ))
    have hp : MeasurePreserving e Operators.realLebesgue Operators.realLebesgue :=
      measurePreserving_add_right Operators.realLebesgue (L.val * (k : ℝ))
    rw [htile]
    change (Operators.realLebesgue.restrict (Ico 0 L.val)).map e =
      Operators.realLebesgue.restrict (e '' Ico 0 L.val)
    have he := e.measurableEmbedding.restrict_map Operators.realLebesgue (e '' Ico 0 L.val)
    rw [hp.map_eq, e.injective.preimage_image] at he
    exact he.symm
  simp_rw [hm]
  have hd : Pairwise (fun k l : ℤ => Disjoint (idx ⁻¹' {k}) (idx ⁻¹' {l})) := by
    intro k l hkl
    exact (disjoint_singleton.mpr hkl).preimage _
  have hc : (⋃ k : ℤ, idx ⁻¹' {k}) = univ := by ext x; simp
  rw [← Measure.restrict_iUnion hd (fun k => hidx (measurableSet_singleton k)),
    hc, Measure.restrict_univ]

theorem circle_periodization_lintegral (L : Operators.Length) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, ∑' k : ℤ, f (circleRepresentative L x + L.val * (k : ℝ))
      ∂Operators.circleLaw L) = ∫⁻ x, f x ∂Operators.realLebesgue := by
  rw [lintegral_tsum (fun k : ℤ => show AEMeasurable
    (fun x : AddCircle L.val => f (circleRepresentative L x + L.val * (k : ℝ)))
      (Operators.circleLaw L) from (hf.comp
        ((measurable_circleRepresentative L).add_const _)).aemeasurable)]
  rw [← realLebesgue_tiling L, lintegral_sum_measure]
  apply tsum_congr
  intro k
  rw [lintegral_map hf (by fun_prop)]
  exact (circleRepresentative_preserving L).lintegral_comp
    (show Measurable (fun x : ℝ => f (x + L.val * (k : ℝ))) from
      hf.comp (by fun_prop))

def scalarGaussian (a x y : ℝ) : ℝ :=
  (4 * Real.pi * a) ^ (-1 / 2 : ℝ) * Real.exp (-(y-x)^2 / (4*a))

theorem scalarGaussian_nonneg (a : ℝ) (ha : 0 ≤ a) (x y : ℝ) :
    0 ≤ scalarGaussian a x y := by
  unfold scalarGaussian
  positivity

theorem scalarGaussian_pdf (a : ℝ) (ha : 0 < a) (x y : ℝ) :
    scalarGaussian a x y = ProbabilityTheory.gaussianPDFReal x
      ⟨2*a, by positivity⟩ y := by
  change (4 * Real.pi * a) ^ (-1 / 2 : ℝ) * Real.exp (-(y-x)^2 / (4*a)) =
    (Real.sqrt (2 * Real.pi * (2*a)))⁻¹ * Real.exp (-(y-x)^2 / (2*(2*a)))
  rw [show 2 * Real.pi * (2*a) = 4 * Real.pi * a by ring,
    show 2*(2*a) = 4*a by ring]
  rw [Real.rpow_div_two_eq_sqrt (-1) (by positivity), Real.rpow_neg_one]

theorem measurable_scalarGaussian (a : ℝ) :
    Measurable (fun z : ℝ × ℝ => scalarGaussian a z.1 z.2) := by
  unfold scalarGaussian
  fun_prop

def circleGaussian (L : Operators.Length) (a x : ℝ) (y : AddCircle L.val) : ℝ≥0∞ :=
  ∑' k : ℤ, ENNReal.ofReal
    (scalarGaussian a x (circleRepresentative L y + L.val * (k : ℝ)))

theorem measurable_circleGaussian (L : Operators.Length) (a : ℝ) :
    Measurable (fun z : ℝ × AddCircle L.val => circleGaussian L a z.1 z.2) := by
  unfold circleGaussian
  apply Measurable.tsum
  intro k
  exact ((measurable_scalarGaussian a).comp
    (measurable_fst.prodMk (((measurable_circleRepresentative L).comp measurable_snd).add_const
      (L.val * (k : ℝ))))).ennreal_ofReal

theorem circleGaussian_lintegral (L : Operators.Length) (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (∫⁻ y, circleGaussian L a x y ∂Operators.circleLaw L) = 1 := by
  unfold circleGaussian
  rw [circle_periodization_lintegral L
    (fun y => ENNReal.ofReal (scalarGaussian a x y))
    (by unfold scalarGaussian; fun_prop), OPW001.realLebesgue_eq]
  simp_rw [scalarGaussian_pdf a ha]
  exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one _ (by
    apply ne_of_gt
    change (0 : ℝ) < 2*a
    positivity)

theorem circleGaussian_integral (L : Operators.Length) (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (∫ y, (circleGaussian L a x y).toReal ∂Operators.circleLaw L) = 1 := by
  have hm : Measurable (circleGaussian L a x) :=
    Measurable.of_uncurry_left (f := circleGaussian L a) (measurable_circleGaussian L a)
  have hf := ae_lt_top hm (by rw [circleGaussian_lintegral L a ha x]; exact ENNReal.one_ne_top)
  rw [integral_toReal hm.aemeasurable hf, circleGaussian_lintegral L a ha x]
  rfl

end SFLean.Full.W.UFK21S
