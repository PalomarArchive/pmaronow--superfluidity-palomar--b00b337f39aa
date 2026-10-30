module

public import SFLean.W.RESID226.EuclideanCalculus
public import SFLean.W.RESID226.InsertionMap
public import SFLean.W.THW021.ScalarInjectivity
public import SFLean.W.THW001.WeakDerivative

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID226
open SFLean.Full.Thermal.Energy

theorem tail_product_derivative {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    {a : Config (j+1) → ℂ} {Y : Config (j+1)} (ha : DifferentiableAt ℝ a Y)
    (p : Direction (j+1)) :
    derivative (j+1) (fun Z => f (Fin.tail Z) * a Z) p Y =
      Fin.cases (f (Fin.tail Y) * derivative (j+1) a p Y)
        (fun i => derivative j f (i,p.2) (Fin.tail Y) * a Y +
          f (Fin.tail Y) * derivative (j+1) a p Y) p.1 := by
  have ht := (hf.differentiable (by simp) (Fin.tail Y)).hasFDerivAt.comp Y
    (DEDUP05.tailLinear j).hasFDerivAt
  have he := congrArg (fun d => d (Pi.single p.1 (Pi.single p.2 1))) (ht.mul ha.hasFDerivAt).fderiv
  change derivative (j+1) (fun Z => f (Fin.tail Z) * a Z) p Y = _ at he
  rw [he]
  rcases p with ⟨i,c⟩
  cases i using Fin.cases <;>
    simp [ContinuousLinearMap.comp_apply, DEDUP05.tailLinear_single_zero,
      DEDUP05.tailLinear_single_succ, derivative, mul_comm, add_comm]

theorem insertionJetMap_smooth_ibp {U : Set Point} {j : ℕ} {S : Set Point}
    (hS : IsCompact S) {a : Config (j+1) → ℂ} {K : ℝ≥0}
    (ha : LipschitzWith K a) (hbound : ∃ B : ℝ≥0, ∀ Y, ‖a Y‖ ≤ B)
    (hz : ∀ Y, Y 0 ∉ S → a Y = 0)
    (hatop : MemLp a ∞ (configLaw (.container U) (j+1)))
    (hSf : pointLaw (.container U) S ≠ ⊤)
    {f : Config j → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfc : HasCompactSupport f) (hfm : MemLp f 2 (configLaw (.container U) j))
    (hfd : ∀ p, MemLp (derivative j f p) 2 (configLaw (.container U) j))
    (φ : Config (j+1) → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (p : Direction (j+1)) :
    let I := insertionJetMap S hS.measurableSet hSf a hatop (derivative (j+1) a)
      (derivative_mem_top ha) (hfm.toLp f, fun q => (hfd q).toLp _)
    (∫ Y, φ Y • I.2 p Y ∂configLaw (.container U) (j+1)) =
      -(∫ Y, fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) • I.1 Y
        ∂configLaw (.container U) (j+1)) := by
  let : (configLaw (.container U) (j+1)).IsAddHaarMeasure := by
    unfold configLaw pointLaw euclideanLaw realLaw
    infer_instance
  let u : Jet (.container U) j := (hfm.toLp f, fun q => (hfd q).toLp _)
  let I := insertionJetMap S hS.measurableSet hSf a hatop (derivative (j+1) a)
    (derivative_mem_top ha) u
  have hdz := derivative_zero_off_head hS.isClosed hz
  have hs : I.1 =ᵐ[configLaw (.container U) (j+1)] fun Y => f (Fin.tail Y) * a Y := by
    filter_upwards [insertionJetMap_scalar hS.measurableSet hSf hatop
      (derivative_mem_top ha) hz u, (DEDUP05.tail_quasi (.container U) j).ae_eq_comp hfm.coeFn_toLp]
      with Y hi hy
    change hfm.toLp f (Fin.tail Y) = f (Fin.tail Y) at hy
    rw [hi, hy]
  have hd : I.2 p =ᵐ[configLaw (.container U) (j+1)]
      derivative (j+1) (fun Y => f (Fin.tail Y) * a Y) p := by
    rcases p with ⟨i,c⟩
    cases i using Fin.cases with
    | zero =>
      filter_upwards [insertionJetMap_zero hS.measurableSet hSf hatop
        (derivative_mem_top ha) hdz u c,
        (DEDUP05.tail_quasi (.container U) j).ae_eq_comp hfm.coeFn_toLp,
        ha.ae_differentiableAt (μ := configLaw (.container U) (j+1))] with Y hi hy haY
      change hfm.toLp f (Fin.tail Y) = f (Fin.tail Y) at hy
      rw [hi, hy, tail_product_derivative hf haY, Fin.cases_zero]
    | succ i =>
      filter_upwards [insertionJetMap_succ hS.measurableSet hSf hatop
        (derivative_mem_top ha) hz hdz u (i,c),
        (DEDUP05.tail_quasi (.container U) j).ae_eq_comp hfm.coeFn_toLp,
        (DEDUP05.tail_quasi (.container U) j).ae_eq_comp (hfd (i,c)).coeFn_toLp,
        ha.ae_differentiableAt (μ := configLaw (.container U) (j+1))] with Y hi hy hdy haY
      change hfm.toLp f (Fin.tail Y) = f (Fin.tail Y) at hy
      change (hfd (i,c)).toLp _ (Fin.tail Y) = derivative j f (i,c) (Fin.tail Y) at hdy
      rw [hi, hy, hdy, tail_product_derivative hf haY, Fin.cases_succ]
  obtain ⟨D, hD⟩ := supported_product_lipschitz ha hbound hf hfc
  have hc := supported_product_compact hS hz hfc
  change (∫ Y, φ Y • I.2 p Y ∂configLaw (.container U) (j+1)) =
    -(∫ Y, fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) • I.1 Y
      ∂configLaw (.container U) (j+1))
  have hd' : (fun Y => φ Y • I.2 p Y) =ᵐ[configLaw (.container U) (j+1)]
      fun Y => φ Y • derivative (j+1) (fun Z => f (Fin.tail Z) * a Z) p Y := by
    filter_upwards [hd] with Y hY
    rw [hY]
  have hs' : (fun Y => fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) • I.1 Y)
      =ᵐ[configLaw (.container U) (j+1)]
      fun Y => fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) • (f (Fin.tail Y) * a Y) := by
    filter_upwards [hs] with Y hY
    rw [hY]
  rw [integral_congr_ae hd', integral_congr_ae hs']
  exact lipschitz_ibp hD hc φ hφ hφc _

theorem insertionJetMap_domain_ibp {U : Set Point} {j : ℕ} {S : Set Point}
    (hS : IsCompact S) {a : Config (j+1) → ℂ} {K : ℝ≥0}
    (ha : LipschitzWith K a) (hbound : ∃ B : ℝ≥0, ∀ Y, ‖a Y‖ ≤ B)
    (hz : ∀ Y, Y 0 ∉ S → a Y = 0)
    (hatop : MemLp a ∞ (configLaw (.container U) (j+1)))
    (hSf : pointLaw (.container U) S ≠ ⊤)
    {r : ℝ} {u : Jet (.container U) j} (hu : u ∈ formDomain (.container U) r j univ false)
    (φ : Config (j+1) → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (p : Direction (j+1)) :
    let I := insertionJetMap S hS.measurableSet hSf a hatop (derivative (j+1) a)
      (derivative_mem_top ha) u
    (∫ Y, φ Y • I.2 p Y ∂configLaw (.container U) (j+1)) =
      -(∫ Y, fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) • I.1 Y
        ∂configLaw (.container U) (j+1)) := by
  let : (configLaw (.container U) (j+1)).IsAddHaarMeasure := by
    unfold configLaw pointLaw euclideanLaw realLaw
    infer_instance
  let A := insertionJetMap S hS.measurableSet hSf a hatop (derivative (j+1) a)
    (derivative_mem_top ha)
  have hφm : MemLp (fun Y => (φ Y : ℂ)) 2 (configLaw (.container U) (j+1)) :=
    (Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
      (hφc.comp_left Complex.ofReal_zero)
  let φ' := fun Y => fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1))
  have hφ' : Continuous φ' :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ'm : MemLp (fun Y => (φ' Y : ℂ)) 2 (configLaw (.container U) (j+1)) :=
    (Complex.continuous_ofReal.comp hφ').memLp_of_hasCompactSupport
      ((hφc.fderiv_apply ℝ _).comp_left Complex.ofReal_zero)
  have hc : IsClosed {v : Jet (.container U) j |
      (∫ Y, φ Y • (A v).2 p Y ∂configLaw (.container U) (j+1)) =
      -(∫ Y, φ' Y • (A v).1 Y ∂configLaw (.container U) (j+1))} :=
    isClosed_eq
      ((THW001.continuous_integral_smul φ hφm).comp
        (((continuous_apply p).comp continuous_snd).comp A.continuous))
      (((THW001.continuous_integral_smul φ' hφ'm).comp
        (continuous_fst.comp A.continuous)).neg)
  apply closure_minimal (s := smoothCore (.container U) r j univ false) ?_ hc hu
  rintro _ ⟨f, hf, _, hfc, _, _, hfm, hfd, rfl⟩
  exact insertionJetMap_smooth_ibp hS ha hbound hz hatop hSf hf hfc hfm hfd φ hφ hφc p

end SFLean.Full.W.RESID226
