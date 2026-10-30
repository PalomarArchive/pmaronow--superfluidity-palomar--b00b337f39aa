module

public import SFLean.W.CFIX.Sparse.Sectors

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology ContDiff

namespace SFLean.Full.W.CFIX
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL
open SFLean.Full.W.THW045

theorem smooth_sparse_lintegral {j : ℕ} (hP : SparseCubePoincareStatement)
    (U : Set Point) (hU : MeasurableSet U) (l : ℝ) (hl : 0 < l)
    {f : Config j → ℂ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ X i, X i ∉ U → f X = 0) :
    (∫⁻ X, ENNReal.ofReal ((j : ℝ)-(denseCount U l X : ℝ)) *
        ENNReal.ofReal (‖f X‖^2) ∂configLaw (.container U) j) ≤
      ENNReal.ofReal (3*l^2/Real.pi^2) *
        ∫⁻ X, ∑ i, ENNReal.ofReal (∑ c : Fin 3, ‖derivative j f (i,c) X‖^2)
          ∂configLaw (.container U) j := by
  rw [← sum_grid_sectorLaw U j l hl, lintegral_sum_measure, lintegral_sum_measure,
    ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun σ => smooth_sector_sparse hP U hU l hl σ hf hz)

theorem smooth_kinetic_lintegral {g : Geometry} {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ ∞ f) (hm : MemLp f 2 (configLaw g j))
    (hd : ∀ p, MemLp (derivative j f p) 2 (configLaw g j)) :
    (∫⁻ X, ∑ i, ENNReal.ofReal (∑ c : Fin 3, ‖derivative j f (i,c) X‖^2)
      ∂configLaw g j) =
      ENNReal.ofReal (kinetic (hm.toLp f, fun p => (hd p).toLp (derivative j f p))) := by
  have hgrad (i : Fin j) :
      (∫⁻ X, ENNReal.ofReal (∑ c : Fin 3, ‖derivative j f (i,c) X‖^2)
        ∂configLaw g j) =
        ∑ c : Fin 3, ENNReal.ofReal (‖(hd (i,c)).toLp (derivative j f (i,c))‖^2) := by
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rw [lintegral_finsetSum (f := fun c X => ENNReal.ofReal (‖derivative j f (i,c) X‖^2))
      Finset.univ (fun c _ =>
      ((continuous_derivative (hf.of_le (by simp)) (i,c)).norm.pow 2).measurable.ennreal_ofReal)]
    exact Finset.sum_congr rfl (fun c _ => (OAI.HardSphere.smooth_norm_lintegral (hd (i,c))).symm)
  rw [lintegral_finsetSum Finset.univ (fun i _ => by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_sum _ (fun c _ =>
      ((continuous_derivative (hf.of_le (by simp)) (i,c)).norm.pow 2).measurable))]
  simp_rw [hgrad]
  unfold kinetic
  rw [Fintype.sum_prod_type, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  exact Finset.sum_congr rfl (fun i _ =>
    (ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)).symm)

theorem sparse_complement_integrable {g : Geometry} {j : ℕ}
    (U : Set Point) (l : ℝ) (u : Jet g j) :
    Integrable (fun X => ((j : ℝ)-(denseCount U l X : ℝ))*‖u.1 X‖^2) (configLaw g j) := by
  have h := (((Lp.memLp u.1).integrable_norm_pow (by norm_num)).const_mul (j : ℝ)).sub
    (denseCount_integrable U l u)
  exact h.congr (Eventually.of_forall (fun X => (sub_mul (j : ℝ)
    (denseCount U l X : ℝ) (‖u.1 X‖^2)).symm))

theorem sparse_complement_integral {g : Geometry} {j : ℕ}
    (U : Set Point) (l : ℝ) (u : Jet g j) :
    (∫ X, ((j : ℝ)-(denseCount U l X : ℝ))*‖u.1 X‖^2 ∂configLaw g j) =
      (j : ℝ)*‖u.1‖^2 - vectorExpect u (fun X => (denseCount U l X : ℝ)) := by
  simp_rw [sub_mul]
  rw [integral_sub (((Lp.memLp u.1).integrable_norm_pow (by norm_num)).const_mul (j : ℝ))
    (denseCount_integrable U l u), integral_const_mul, ← OAI.IndicatorStrong.norm_sq_integral]
  rfl

theorem sparse_smoothCore_bound {j : ℕ} (hP : SparseCubePoincareStatement)
    (U : Set Point) (hU : MeasurableSet U) (r l : ℝ) (hl : 0 < l)
    (u : Jet (.container U) j) (hu : u ∈ smoothCore (.container U) r j univ false) :
    (j : ℝ)*‖u.1‖^2 - vectorExpect u (fun X => (denseCount U l X : ℝ)) ≤
      (3*l^2/Real.pi^2)*kinetic u := by
  rcases hu with ⟨f, hsmooth, hper, hcompact, hsupp, hbos, hm, hd, rfl⟩
  have hz : ∀ X i, X i ∉ U → f X = 0 := by
    intro X i hi
    by_contra hX
    exact hi ((hsupp (subset_tsupport f hX)).1 i).1
  have hs := smooth_sparse_lintegral hP U hU l hl hsmooth hz
  rw [smooth_kinetic_lintegral hsmooth hm hd] at hs
  let u : Jet (.container U) j := (hm.toLp f, fun p => (hd p).toLp (derivative j f p))
  have he : (fun X => ((j : ℝ)-(denseCount U l X : ℝ))*‖u.1 X‖^2) =ᵐ[
      configLaw (.container U) j] (fun X => ((j : ℝ)-(denseCount U l X : ℝ))*‖f X‖^2) := by
    filter_upwards [hm.coeFn_toLp] with X hX
    change ((j : ℝ)-(denseCount U l X : ℝ))*‖hm.toLp f X‖^2 = _
    rw [hX]
  have hn : ∀ X : Config j, 0 ≤ (j : ℝ)-(denseCount U l X : ℝ) :=
    fun X => sub_nonneg.mpr (Nat.cast_le.mpr (denseCount_le U l X))
  have hi := (sparse_complement_integrable U l u).congr he
  have hleft : ENNReal.ofReal ((j : ℝ)*‖u.1‖^2 -
      vectorExpect u (fun X => (denseCount U l X : ℝ))) =
      ∫⁻ X, ENNReal.ofReal ((j : ℝ)-(denseCount U l X : ℝ)) *
        ENNReal.ofReal (‖f X‖^2) ∂configLaw (.container U) j := by
    rw [← sparse_complement_integral U l u, integral_congr_ae he,
      ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun X => mul_nonneg (hn X) (sq_nonneg _)))]
    simp_rw [ENNReal.ofReal_mul (hn _)]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (kinetic_nonneg u))).mp
  rw [ENNReal.ofReal_mul (by positivity), hleft]
  exact hs

theorem sparse_form_bound {j : ℕ} (hP : SparseCubePoincareStatement)
    (U : Set Point) (hU : MeasurableSet U) (r l : ℝ) (hl : 0 < l)
    (u : Jet (.container U) j) (hu : u ∈ formDomain (.container U) r j univ false) :
    (j : ℝ)*‖u.1‖^2 - vectorExpect u (fun X => (denseCount U l X : ℝ)) ≤
      (3*l^2/Real.pi^2)*kinetic u := by
  have hc : IsClosed {v : Jet (.container U) j |
      (j : ℝ)*‖v.1‖^2 - vectorExpect v (fun X => (denseCount U l X : ℝ)) ≤
        (3*l^2/Real.pi^2)*kinetic v} := by
    apply isClosed_le
    · exact (continuous_const.mul (continuous_fst.norm.pow 2)).sub
        (continuous_denseExpect (.container U) j U l)
    · exact continuous_const.mul (continuous_finsetSum _ (fun p _ =>
        ((continuous_apply p).comp continuous_snd).norm.pow 2))
  exact hc.closure_subset_iff.mpr (fun v hv =>
    sparse_smoothCore_bound hP U hU r l hl v hv) hu

end SFLean.Full.W.CFIX
