module

public import SFLean.W.WSFK03.PathBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology Classical

namespace SFLean.Full.W.WSFK03
open SFLean.Full.Contrib.BHYP
open SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem representative_measurable (L : Operators.Length) :
    Measurable (periodicRepresentative ι L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  exact Measurable.of_eval fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (T := L.val) 0).measurable.comp (measurable_pi_apply i))

def pinnedPath (L : Operators.Length) (κ : ι → ℝ) (t : Duration)
    (x y : Euclidean ι) (w : ι → Noise) : C(Time, Periodic ι L) :=
  ⟨fun s => periodicProject ι L (fun i => bridgePoint ι κ t x y w s i), by
    unfold periodicProject bridgePoint
    fun_prop⟩

theorem pinnedPath_measurable (L : Operators.Length) (κ : ι → ℝ) (t : Duration) :
    Measurable (fun z : (Euclidean ι × Euclidean ι) × (ι → Noise) =>
      pinnedPath L κ t z.1.1 z.1.2 z.2) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let F (z : (Euclidean ι × Euclidean ι) × (ι → C(Time, ℝ))) : C(Time, Periodic ι L) :=
    ⟨fun s i => ((z.1.1 i + s.val * (z.1.2 i - z.1.1 i) +
      Real.sqrt (2 * κ i * t.val) * z.2 i s : ℝ) : AddCircle L.val), by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ((Euclidean ι × Euclidean ι) × (ι → C(Time, ℝ))) × Time =>
      fun i => ((z.1.1.1 i + z.2.val * (z.1.1.2 i - z.1.1.1 i) +
        Real.sqrt (2 * κ i * t.val) * z.1.2 i z.2 : ℝ) : AddCircle L.val))
    fun_prop
  exact hF.measurable.comp (measurable_fst.prodMk
    (Measurable.of_eval fun i => measurable_bridge.comp
      ((measurable_pi_apply i).comp measurable_snd)))

theorem expectedWeight_measurable (L : Operators.Length) (κ : ι → ℝ)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ)
    (hV : Measurable V) (t : Duration) :
    Measurable (fun xy : Euclidean ι × Euclidean ι =>
      ∫ w, pathWeight G V t (pinnedPath L κ t xy.1 xy.2 w) ∂bridgeNoiseLaw ι) := by
  let := bridgeNoise_probability ι
  exact ((weight_measurable L G hG V hV t).comp
    (pinnedPath_measurable L κ t)).stronglyMeasurable.integral_prod_right'.measurable

theorem pinnedWeight_integrable (L : Operators.Length) (κ : ι → ℝ)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ)
    (hV : Measurable V) (M : ℝ) (hM : ∀ x, |V x| ≤ M)
    (t : Duration) (x y : Euclidean ι) :
    Integrable (fun w => pathWeight G V t (pinnedPath L κ t x y w)) (bridgeNoiseLaw ι) := by
  let := bridgeNoise_probability ι
  have hm : Measurable (fun w => pathWeight G V t (pinnedPath L κ t x y w)) :=
    (weight_measurable L G hG V hV t).comp
    ((pinnedPath_measurable L κ t).comp
      ((show Measurable (fun _ : ι → Noise => (x, y)) from measurable_const).prodMk measurable_id))
  exact Integrable.of_bound hm.aestronglyMeasurable (Real.exp (t.val * M))
    (Filter.Eventually.of_forall fun w => weight_bound G V M hM t _
      (potential_integrable L V hV M hM _))

theorem gaussian_measurable (κ : ι → ℝ) (t : Duration) :
    Measurable (fun xy : Euclidean ι × Euclidean ι => gaussianDensity ι κ t xy.1 xy.2) := by
  have hc : Continuous (fun xy : Euclidean ι × Euclidean ι =>
      gaussianDensity ι κ t xy.1 xy.2) := by
    unfold gaussianDensity
    fun_prop
  exact hc.measurable

theorem mass_measurable (L : Operators.Length) (κ : ι → ℝ)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ)
    (hV : Measurable V) (t : Duration) :
    Measurable (fun xy : Periodic ι L × Periodic ι L => periodicMass ι L κ G V t xy.1 xy.2) := by
  unfold periodicMass
  apply Measurable.tsum
  intro k
  have hx : Measurable (fun xy : Periodic ι L × Periodic ι L =>
      WithLp.toLp 2 (periodicRepresentative ι L xy.1)) :=
    (WithLp.measurable_toLp 2 _).comp ((representative_measurable L).comp measurable_fst)
  have hy : Measurable (fun xy : Periodic ι L × Periodic ι L =>
      WithLp.toLp 2 (fun i => periodicRepresentative ι L xy.2 i + L.val * (k i : ℝ))) := by
    apply (WithLp.measurable_toLp 2 _).comp
    exact Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp ((representative_measurable L).comp measurable_snd)).add
        measurable_const
  exact (((gaussian_measurable κ t).comp (hx.prodMk hy)).mul
    ((expectedWeight_measurable L κ G hG V hV t).comp (hx.prodMk hy))).ennreal_ofReal

theorem kernel_eq_toReal (L : Operators.Length) (κ : ι → ℝ)
    (G : Set (Periodic ι L)) (V : Periodic ι L → ℝ) (t : Duration) (x y : Periodic ι L) :
    periodicKernel ι L κ G V t x y = ((periodicMass ι L κ G V t x y).toReal : ℂ) := by
  unfold periodicKernel
  split_ifs with h
  · simp [h]
  · rfl

theorem kernel_measurable (L : Operators.Length) (κ : ι → ℝ)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ)
    (hV : Measurable V) (t : Duration) :
    Measurable (fun xy : Periodic ι L × Periodic ι L => periodicKernel ι L κ G V t xy.1 xy.2) := by
  simp_rw [kernel_eq_toReal]
  exact Complex.measurable_ofReal.comp (mass_measurable L κ G hG V hV t).ennreal_toReal

end SFLean.Full.W.WSFK03
