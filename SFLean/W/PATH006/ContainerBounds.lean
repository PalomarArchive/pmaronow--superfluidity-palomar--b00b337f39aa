module

public import SFLean.W.PATH006.BridgeMarginal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.PATH006
open SFLean.Full.Defs.Paths

theorem open_containerAllowed (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) : IsOpen (containerAllowed N L a Ω) := by
  have hd : IsOpen (dilatedContainer Ω L) := hΩ.smul₀ L.property.ne'
  change IsOpen ({X : Start N | ∀ i, X i ∈ dilatedContainer Ω L} ∩
    {X | ∀ i j, i ≠ j → a < ‖X i - X j‖})
  apply IsOpen.inter
  · simp_rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => hd.preimage (continuous_apply i)
  · simp_rw [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    have hn : Continuous (fun X : Start N => ‖X i - X j‖) := by fun_prop
    exact isOpen_iInter_of_finite fun _ =>
      isOpen_lt (f := fun _ : Start N => a) continuous_const hn

theorem bounded_dilated (L : Length) (Ω : Set R3) (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded (dilatedContainer Ω L) := hΩ.smul₀ L.val

theorem bounded_containerAllowed (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : Bornology.IsBounded Ω) : Bornology.IsBounded (containerAllowed N L a Ω) := by
  apply (Bornology.IsBounded.pi (fun _ : Fin N => bounded_dilated L Ω hΩ)).subset
  intro X hX i _
  exact hX.1 i

theorem finite_start_mass (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : Bornology.IsBounded Ω) :
    ((configurationLebesgue N).restrict (containerAllowed N L a Ω)) univ ≠ ⊤ := by
  let : IsFiniteMeasureOnCompacts euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  let : IsFiniteMeasureOnCompacts (configurationLebesgue N) := by
    unfold configurationLebesgue
    infer_instance
  rw [Measure.restrict_apply_univ]
  exact (bounded_containerAllowed N L a Ω hΩ).measure_lt_top.ne

theorem endpoint_radius (L : Length) (Ω : Set R3) (o : R3)
    (hΩ : Bornology.IsBounded Ω) :
    ∃ R : ℝ, 0 < R ∧ ‖o‖ ≤ R ∧ ∀ x ∈ dilatedContainer Ω L, ‖x‖ ≤ R := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : R3)).mp
    (bounded_dilated L Ω hΩ)
  refine ⟨max (max r ‖o‖) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro x hx
  have hx' : ‖x‖ ≤ r := by simpa using hr hx
  exact hx'.trans ((le_max_left _ _).trans (le_max_left _ _))

def densityBound (N : ℕ) (β : Duration) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) ^ N

theorem densityBound_ne_top (N : ℕ) (β : Duration) : densityBound N β ≠ ⊤ := by
  simp [densityBound]

theorem endpointWeight_le (N : ℕ) (β : Duration) (X Y : Start N) :
    endpointWeight N β X Y ≤ densityBound N β := by
  unfold endpointWeight densityBound
  calc
    _ ≤ ∏ _i : Fin N, ENNReal.ofReal (Real.rpow (4 * Real.pi * β.val) (-3 / 2 : ℝ)) := by
      apply Finset.prod_le_prod
      intro i _
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_of_le_one_right
      · exact Real.rpow_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) β.property.le) _
      · apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (mul_nonneg (by norm_num) β.property.le)
    _ = _ := by simp

def particleArea (N : ℕ) (o : R3) (i : Fin N) (s : ContainerSample N) : R3 :=
  singleArea o (containerParticlePath N s.2 i)

theorem measurable_particleArea (hB : AreaBorelStatement) (N : ℕ) (o : R3) (i : Fin N) :
    Measurable (particleArea N o i) :=
  (hB o).1.comp ((continuous_particle N i).measurable.comp measurable_snd)

theorem particle_second_moment (hB : AreaBorelStatement) (N : ℕ) (β : Duration)
    (X Y : Start N) (o : R3) (i : Fin N) (C : ℝ)
    (hC : (∫⁻ z, ENNReal.ofReal (‖singleArea o z‖ ^ 2)
      ∂singleBridge β (X i) (Y i)) ≤ ENNReal.ofReal C) :
    (∫⁻ z, ENNReal.ofReal (‖singleArea o (containerParticlePath N z i)‖ ^ 2)
      ∂euclideanBridge N β X Y) ≤ densityBound N β * ENNReal.ofReal C := by
  rw [euclideanBridge, lintegral_smul_measure]
  have hm : Measurable (fun z => ENNReal.ofReal (‖singleArea o z‖ ^ 2)) :=
    ((hB o).1.norm.pow_const 2).ennreal_ofReal
  rw [particle_lintegral N β X Y i _ hm]
  exact mul_le_mul' (endpointWeight_le N β X Y) hC

theorem sector_particle_memLp (hB : AreaBorelStatement)
    (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration) (o : R3)
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω) (π : Equiv.Perm (Fin N))
    (i : Fin N) (C : ℝ)
    (hC : ∀ X ∈ containerAllowed N L a Ω,
      (∫⁻ z, ENNReal.ofReal (‖singleArea o z‖ ^ 2)
        ∂singleBridge β (X i) (X (π i))) ≤ ENNReal.ofReal C) :
    MemLp (particleArea N o i) 2 (containerSectorLaw N L a Ω β π) := by
  have hm := measurable_particleArea hB N o i
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable
    (hm.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ (fun _ => sq_nonneg _))).mp
  apply ne_of_lt
  unfold containerSectorLaw
  apply lintegral_bind_lt_top_of_bound _ _ (measurable_sector_kernel N β π).aemeasurable
    _ (densityBound N β * ENNReal.ofReal C)
    (ENNReal.mul_ne_top (densityBound_ne_top N β) ENNReal.ofReal_ne_top)
    (finite_start_mass N L a Ω hbΩ)
  filter_upwards [ae_restrict_mem (open_containerAllowed N L a Ω hΩ).measurableSet] with X hX
  rw [lintegral_map ((hm.norm.pow_const 2).ennreal_ofReal) measurable_prodMk_left]
  exact particle_second_moment hB N β X (fun j => X (π j)) o i C (hC X hX)

theorem memLp_two_sum_measure {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : ι → Measure α) (f : α → R3) (hf : Measurable f)
    (h : ∀ i, MemLp f 2 (μ i)) : MemLp f 2 (Measure.sum μ) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  apply integrable_sum_measure
  · intro i
    exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp (h i)
  · exact summable_of_hasFiniteSupport (Set.toFinite _)

theorem container_area_memLp (hB : AreaBorelStatement) (hM : AreaMidpointStatement)
    (hI : AreaIncrementIdentityStatement) (hD : AreaIncrementBoundStatement)
    (hV : AreaConvergenceStatement) (hE : AreaEndpointBoundStatement)
    (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration) (o : R3)
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hZ : containerPartition N L a Ω β ≠ 0) :
    MemLp (area N o) 2 (containerBose N L a Ω β) := by
  obtain ⟨R, hR, ho, hend⟩ := endpoint_radius L Ω o hbΩ
  obtain ⟨C, _, hC⟩ := hE hB hM hI hD hV β R hR
  have hi (i : Fin N) : MemLp (particleArea N o i) 2 (containerBose N L a Ω β) := by
    apply MemLp.smul_measure _ (ENNReal.inv_ne_top.mpr hZ)
    apply MemLp.smul_measure _ (ENNReal.inv_ne_top.mpr (by positivity))
    apply MemLp.mono_measure Measure.restrict_le_self
    apply memLp_two_sum_measure _ _ (measurable_particleArea hB N o i)
    intro π
    apply sector_particle_memLp hB N L a Ω β o hΩ hbΩ π i C
    intro X hX
    exact (hC (X i) (X (π i)) o (hend _ (hX.1 i)) (hend _ (hX.1 (π i))) ho).2
  exact memLp_finsetSum Finset.univ (fun i _ => hi i)

end SFLean.Full.W.PATH006
