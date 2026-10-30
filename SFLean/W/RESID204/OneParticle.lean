module

public import SFLean.W.RESID204.Product
public import SFLean.W.ACAL45.SpectralPairs

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID204
open Thermal.Energy Contrib.ACAL21

def slabIntervals (n : ℕ) (c : Fin 3) : Set ℝ :=
  if c = 0 then Ioo ((n+2 : ℝ)⁻¹) ((n+1 : ℝ)⁻¹) else Ioo 0 1

def slab (n : ℕ) : Set Point := univ.pi (slabIntervals n)

theorem slab_open (n : ℕ) : IsOpen (slab n) := by
  apply isOpen_set_pi finite_univ
  intro c _
  unfold slabIntervals
  split_ifs <;> exact isOpen_Ioo

theorem slab_nonempty (n : ℕ) : (slab n).Nonempty := by
  apply Set.univ_pi_nonempty_iff.mpr
  intro c
  unfold slabIntervals
  split_ifs
  · exact nonempty_Ioo.mpr (inv_strictAnti₀ (by positivity : (0 : ℝ) < n+1) (by linarith))
  · exact nonempty_Ioo.mpr zero_lt_one

theorem slab_subset_cube (n : ℕ) : slab n ⊆ univ.pi (fun _ : Fin 3 => Icc (0 : ℝ) 1) := by
  intro x hx c hc
  have hh := hx c hc
  unfold slabIntervals at hh
  split_ifs at hh
  · refine ⟨le_trans (by positivity) hh.1.le, hh.2.le.trans ?_⟩
    apply (inv_le_one₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact ⟨hh.1.le, hh.2.le⟩

theorem slab_disjoint : Pairwise (fun i j => Disjoint (slab i) (slab j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hi' := hi 0 (mem_univ _)
  have hj' := hj 0 (mem_univ _)
  simp only [slabIntervals] at hi' hj'
  rcases lt_or_gt_of_ne hij with h | h
  · have hle : ((j+1 : ℝ)⁻¹) ≤ ((i+2 : ℝ)⁻¹) :=
      inv_anti₀ (by positivity : (0 : ℝ) < i+2)
        (show (i : ℝ)+2 ≤ (j : ℝ)+1 by exact_mod_cast (show i+2 ≤ j+1 by omega))
    linarith [hi'.1, hj'.2]
  · have hle : ((i+1 : ℝ)⁻¹) ≤ ((j+2 : ℝ)⁻¹) :=
      inv_anti₀ (by positivity : (0 : ℝ) < j+2)
        (show (j : ℝ)+2 ≤ (i : ℝ)+1 by exact_mod_cast (show j+2 ≤ i+1 by omega))
    linarith [hj'.1, hi'.2]

theorem slab_euclidean_pos (n : ℕ) : 0 < euclideanLaw (slab n) := by
  let : IsOpenPosMeasure euclideanLaw := by dsimp [euclideanLaw, realLaw]; infer_instance
  exact (slab_open n).measure_pos euclideanLaw (slab_nonempty n)

theorem slab_euclidean_finite (n : ℕ) : euclideanLaw (slab n) ≠ ⊤ := by
  let : IsLocallyFiniteMeasure euclideanLaw := by dsimp [euclideanLaw, realLaw]; infer_instance
  exact ne_of_lt ((measure_mono (slab_subset_cube n)).trans_lt
    ((isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc)).measure_lt_top))

theorem slab_pointLaw (g : Geometry) (hg : geometryValid g) (n : ℕ) :
    pointLaw g (slab n) = euclideanLaw (slab n) := by
  let : SigmaFinite realLaw := by dsimp [realLaw]; infer_instance
  cases g with
  | container U => rfl
  | torus L =>
    obtain ⟨K, hK, hL⟩ := hg.1
    have h1 : (1 : ℝ) < L.val := by rw [hL]; exact_mod_cast (show 1 < K by omega)
    have hs : slab n ⊆ univ.pi (fun _ : Fin 3 => Ico 0 L.val) := by
      intro x hx c hc
      have hh := slab_subset_cube n hx c hc
      exact ⟨hh.1, hh.2.trans_lt h1⟩
    change (Measure.pi (fun _ : Fin 3 => realLaw.restrict (Ico 0 L.val))) (slab n) = _
    rw [← Measure.restrict_pi_pi, Measure.restrict_apply (slab_open n).measurableSet,
      inter_eq_left.mpr hs]
    rfl

theorem slab_point_pos (g : Geometry) (hg : geometryValid g) (n : ℕ) :
    0 < pointLaw g (slab n) := by
  rw [slab_pointLaw g hg n]
  exact slab_euclidean_pos n

theorem slab_point_finite (g : Geometry) (hg : geometryValid g) (n : ℕ) :
    pointLaw g (slab n) ≠ ⊤ := by
  rw [slab_pointLaw g hg n]
  exact slab_euclidean_finite n

def slabVector (g : Geometry) (hg : geometryValid g) (n : ℕ) : Lp ℂ 2 (pointLaw g) :=
  indicatorConstLp 2 (slab_open n).measurableSet (slab_point_finite g hg n) (1 : ℂ)

theorem slabVector_ne_zero (g : Geometry) (hg : geometryValid g) (n : ℕ) :
    slabVector g hg n ≠ 0 := by
  intro hz
  have hh := L2.inner_indicatorConstLp_one_indicatorConstLp_one
    (𝕜 := ℂ) (slab_open n).measurableSet (slab_open n).measurableSet
    (slab_point_finite g hg n) (slab_point_finite g hg n)
  change inner ℂ (slabVector g hg n) (slabVector g hg n) = _ at hh
  rw [hz, inner_zero_left, inter_self] at hh
  have hp := ENNReal.toReal_pos (ne_of_gt (slab_point_pos g hg n)) (slab_point_finite g hg n)
  have hzero := congrArg Complex.re hh
  exact (ne_of_gt hp) (by simpa [Measure.real] using hzero.symm)

theorem slabVector_orthogonal (g : Geometry) (hg : geometryValid g) {i j : ℕ} (hij : i ≠ j) :
    inner ℂ (slabVector g hg i) (slabVector g hg j) = 0 := by
  unfold slabVector
  rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one
    (slab_open i).measurableSet (slab_open j).measurableSet
    (slab_point_finite g hg i) (slab_point_finite g hg j),
    Set.disjoint_iff_inter_eq_empty.mp (slab_disjoint hij)]
  simp

theorem point_orthonormal (g : Geometry) (hg : geometryValid g) :
    ∃ v : ℕ → Lp ℂ 2 (pointLaw g), Orthonormal ℂ v := by
  refine ⟨fun n => (‖slabVector g hg n‖⁻¹ : ℂ) • slabVector g hg n, ?_, ?_⟩
  · intro n
    exact norm_smul_inv_norm (slabVector_ne_zero g hg n)
  · intro i j hij
    rw [inner_smul_left, inner_smul_right, slabVector_orthogonal g hg hij, mul_zero, mul_zero]

theorem oneParticleBasis_exists (g : Geometry) (hg : geometryValid g) :
    Nonempty (HilbertBasis ℕ ℂ (Scalar g 1)) := by
  let := THW079.configLaw_sigmaFinite g 1
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Scalar g 1) := by dsimp [Scalar]; infer_instance
  obtain ⟨v, hv⟩ := point_orthonormal g hg
  let e : Lp ℂ 2 (pointLaw g) →ₗᵢ[ℂ] Scalar g 1 := Lp.compMeasurePreservingₗᵢ ℂ _
    (measurePreserving_funUnique (pointLaw g) (Fin 1))
  exact ACAL45.nat_hilbertBasis_of_orthonormal (fun n => e (v n))
    (hv.comp_linearIsometry e)

end SFLean.Full.W.RESID204
