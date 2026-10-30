module

public import SFLean.W.CFD08.Kernel
public import SFLean.W.AFD08.Rows

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD08
open SFLean.Full.Contrib SFLean.Full.Contrib.CFD
open SFLean.Full.Thermal.Energy

theorem allowed_configEquiv (q : SUPC.Job) (J : ℕ) (Y : Config J) :
    configEquiv J Y ∈ Thermal.Slab.allowed (physical (energy q)).geometry J
      (Thermal.Slab.radius (physical (energy q))) ↔
    Y ∈ allowed (energy q).geometry (radius (energy q)) J univ := by
  rw [physical_radius]
  simp only [Thermal.Slab.allowed, physical, slabGeometry, energy,
    Thermal.Slab.physicalRegion, allowed, physicalRegion, mem_inter_iff,
    mem_univ, and_true, mem_preimage]
  change (∀ i, Y i ∈ pointEquiv ⁻¹' SUPC.region q) ∧
    (∀ i k, i ≠ k → radius (energy q) <
      ‖pointEquiv (Y i) - pointEquiv (Y k)‖) ↔ _
  simp only [distance, EuclideanSpace.norm_eq,
    Real.norm_eq_abs, sq_abs]
  rfl

theorem halfWeight_zero_right (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (X Y : Config J) (hY : Y ∉ allowed (energy q).geometry (radius (energy q)) J univ) :
    halfWeight (energy q) J W X Y = 0 := by
  have hz (π : Equiv.Perm (Fin J)) :
      Thermal.Slab.fieldKernel (physical (energy q)).geometry J
        (Thermal.Slab.radius (physical (energy q)))
        (Thermal.Slab.beta (physical (energy q)) / 2) W
        (configEquiv J X) (fun i => configEquiv J Y (π i)) = 0 := by
    apply AFD08.fieldKernel_zero_right
    change configEquiv J (fun i => Y (π i)) ∉ _
    rw [allowed_configEquiv]
    exact fun h => hY (AFD08.allowed_of_permute _ _ _ Y π h)
  simp only [halfWeight, hz, Finset.sum_const_zero, mul_zero]

theorem allowed_measure_lt_top (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) :
    configLaw (energy q).geometry J
      (allowed (energy q).geometry (radius (energy q)) J univ) < ⊤ := by
  let : IsFiniteMeasureOnCompacts (configLaw (energy q).geometry J) :=
    THW018.containerLaw_locallyFinite (pointEquiv ⁻¹' SUPC.region q) J
  have hc : IsCompact (univ.pi (fun _ : Fin J =>
      closure (pointEquiv ⁻¹' SUPC.region q))) :=
    isCompact_univ_pi fun _ => hp.1.1.2.1.isCompact_closure
  have hb : Bornology.IsBounded
      (allowed (energy q).geometry (radius (energy q)) J univ) := by
    apply hc.isBounded.subset
    intro Y hY i _
    exact subset_closure (hY.1 i).1
  exact hb.measure_lt_top

theorem supported_memLp (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (f : Config J → ℂ)
    (hf : AEStronglyMeasurable f (configLaw (energy q).geometry J))
    (B : ℝ) (hb : ∀ Y, ‖f Y‖ ≤ B)
    (hz : ∀ Y, Y ∉ allowed (energy q).geometry (radius (energy q)) J univ → f Y = 0) :
    MemLp f 2 (configLaw (energy q).geometry J) := by
  let S := allowed (energy q).geometry (radius (energy q)) J univ
  have hS : MeasurableSet S := (THW018.allowed_isOpen _ hp.1 _ _).measurableSet
  let : IsFiniteMeasure ((configLaw (energy q).geometry J).restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using allowed_measure_lt_top q hp J⟩
  have hr : MemLp f 2 ((configLaw (energy q).geometry J).restrict S) :=
    MemLp.of_bound hf.restrict B (Filter.Eventually.of_forall hb)
  have hi : MemLp (S.indicator f) 2 (configLaw (energy q).geometry J) :=
    (memLp_indicator_iff_restrict hS).mpr hr
  apply (memLp_congr_ae ?_).mp hi
  apply ae_of_all
  intro Y
  by_cases hY : Y ∈ S
  · exact indicator_of_mem hY f
  · rw [indicator_of_notMem hY, hz Y hY]

def rawRow (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (X Y : Config J) : ℂ := ((halfWeight (energy q) J W X Y).toReal : ℂ)

theorem rawRow_memLp (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W) (X : Config J) :
    MemLp (rawRow q J W X) 2 (configLaw (energy q).geometry J) := by
  obtain ⟨B, hB, hb⟩ := halfWeight_bound q J W hW
  have hm : Measurable (rawRow q J W X) :=
    Complex.measurable_ofReal.comp
      ((measurable_halfWeight q hp J W hW).of_uncurry_left.ennreal_toReal)
  apply supported_memLp q hp J _ hm.aestronglyMeasurable B
  · intro Y
    simp only [rawRow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb X Y)).trans_eq
      (ENNReal.toReal_ofReal hB.le)
  · intro Y hY
    simp only [rawRow, halfWeight_zero_right q J W X Y hY,
      ENNReal.toReal_zero, Complex.ofReal_zero]

def heatRow (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W) (X : Config J) :
    Scalar (energy q).geometry J := (rawRow_memLp q hp J W hW X).toLp (rawRow q J W X)

theorem heatRow_coe (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W) (X : Config J) :
    heatRow q hp J W hW X =ᵐ[configLaw (energy q).geometry J] rawRow q J W X :=
  (rawRow_memLp q hp J W hW X).coeFn_toLp

theorem heatRow_represents (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W) :
    rowRepresents (energy q) J W (heatRow q hp J W hW) := by
  apply ae_of_all
  intro X
  filter_upwards [heatRow_coe q hp J W hW X] with Y hY
  exact ⟨halfWeight_ne_top q J W hW X Y, hY⟩

theorem heatRow_mem_carrier (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W) (X : Config J) :
    heatRow q hp J W hW X ∈
      scalarCarrier (energy q).geometry (radius (energy q)) J true := by
  rw [THW018.CarrierDensityStatement_holds _ hp.1]
  constructor
  · filter_upwards [heatRow_coe q hp J W hW X] with Y hY
    intro hout
    rw [hY, rawRow, halfWeight_zero_right q J W X Y hout]
    simp
  · intro _ π
    have hmp := THW018.reindex_measurePreserving (energy q).geometry J π
    have hc := hmp.quasiMeasurePreserving.ae_eq_comp (heatRow_coe q hp J W hW X)
    filter_upwards [hc, heatRow_coe q hp J W hW X] with Y hπ hY
    exact hπ.trans ((congrArg (fun z : ℝ≥0∞ => (z.toReal : ℂ))
      (halfWeight_permute q J W X Y π)).trans hY.symm)

theorem heatRow_inner (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (X : Config J) (f : Scalar (energy q).geometry J) :
    inner ℂ (heatRow q hp J W hW X) f =
      ∫ Y, rawRow q J W X Y * f Y ∂configLaw (energy q).geometry J := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heatRow_coe q hp J W hW X] with Y hY
  simp [hY, rawRow, RCLike.inner_apply, mul_comm]

theorem rawRow_mul_integrable (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (X : Config J) (f : Scalar (energy q).geometry J) :
    Integrable (fun Y => rawRow q J W X Y * f Y) (configLaw (energy q).geometry J) := by
  apply (L2.integrable_inner (heatRow q hp J W hW X) f).congr
  filter_upwards [heatRow_coe q hp J W hW X] with Y hY
  simp [hY, rawRow, RCLike.inner_apply, mul_comm]

theorem represented_heatRows (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W) :
    ∃ R : Config J → Scalar (energy q).geometry J, rowRepresents (energy q) J W R ∧
      ∀ X, R X ∈ scalarCarrier (energy q).geometry (radius (energy q)) J true :=
  ⟨heatRow q hp J W hW, heatRow_represents q hp J W hW,
    heatRow_mem_carrier q hp J W hW⟩

theorem represented_rows_unique (p : Parameters) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (R S : Config J → Scalar p.geometry J)
    (hR : rowRepresents p J W R) (hS : rowRepresents p J W S) :
    R =ᵐ[configLaw p.geometry J] S := by
  filter_upwards [hR, hS] with X hRX hSX
  apply Lp.ext
  filter_upwards [hRX, hSX] with Y hRY hSY
  exact hRY.2.trans hSY.2.symm

theorem represented_rows_mem_carrier (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (R : Config J → Scalar (energy q).geometry J)
    (hR : rowRepresents (energy q) J W R) :
    ∀ᵐ X ∂configLaw (energy q).geometry J,
      R X ∈ scalarCarrier (energy q).geometry (radius (energy q)) J true := by
  filter_upwards [represented_rows_unique _ J W R (heatRow q hp J W hW)
    hR (heatRow_represents q hp J W hW)] with X hX
  rw [hX]
  exact heatRow_mem_carrier q hp J W hW X

end SFLean.Full.W.CFD08
