module

public import SFLean.W.AFD08.Kernel

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD08
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy

def rawRow (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (X Y : Config J) : ℂ := ((halfWeight q J W X Y).toReal : ℂ)

theorem rawRow_memLp (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) (X : Config J) :
    MemLp (rawRow q J W X) 2 (configLaw (energy q).geometry J) := by
  let : IsFiniteMeasure (configLaw (energy q).geometry J) :=
    THW018.torusConfig_finite (SUPT.length q) J
  obtain ⟨B, hB, hb⟩ := halfWeight_bound q J W hW
  have hm : Measurable (rawRow q J W X) :=
    Complex.measurable_ofReal.comp
      ((measurable_halfWeight q J W hW).of_uncurry_left.ennreal_toReal)
  apply MemLp.of_bound hm.aestronglyMeasurable B
  apply ae_of_all
  intro Y
  simp only [rawRow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb X Y)).trans_eq
    (ENNReal.toReal_ofReal hB.le)

def heatRow (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) (X : Config J) :
    Scalar (energy q).geometry J := (rawRow_memLp q J W hW X).toLp (rawRow q J W X)

theorem heatRow_coe (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) (X : Config J) :
    heatRow q J W hW X =ᵐ[configLaw (energy q).geometry J] rawRow q J W X :=
  (rawRow_memLp q J W hW X).coeFn_toLp

theorem heatRow_represents (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) :
    rowRepresents q J W (heatRow q J W hW) := by
  apply ae_of_all
  intro X
  filter_upwards [heatRow_coe q J W hW X] with Y hY
  exact ⟨halfWeight_ne_top q J W hW X Y, hY⟩

theorem allowed_configEquiv (q : SUPT.Job) (J : ℕ) (Y : Config J) :
    configEquiv J Y ∈ Thermal.Slab.allowed (SUPT.native q).geometry J
      (Thermal.Slab.radius (SUPT.native q)) ↔
    Y ∈ allowed (energy q).geometry (radius (energy q)) J univ := by
  simp only [Thermal.Slab.allowed, SUPT.native, Thermal.Slab.physicalRegion, mem_univ,
    allowed, energy, physicalRegion, mem_inter_iff, and_self]
  rfl

theorem allowed_of_permute (g : Geometry) (r : ℝ) (J : ℕ) (Y : Config J)
    (π : Equiv.Perm (Fin J))
    (h : (fun i => Y (π i)) ∈ allowed g r J univ) : Y ∈ allowed g r J univ := by
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · simpa only [Equiv.apply_symm_apply] using h.1 (π.symm i)
  · simpa only [Equiv.apply_symm_apply] using
      h.2 (π.symm i) (π.symm k) (π.symm.injective.ne hik)

theorem halfWeight_zero_right (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (X Y : Config J) (hY : Y ∉ allowed (energy q).geometry (radius (energy q)) J univ) :
    halfWeight q J W X Y = 0 := by
  have hz (π : Equiv.Perm (Fin J)) :
      Thermal.Slab.fieldKernel (SUPT.native q).geometry J
        (Thermal.Slab.radius (SUPT.native q)) (Thermal.Slab.beta (SUPT.native q) / 2) W
        (configEquiv J X) (fun i => configEquiv J Y (π i)) = 0 := by
    apply fieldKernel_zero_right
    change configEquiv J (fun i => Y (π i)) ∉ _
    rw [allowed_configEquiv]
    exact fun h => hY (allowed_of_permute _ _ _ Y π h)
  simp only [halfWeight, hz, Finset.sum_const_zero, mul_zero]

theorem heatRow_mem_carrier (q : SUPT.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) (X : Config J) :
    heatRow q J W hW X ∈
      scalarCarrier (energy q).geometry (radius (energy q)) J true := by
  rw [THW018.CarrierDensityStatement_holds _ hp.1]
  constructor
  · filter_upwards [heatRow_coe q J W hW X] with Y hY
    intro hout
    rw [hY, rawRow, halfWeight_zero_right q J W X Y hout]
    simp
  · intro _ π
    have hmp := THW018.reindex_measurePreserving (energy q).geometry J π
    have hc := hmp.quasiMeasurePreserving.ae_eq_comp (heatRow_coe q J W hW X)
    filter_upwards [hc, heatRow_coe q J W hW X] with Y hπ hY
    exact hπ.trans ((congrArg (fun z : ℝ≥0∞ => (z.toReal : ℂ))
      (halfWeight_permute q J W X Y π)).trans hY.symm)

theorem heatRow_inner (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W)
    (X : Config J) (f : Scalar (energy q).geometry J) :
    inner ℂ (heatRow q J W hW X) f =
      ∫ Y, rawRow q J W X Y * f Y ∂configLaw (energy q).geometry J := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heatRow_coe q J W hW X] with Y hY
  simp [hY, rawRow, RCLike.inner_apply, mul_comm]

theorem rawRow_mul_integrable (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W)
    (X : Config J) (f : Scalar (energy q).geometry J) :
    Integrable (fun Y => rawRow q J W X Y * f Y) (configLaw (energy q).geometry J) := by
  apply (L2.integrable_inner (heatRow q J W hW X) f).congr
  filter_upwards [heatRow_coe q J W hW X] with Y hY
  simp [hY, rawRow, RCLike.inner_apply, mul_comm]

theorem represented_heatRows (q : SUPT.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) :
    ∃ R : Config J → Scalar (energy q).geometry J, rowRepresents q J W R ∧
      ∀ X, R X ∈ scalarCarrier (energy q).geometry (radius (energy q)) J true :=
  ⟨heatRow q J W hW, heatRow_represents q J W hW,
    heatRow_mem_carrier q hp J W hW⟩

end SFLean.Full.W.AFD08
