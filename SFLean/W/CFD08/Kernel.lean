module

public import SFLean.Full.Contrib.CFD.Dict
public import SFLean.W.CFD.Basic
public import SFLean.W.AFD08.Kernel

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD08
open SFLean.Full.Contrib SFLean.Full.Contrib.CFD
open SFLean.Full.Thermal.Energy

theorem physical_region_open (q : SUPC.Job) (hp : parametersValid (energy q)) :
    IsOpen (Thermal.Slab.physicalRegion (physical (energy q)).geometry) := by
  change IsOpen (pointEquiv.symm ⁻¹' (pointEquiv ⁻¹' SUPC.region q))
  exact hp.1.1.1.preimage (by
    change Continuous (WithLp.ofLp : Defs.Paths.R3 → Point)
    fun_prop)

theorem physical_radius (q : SUPC.Job) :
    Thermal.Slab.radius (physical (energy q)) = radius (energy q) := by
  change q.alpha / Thermal.Slab.density (physical (energy q)) =
    q.alpha / density (energy q)
  rw [CFD.energy_density]
  congr 1

theorem fieldKernel_container_bound (U : Set Defs.Paths.R3) (J : ℕ) (r t : ℝ)
    (ht : 0 ≤ t) (W : Defs.Paths.R3 → ℝ) (hb : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ X Y,
      Thermal.Slab.fieldKernel (.container U) J r t W X Y ≤ ENNReal.ofReal B := by
  let C := Defs.Paths.heatDensity (Thermal.Slab.duration t) 0 ^ J
  have hC : 0 < C := pow_pos (PATH005.heatDensity_pos _ _) J
  refine ⟨Real.exp (t * J) * C, mul_pos (Real.exp_pos _) hC, fun X Y => ?_⟩
  apply (AFD08.fieldKernel_le (.container U) J r t ht W hb X Y).trans
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply mul_le_mul_right
  change Defs.Paths.euclideanBridge J (Thermal.Slab.duration t) X Y univ ≤ _
  apply (PATH005.euclidean_bridge_le J (Thermal.Slab.duration t) X Y univ).trans_eq
  simp only [Defs.Paths.endpointWeight, Pi.zero_apply, sub_self, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, C]
  exact (ENNReal.ofReal_pow (PATH005.heatDensity_pos _ _).le J).symm

theorem halfWeight_permute (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (X Y : Config J) (τ : Equiv.Perm (Fin J)) :
    halfWeight (energy q) J W X (fun i => Y (τ i)) =
      halfWeight (energy q) J W X Y := by
  unfold halfWeight
  exact congrArg (fun z : ℝ≥0∞ => (J.factorial : ℝ≥0∞)⁻¹ * z)
    (Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ => Thermal.Slab.fieldKernel (physical (energy q)).geometry J
        (Thermal.Slab.radius (physical (energy q)))
        (Thermal.Slab.beta (physical (energy q)) / 2) W
        (configEquiv J X) (fun i => configEquiv J Y (σ i))))

theorem measurable_halfWeight (q : SUPC.Job) (hp : parametersValid (energy q))
    (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W) :
    Measurable (fun p : Config J × Config J => halfWeight (energy q) J W p.1 p.2) := by
  unfold halfWeight
  exact (Finset.measurable_sum Finset.univ (fun (π : Equiv.Perm (Fin J)) _ =>
    (AFD08.measurable_fieldKernel (physical (energy q)).geometry J
      (Thermal.Slab.radius (physical (energy q)))
      (Thermal.Slab.beta (physical (energy q)) / 2)
      (physical_region_open q hp) W hW.1 hW.2.1).comp
      (f := fun p : Config J × Config J =>
        (configEquiv J p.1, fun i => configEquiv J p.2 (π i)))
      (((configEquiv J).measurable.comp measurable_fst).prodMk
        (Measurable.of_eval fun i =>
          ((measurable_pi_apply (π i)).comp (configEquiv J).measurable).comp measurable_snd))))
      |>.const_mul ((J.factorial : ℝ≥0∞)⁻¹)

theorem halfWeight_bound (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W) :
    ∃ B : ℝ, 0 < B ∧ ∀ X Y, halfWeight (energy q) J W X Y ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB, hb⟩ := fieldKernel_container_bound _ J
    (Thermal.Slab.radius (physical (energy q)))
    (Thermal.Slab.beta (physical (energy q)) / 2)
    (by exact (div_pos (inv_pos.mpr q.T.property) (by norm_num)).le) W hW.2.1
  refine ⟨B, hB, fun X Y => ?_⟩
  unfold halfWeight
  calc
    _ ≤ (J.factorial : ℝ≥0∞)⁻¹ * ∑ _π : Equiv.Perm (Fin J), ENNReal.ofReal B :=
      mul_le_mul_right (Finset.sum_le_sum fun π _ => hb _ _) _
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_perm, Fintype.card_fin]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero J)
        (by simp), one_mul]

theorem halfWeight_ne_top (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W) (X Y : Config J) :
    halfWeight (energy q) J W X Y ≠ ⊤ := by
  obtain ⟨B, _, hb⟩ := halfWeight_bound q J W hW
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb X Y)

end SFLean.Full.W.CFD08
