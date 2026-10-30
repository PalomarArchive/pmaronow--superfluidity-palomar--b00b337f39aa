module

public import SFLean.W.F2LTO020.Allocation
public import SFLean.W.SLW004.Torus
public import SFLean.W.SLW007.Complement
public import SFLean.W.SLW035.SlabProjection
public import SFLean.W.SLW031.RawMass

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.F2LTO020
open SFLean.Full.Defs.Paths SFLean.Full.Torus

attribute [local irreducible] torusBridge euclideanBridge

theorem measurable_graph_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsSFiniteKernel κ] :
    Measurable (fun x => (κ x).map (fun y => (x, y))) := by
  have hm := (Kernel.id ×ₖ κ).measurable
  convert hm using 1
  funext x
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]

def slabComponent (p : SlabParams) (π : Equiv.Perm (Row p))
    (yz : Cuts p) : Measure (SlabSample p) :=
  symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1 •
    (((torusBridge p.N (side p) (slabDuration p)
      (representative p.N (side p) yz.1)
      (representative p.N (side p) (fun i => yz.2 (π i)))).restrict
        (survives p.N (side p) (r p))).map (fun ω => (yz, (⟨π, π.bijective⟩, ω))))

theorem torus_bridge_bound (N : ℕ) (L : Length) (t : Duration) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ Y Z, torusBridge N L t Y Z univ ≤ C := by
  obtain ⟨C, _, hC⟩ := PATH009.GaussianLatticeBoundStatement_holds L t
  exact ⟨ENNReal.ofReal C ^ N, ENNReal.pow_lt_top ENNReal.ofReal_lt_top,
    SLW007.torusBridge_mass_le N L t C hC⟩

theorem symmetrized_kernel_bound (N : ℕ) (L : Length) (a : ℝ) (t : Duration) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ Y Z, symmetrizedKernel N L a t Y Z ≤ C := by
  obtain ⟨C, hC, hb⟩ := torus_bridge_bound N L t
  refine ⟨C, hC, fun Y Z => ?_⟩
  rw [← SLW031.torus_kernelMass N L a t (Y, Z)]
  exact SLW007.kernelMass_le_of_bridge_bound (SFLean.Full.Slabs.torusGas N L a) t C
    (fun Y Z => hb _ _) Y Z

theorem measurable_slabComponent (p : SlabParams) (π : Equiv.Perm (Row p)) :
    Measurable (slabComponent p π) := by
  obtain ⟨C, hC, hb⟩ := torus_bridge_bound p.N (side p) (slabDuration p)
  have hm : Measurable (fun yz : Cuts p =>
      torusBridge p.N (side p) (slabDuration p)
        (representative p.N (side p) yz.1)
        (representative p.N (side p) (fun i => yz.2 (π i)))) := by
    exact (PATH024.measurable_torusBridge PATH013.measurable_euclideanBridge
      p.N (side p) (slabDuration p)).comp
        (((PATH024.measurable_representative p.N (side p)).comp measurable_fst).prodMk
          ((PATH024.measurable_representative p.N (side p)).comp
            (Measurable.of_eval fun i => (measurable_pi_apply (π i)).comp measurable_snd)))
  let κ : Kernel (Cuts p) (ConfigurationPath p.N (side p)) := ⟨_, hm⟩
  haveI : IsFiniteKernel κ := ⟨C, hC, fun yz => hb _ _⟩
  have hsurv := (PATH013.DomainMeasurableStatement_holds.1 p.N (side p) (r p)).2.measurableSet
  let η := κ.restrict hsurv
  have hgraph := measurable_graph_map η
  have hmap : Measurable (fun z : Cuts p × ConfigurationPath p.N (side p) =>
      (z.1, (⟨π, π.bijective⟩, z.2)) : _ → SlabSample p) := by fun_prop
  have hem : Measurable (fun yz : Cuts p => (η yz).map
      (fun ω => (yz, (⟨π, π.bijective⟩, ω)) : _ → SlabSample p)) := by
    have hh := (Measure.measurable_map _ hmap).comp hgraph
    simpa only [Function.comp_def, Measure.map_map hmap measurable_prodMk_left] using hh
  have hw := (PATH024.measurable_symmetrizedKernel PATH013.measurable_euclideanBridge
    PATH013.DomainMeasurableStatement_holds p.N (side p) (r p) (restDuration p)).comp measurable_swap
  apply Measure.measurable_of_measurable_coe
  intro A hA
  exact hw.mul ((Measure.measurable_coe hA).comp hem)

theorem measurable_slabWinding (p : SlabParams) : Measurable (slabWinding p) :=
  (SLW004.measurable_winding p.N (side p)).comp measurable_fst.snd

theorem raw_slab_second_moment (p : SlabParams) :
    (∫⁻ s : SlabSample p, ENNReal.ofReal (‖winding p.N (side p) s.2‖ ^ 2) ∂rawSlab p) < ⊤ := by
  let F : SlabSample p → ℝ≥0∞ := fun s => ENNReal.ofReal (‖winding p.N (side p) s.2‖ ^ 2)
  have hF : Measurable F :=
    ((((SLW004.measurable_winding p.N (side p)).comp measurable_snd).norm).pow_const 2).ennreal_ofReal
  obtain ⟨B, hB, hb⟩ := SLW004.torus_bridge_moment p.N (side p) (slabDuration p)
  obtain ⟨C, hC, hw⟩ := symmetrized_kernel_bound p.N (side p) (r p) (restDuration p)
  have hcomponent (π : Equiv.Perm (Row p)) (yz : Cuts p) :
      (∫⁻ s, F s ∂slabComponent p π yz) ≤ C * B := by
    have he : Measurable (fun ω : ConfigurationPath p.N (side p) =>
        (yz, (⟨π, π.bijective⟩, ω)) : _ → SlabSample p) := by fun_prop
    rw [slabComponent, lintegral_smul_measure, lintegral_map hF he]
    apply mul_le_mul' (hw _ _)
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (hb _ _ ⟨π, π.bijective⟩)
  haveI : IsFiniteMeasure (torusLebesgue p.N (side p)) := SLW035.torusLebesgue_finite _ _
  change (∫⁻ s, F s ∂Measure.sum (fun π : Equiv.Perm (Row p) =>
    ((torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p))).bind (slabComponent p π))) < ⊤
  rw [lintegral_sum_measure, tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro π _
  rw [Measure.lintegral_bind (measurable_slabComponent p π).aemeasurable hF.aemeasurable]
  calc
    _ ≤ ∫⁻ _yz : Cuts p, C * B
        ∂(torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p)) :=
      lintegral_mono fun yz => hcomponent π yz
    _ < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC hB.lt_top) (measure_lt_top _ _)

theorem ordinary_normalization_finite (p : SlabParams)
    [IsProbabilityMeasure (ordinarySlab p)] :
    ((p.N.factorial : ℝ≥0∞) * partition p.N (side p) (r p) p.β)⁻¹ < ⊤ := by
  have hm : ((p.N.factorial : ℝ≥0∞) * partition p.N (side p) (r p) p.β)⁻¹ *
      rawSlab p univ = 1 := by
    simpa only [ordinarySlab, Measure.smul_apply, smul_eq_mul] using
      (measure_univ (μ := ordinarySlab p))
  have hn : rawSlab p univ ≠ 0 := by
    intro hz
    simp only [hz, mul_zero, zero_ne_one] at hm
  exact ENNReal.lt_top_of_mul_ne_top_left (hm.trans_ne ENNReal.one_ne_top) hn

theorem marked_slab_second_moment (p : SlabParams)
    [IsProbabilityMeasure (ordinarySlab p)] :
    (∫⁻ z : Marked p, ENNReal.ofReal (‖slabWinding p z‖ ^ 2) ∂markedSlab p) < ⊤ := by
  let F : Marked p → ℝ≥0∞ := fun z => ENNReal.ofReal (‖slabWinding p z‖ ^ 2)
  have hF : Measurable F := ((measurable_slabWinding p).norm.pow_const 2).ennreal_ofReal
  change (∫⁻ z, F z ∂(ordinarySlab p).bind
    (fun s => (allocationLaw p s).map (fun L => (s, L)))) < ⊤
  rw [Measure.lintegral_bind (measurable_marking p).aemeasurable hF.aemeasurable]
  calc
    _ ≤ ∫⁻ s : SlabSample p, ENNReal.ofReal (‖winding p.N (side p) s.2‖ ^ 2)
        ∂ordinarySlab p := by
      apply lintegral_mono
      intro s
      dsimp only
      rw [lintegral_map hF measurable_prodMk_left]
      change (∫⁻ _L : Allocation p, ENNReal.ofReal (‖winding p.N (side p) s.2‖ ^ 2)
        ∂allocationLaw p s) ≤ _
      rw [lintegral_const]
      simpa only [mul_one] using mul_le_mul' (le_refl
        (ENNReal.ofReal (‖winding p.N (side p) s.2‖ ^ 2))) (allocationLaw_subprob p s)
    _ < ⊤ := by
      rw [ordinarySlab, lintegral_smul_measure]
      exact ENNReal.mul_lt_top (ordinary_normalization_finite p) (raw_slab_second_moment p)

theorem phi_memLp (p : SlabParams) [IsProbabilityMeasure (ordinarySlab p)] :
    MemLp (phi p) 2 (markedSlab p) := by
  have hm : Measurable (phi p) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.comp (measurable_slabWinding p)
  have hnorm := (measurable_slabWinding p).norm.pow_const 2
  have hi : Integrable (fun z => ‖slabWinding p z‖ ^ 2) (markedSlab p) :=
    (lintegral_ofReal_ne_top_iff_integrable hnorm.aestronglyMeasurable
      (ae_of_all _ fun z => sq_nonneg _)).mp (marked_slab_second_moment p).ne
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply hi.mono_nonneg (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => sq_nonneg _)
  apply ae_of_all
  intro z
  simpa only [phi, Real.norm_eq_abs, sq_abs] using
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le (slabWinding p z) 0)

end SFLean.Full.W.F2LTO020
