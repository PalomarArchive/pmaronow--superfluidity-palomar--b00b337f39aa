module

public import SFLean.W.LTX020.BridgeProducts
public import SFLean.W.LTX020.MatchingIntegrals
public import SFLean.W.F2LTO020.SlabMoments

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Dens
open SFLean.Full.Defs.Paths SFLean.Full.Torus

/-- The unconditioned independent row measures at fixed cuts and permutation. -/
def freeRows (p : SlabParams) (yz : Cuts p) (π : Equiv.Perm (Row p)) :
    Measure (Row p → RowPath p) :=
  Measure.pi (fun i => SFLean.Full.W.LTX020.rowTorusBridge (side p) (slabDuration p)
    (representative p.N (side p) yz.1 i)
    (representative p.N (side p) yz.2 (π i)))

def rowSample (p : SlabParams) (yz : Cuts p) (π : Equiv.Perm (Row p))
    (ω : Row p → RowPath p) : SlabSample p :=
  (yz, (⟨π, π.bijective⟩, joinRows p ω))

theorem measurable_rowSample (p : SlabParams) (yz : Cuts p)
    (π : Equiv.Perm (Row p)) : Measurable (rowSample p yz π) :=
  measurable_const.prodMk (measurable_const.prodMk
    (SFLean.Full.W.LTX020.continuous_joinRows p).measurable)

theorem joinRows_extract (p : SlabParams) (ω : ConfigurationPath p.N (side p)) :
    joinRows p (fun i => particlePath p.N (side p) ω i) = ω := by
  ext t i c
  rfl

theorem bridge_freeRows (p : SlabParams) (yz : Cuts p) (π : Equiv.Perm (Row p)) :
    (torusBridge p.N (side p) (slabDuration p)
      (representative p.N (side p) yz.1)
      (representative p.N (side p) (fun i => yz.2 (π i)))).map
        (fun ω i => particlePath p.N (side p) ω i) = freeRows p yz π := by
  exact SFLean.Full.W.LTX020.torus_bridge_rows p.N (side p) (slabDuration p)
    (representative p.N (side p) yz.1)
    (representative p.N (side p) (fun i => yz.2 (π i)))

/-- All-time killing is preserved when the configuration path is split into rows. -/
theorem killed_bridge_rows (p : SlabParams) (yz : Cuts p)
    (π : Equiv.Perm (Row p)) :
    (((torusBridge p.N (side p) (slabDuration p)
      (representative p.N (side p) yz.1)
      (representative p.N (side p) (fun i => yz.2 (π i)))).restrict
        (survives p.N (side p) (r p))).map (fun ω => (yz, (⟨π, π.bijective⟩, ω)))) =
    ((freeRows p yz π).restrict
      {ω | joinRows p ω ∈ survives p.N (side p) (r p)}).map (rowSample p yz π) := by
  have hrows := (SFLean.Full.W.LTX020.continuous_torusRows p.N (side p)).measurable
  have hjoin := (SFLean.Full.W.LTX020.continuous_joinRows p).measurable
  have hsurv := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1
    p.N (side p) (r p)).2.measurableSet
  have hrowSurv : MeasurableSet {ω | joinRows p ω ∈ survives p.N (side p) (r p)} :=
    hsurv.preimage hjoin
  rw [← bridge_freeRows p yz π, Measure.restrict_map hrows hrowSurv,
    Measure.map_map (measurable_rowSample p yz π) hrows]
  have hevent : (fun ω i => particlePath p.N (side p) ω i) ⁻¹'
      {ω | joinRows p ω ∈ survives p.N (side p) (r p)} =
      survives p.N (side p) (r p) := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, joinRows_extract]
  rw [hevent]
  congr 1

/-- Exact fixed-cut test formula, including the complementary heat weight. -/
theorem lintegral_slabComponent_rows (p : SlabParams) (π : Equiv.Perm (Row p))
    (yz : Cuts p) (f : SlabSample p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s, f s ∂SFLean.Full.W.F2LTO020.slabComponent p π yz) =
      symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1 *
        ∫⁻ ω in {ω | joinRows p ω ∈ survives p.N (side p) (r p)},
          f (rowSample p yz π ω) ∂freeRows p yz π := by
  rw [SFLean.Full.W.F2LTO020.slabComponent, lintegral_smul_measure,
    killed_bridge_rows, lintegral_map hf (measurable_rowSample p yz π), smul_eq_mul]

/-- The physical ordinary law written entirely in independent row coordinates. -/
theorem lintegral_ordinarySlab_rows (p : SlabParams) (f : SlabSample p → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ s, f s ∂ordinarySlab p) =
      ((p.N.factorial : ℝ≥0∞) * partition p.N (side p) (r p) p.β)⁻¹ *
        ∑ π : Equiv.Perm (Row p),
          ∫⁻ yz : Cuts p,
            symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1 *
              ∫⁻ ω in {ω | joinRows p ω ∈ survives p.N (side p) (r p)},
                f (rowSample p yz π ω) ∂freeRows p yz π
            ∂(torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p)) := by
  rw [ordinarySlab, lintegral_smul_measure]
  congr 1
  change (∫⁻ s, f s ∂Measure.sum (fun π : Equiv.Perm (Row p) =>
    ((torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p))).bind
      (SFLean.Full.W.F2LTO020.slabComponent p π))) = _
  rw [lintegral_sum_measure, tsum_fintype]
  apply Finset.sum_congr rfl
  intro π _
  rw [Measure.lintegral_bind
    (SFLean.Full.W.F2LTO020.measurable_slabComponent p π).aemeasurable hf.aemeasurable]
  exact lintegral_congr fun yz => lintegral_slabComponent_rows p π yz f hf

/-- Allocation remains conditional on the full row sample before exposure. -/
theorem lintegral_markedSlab_rows (p : SlabParams)
    (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂markedSlab p) =
      ((p.N.factorial : ℝ≥0∞) * partition p.N (side p) (r p) p.β)⁻¹ *
        ∑ π : Equiv.Perm (Row p),
          ∫⁻ yz : Cuts p,
            symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1 *
              ∫⁻ ω in {ω | joinRows p ω ∈ survives p.N (side p) (r p)},
                ∫⁻ L, f (rowSample p yz π ω, L)
                  ∂allocationLaw p (rowSample p yz π ω)
                ∂freeRows p yz π
            ∂(torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p)) := by
  let g : SlabSample p → ℝ≥0∞ := fun s =>
    ∫⁻ z, f z ∂(allocationLaw p s).map (fun L => (s, L))
  have hg : Measurable g := (Measure.measurable_lintegral hf).comp
    (SFLean.Full.W.F2LTO020.measurable_marking p)
  have he (s : SlabSample p) : g s = ∫⁻ L, f (s, L) ∂allocationLaw p s :=
    lintegral_map hf measurable_prodMk_left
  change (∫⁻ z, f z ∂(ordinarySlab p).bind
    (fun s => (allocationLaw p s).map (fun L => (s, L)))) = _
  rw [Measure.lintegral_bind
    (SFLean.Full.W.F2LTO020.measurable_marking p).aemeasurable hf.aemeasurable]
  change (∫⁻ s, g s ∂ordinarySlab p) = _
  rw [lintegral_ordinarySlab_rows p g hg]
  simp_rw [he]

end SFLean.Full.W.CC01.Dens
