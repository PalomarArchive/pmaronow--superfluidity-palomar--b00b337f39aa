module

public import SFLean.W.LNX038.SlabProduct
public import SFLean.W.LNX034.Marked

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.CC01.Factor
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

/-- Independent unnormalized Euclidean rows at the specified cut and assignment. -/
def freeRows (p : Parameters) (yz : Cuts p) (π : Equiv.Perm (Row p)) :
    Measure (Row p → Path) :=
  Measure.pi (fun i => bridgeMeasure (delta p) (yz.1 i) (yz.2 (π i)))

def rowSample (p : Parameters) (yz : Cuts p) (π : Equiv.Perm (Row p))
    (ω : Row p → Path) : SlabSample p :=
  (yz, (⟨π, π.bijective⟩, joinRows p ω))

def slabComponent (p : Parameters) (π : Equiv.Perm (Row p))
    (yz : Cuts p) : Measure (SlabSample p) :=
  symmetricKernel p (rest p) yz.2 yz.1 •
    (((SFLean.Full.Defs.Paths.euclideanBridge p.N (delta p) yz.1
      (fun i => yz.2 (π i))).restrict
        (SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω)).map
      (fun ω => (yz, (⟨π, π.bijective⟩, ω))))

theorem measurable_slabComponent (p : Parameters) (hΩ : IsOpen p.Ω)
    (π : Equiv.Perm (Row p)) : Measurable (slabComponent p π) :=
  SFLean.Full.W.LNX034.slabTerm_measurable p hΩ (delta p) (rest p) π

theorem measurable_rowSample (p : Parameters) (yz : Cuts p) (π : Equiv.Perm (Row p)) :
    Measurable (rowSample p yz π) :=
  measurable_const.prodMk (measurable_const.prodMk
    (SFLean.Full.W.LNX038.continuous_joinRows p).measurable)

theorem bridge_freeRows (p : Parameters) (yz : Cuts p) (π : Equiv.Perm (Row p)) :
    (SFLean.Full.Defs.Paths.euclideanBridge p.N (delta p) yz.1
      (fun i => yz.2 (π i))).map SFLean.Full.W.LNX038.rowPaths = freeRows p yz π :=
  SFLean.Full.W.LNX038.euclideanBridge_rows p.N (delta p) yz.1 (fun i => yz.2 (π i))

theorem killed_bridge_rows (p : Parameters) (yz : Cuts p) (π : Equiv.Perm (Row p)) :
    (((SFLean.Full.Defs.Paths.euclideanBridge p.N (delta p) yz.1
      (fun i => yz.2 (π i))).restrict
        (SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω)).map
      (fun ω => (yz, (⟨π, π.bijective⟩, ω)))) =
    ((freeRows p yz π).restrict
      {ω | joinRows p ω ∈ SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω}).map
      (rowSample p yz π) := by
  rw [← SFLean.Full.W.LNX038.product_bridge_restrict p (delta p) yz.1
    (fun i => yz.2 (π i)), Measure.map_map]
  · rfl
  · exact measurable_const.prodMk (measurable_const.prodMk measurable_id)
  · exact (SFLean.Full.W.LNX038.continuous_joinRows p).measurable

theorem lintegral_slabComponent_rows (p : Parameters) (π : Equiv.Perm (Row p))
    (yz : Cuts p) (f : SlabSample p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s, f s ∂slabComponent p π yz) =
      symmetricKernel p (rest p) yz.2 yz.1 *
        ∫⁻ ω in {ω | joinRows p ω ∈
          SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω},
          f (rowSample p yz π ω) ∂freeRows p yz π := by
  rw [slabComponent, lintegral_smul_measure, killed_bridge_rows,
    lintegral_map hf (measurable_rowSample p yz π), smul_eq_mul]

theorem lintegral_ordinarySlab_rows (p : Parameters) (hΩ : IsOpen p.Ω)
    (f : SlabSample p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s, f s ∂ordinarySlab p) =
      ((p.N.factorial : ℝ≥0∞) * mass p.Ω p.N (side p) (r p) p.temperature)⁻¹ *
        ∑ π : Equiv.Perm (Row p), ∫⁻ yz : Cuts p,
          symmetricKernel p (rest p) yz.2 yz.1 *
            ∫⁻ ω in {ω | joinRows p ω ∈
              SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω},
              f (rowSample p yz π ω) ∂freeRows p yz π
          ∂(SFLean.Full.Defs.Paths.configurationLebesgue p.N).prod
            (SFLean.Full.Defs.Paths.configurationLebesgue p.N) := by
  rw [ordinarySlab, lintegral_smul_measure]
  congr 1
  change (∫⁻ s, f s ∂Measure.sum (fun π =>
    ((SFLean.Full.Defs.Paths.configurationLebesgue p.N).prod
      (SFLean.Full.Defs.Paths.configurationLebesgue p.N)).bind (slabComponent p π))) = _
  rw [lintegral_sum_measure, tsum_fintype]
  apply Finset.sum_congr rfl
  intro π _
  rw [Measure.lintegral_bind (measurable_slabComponent p hΩ π).aemeasurable hf.aemeasurable]
  exact lintegral_congr fun yz => lintegral_slabComponent_rows p π yz f hf

theorem lintegral_markedSlab_rows (p : Parameters) (hΩ : IsOpen p.Ω)
    (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂markedSlab p) =
      ((p.N.factorial : ℝ≥0∞) * mass p.Ω p.N (side p) (r p) p.temperature)⁻¹ *
        ∑ π : Equiv.Perm (Row p), ∫⁻ yz : Cuts p,
          symmetricKernel p (rest p) yz.2 yz.1 *
            ∫⁻ ω in {ω | joinRows p ω ∈
              SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω},
              ∫⁻ L, f (rowSample p yz π ω,L) ∂allocationLaw p (rowSample p yz π ω)
            ∂freeRows p yz π
          ∂(SFLean.Full.Defs.Paths.configurationLebesgue p.N).prod
            (SFLean.Full.Defs.Paths.configurationLebesgue p.N) := by
  let g : SlabSample p → ℝ≥0∞ := fun s =>
    ∫⁻ z, f z ∂(allocationLaw p s).map (fun L => (s,L))
  have hg : Measurable g := (Measure.measurable_lintegral hf).comp
    (SFLean.Full.W.LNX034.markedKernel_measurable p)
  have he (s : SlabSample p) : g s = ∫⁻ L, f (s,L) ∂allocationLaw p s :=
    lintegral_map hf measurable_prodMk_left
  rw [markedSlab, Measure.lintegral_bind
    (SFLean.Full.W.LNX034.markedKernel_measurable p).aemeasurable hf.aemeasurable]
  change (∫⁻ s, g s ∂ordinarySlab p) = _
  rw [lintegral_ordinarySlab_rows p hΩ g hg]
  simp_rw [he]

end SFLean.Full.W.CC01.Factor
