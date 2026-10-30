module

public import SFLean.W.F2SAN008.KernelReduction
public import SFLean.W.F2SAN008.SpectralReduction

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ENNReal Topology

namespace SFLean.Full.W.F2SAN008

open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich

theorem sector_law_sfinite (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1)) :
    SFinite (P.geometry.law.restrict (colorAllowed P.geometry σ)) := by
  change SFinite ((SFLean.Full.Thermal.Slab.positionLaw P.q.geometry P.q.N).restrict _)
  cases P.q.geometry with
  | torus L =>
    simp only [SFLean.Full.Thermal.Slab.positionLaw]
    unfold SFLean.Full.Defs.Paths.startLaw SFLean.Full.Defs.Paths.configurationLebesgue
      SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  | container U =>
    simp only [SFLean.Full.Thermal.Slab.positionLaw]
    unfold SFLean.Full.Defs.Paths.configurationLebesgue SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance

theorem sector_heat_of_bridge_basis_action (P : PathJob)
    {J : Assignment P.q.N (P.nstar + 1) → Type}
    (K : ∀ σ, Hamiltonian (SectorSpace P.geometry σ) (J σ))
    (hlinked : PathDirichletLinked P K)
    (σ : Assignment P.q.N (P.nstar + 1)) (t : ℝ) (ht : 0 < t)
    (hfinite : ∀ᵐ xy ∂(P.geometry.law.restrict (colorAllowed P.geometry σ)).prod
      (P.geometry.law.restrict (colorAllowed P.geometry σ)), P.sectorENN t σ xy.1 xy.2 ≠ ⊤)
    (T : SectorSpace P.geometry σ →L[ℂ] SectorSpace P.geometry σ)
    (hbridge : RealKernelRepresents (P.geometry.law.restrict (colorAllowed P.geometry σ)) T
      (fun x y => (sectorBridge P t σ x y (sectorSurvival P σ)).toReal))
    (hT : ∀ j, T ((K σ).basis j) =
      (Real.exp (-t * ((K σ).energy j - sectorGap P.geometry σ)) : ℂ) • (K σ).basis j) :
    RealKernelRepresents (P.geometry.law.restrict (colorAllowed P.geometry σ))
      (heat (K σ) t) (P.sector t σ) := by
  let : SFinite (P.geometry.law.restrict (colorAllowed P.geometry σ)) := sector_law_sfinite P σ
  have hscaled := kernelRepresents_smul _ T _ hbridge (Real.exp (-t * sectorGap P.geometry σ))
  have haction : ∀ j, ((Real.exp (-t * sectorGap P.geometry σ) : ℂ) • T) ((K σ).basis j) =
      (Real.exp (-t * (K σ).energy j) : ℂ) • (K σ).basis j := by
    intro j
    have hexp : Real.exp (-t * sectorGap P.geometry σ) *
        Real.exp (-t * ((K σ).energy j - sectorGap P.geometry σ)) =
        Real.exp (-t * (K σ).energy j) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [smul_apply, hT, smul_smul, ← Complex.ofReal_mul, hexp]
  have hheat := kernelRepresents_heat_of_basis_action _ (K σ) (hlinked.1 σ) t ht
    _ _ hscaled haction
  apply kernelRepresents_congr _ _ _ _ hheat
  filter_upwards [hfinite] with xy hxy
  exact (sector_finite_real_formula P t σ xy.1 xy.2 hxy).2.symm

end SFLean.Full.W.F2SAN008
