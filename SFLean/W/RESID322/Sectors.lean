module

public import SFLean.W.RESID322.Fields
public import SFLean.W.RESID322.Restriction
public import SFLean.W.SDX036.DirectSumHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.RESID322

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Contrib.RESID322
open SFLean.Full.Thermal.Sandwich

theorem perturbed_sum_domain (a : Application)
    (D : SFLean.Full.Fix2.SAND.SectorData (d := 3) a.pathJob.geometry)
    (H : ∀ σ, Hamiltonian (SectorSpace a.pathJob.geometry σ) (D.index σ))
    (hdom : ∀ σ, formDomain (H σ) = formDomain (D.K σ)) :
    formDomain (SDX035.finiteSumHamiltonian H) =
      formDomain (SDX035.finiteSumHamiltonian D.K) := by
  ext f
  simp only [SDX035.finiteSumHamiltonian_domain, hdom]

theorem perturbed_sum_pair (a : Application) (W : SFLean.Full.Defs.Paths.R3 → ℝ)
    (hW : SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (D : SFLean.Full.Fix2.SAND.SectorData (d := 3) a.pathJob.geometry)
    (H : ∀ σ, Hamiltonian (SectorSpace a.pathJob.geometry σ) (D.index σ))
    (hdom : ∀ σ, formDomain (H σ) = formDomain (D.K σ))
    (hpair : ∀ σ, ∀ f ∈ formDomain (D.K σ), ∀ g ∈ formDomain (D.K σ),
      formPair (H σ) f g = formPair (D.K σ) f g -
        inner ℂ f (sectorMultiplier a W hW σ g))
    (f : ColoredLabelled a.pathJob.geometry)
    (hf : f ∈ formDomain (SDX035.finiteSumHamiltonian D.K))
    (g : ColoredLabelled a.pathJob.geometry)
    (hg : g ∈ formDomain (SDX035.finiteSumHamiltonian D.K)) :
    formPair (SDX035.finiteSumHamiltonian H) f g =
      formPair (SDX035.finiteSumHamiltonian D.K) f g -
        inner ℂ f (labelledMultiplier a W hW g) := by
  have hfH : f ∈ formDomain (SDX035.finiteSumHamiltonian H) :=
    perturbed_sum_domain a D H hdom ▸ hf
  have hgH : g ∈ formDomain (SDX035.finiteSumHamiltonian H) :=
    perturbed_sum_domain a D H hdom ▸ hg
  rw [SDX035.finiteSumHamiltonian_pair H hfH hgH,
    SDX035.finiteSumHamiltonian_pair D.K hf hg, PiLp.inner_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => hpair σ (f σ)
    ((SDX035.finiteSumHamiltonian_domain D.K f).mp hf σ) (g σ)
    ((SDX035.finiteSumHamiltonian_domain D.K g).mp hg σ)

theorem tilted_heat_sector
    (a : Application)
    (hW : SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native a.q).geometry (field a))
    (M : ColorMaps a) (hM : MapsLinked a M)
    (D : SFLean.Full.Fix2.SAND.SectorData (d := 3) a.pathJob.geometry)
    (H : ∀ σ, Hamiltonian (SectorSpace a.pathJob.geometry σ) (D.index σ))
    (hreg : ∀ σ, HeatRegular (H σ))
    (hdom : ∀ σ, formDomain (H σ) = formDomain (D.K σ))
    (hpair : ∀ σ, ∀ f ∈ formDomain (D.K σ), ∀ g ∈ formDomain (D.K σ),
      formPair (H σ) f g = formPair (D.K σ) f g -
        inner ℂ f (sectorMultiplier a (field a) hW σ g))
    {J : Type} (K L : Hamiltonian (Colored a) J)
    (hK : ColorHeatLinked a D K)
    (G : Colored a →L[ℂ] Colored a) (hG : GradientLinked a G)
    (hL : HeatRegular L)
    (hTilt : TiltedForm K L M.A G
      (SFLean.Full.Thermal.Slab.delta (SFLean.Full.Contrib.SUPT.native a.q)))
    (t : ℝ) (ht : 0 ≤ t) (f : Colored a)
    (σ : Assignment a.q.N (a.nstar + 1)) :
    colorInclusion a (heat L t f) σ = heat (H σ) t (colorInclusion a f σ) := by
  let B := SDX035.finiteSumHamiltonian D.K
  let C := SDX035.finiteSumHamiltonian H
  have he := perturbed_heat_restriction K L B C (colorInclusion a)
    (fieldOperator M.A G
      (SFLean.Full.Thermal.Slab.delta (SFLean.Full.Contrib.SUPT.native a.q)))
    (labelledMultiplier a (field a) hW) hK.2.1 hK.2.2 hTilt.1
    (perturbed_sum_domain a D H hdom) hTilt.2
    (perturbed_sum_pair a (field a) hW D H hdom hpair)
    (SDX016.fieldOperator_symmetric M.A G _ hM.2.1 hG.1)
    (labelledMultiplier_symmetric a (field a) hW)
    (field_intertwines a hW M hM G hG) hL
    (SDX035.finiteSumHamiltonian_heatRegular H hreg) t ht f
  have hs := SDX036.DirectSumHeatStatement_holds a.pathJob.geometry C H
    ⟨SDX035.finiteSumHamiltonian_domain H,
      fun _ hf _ hg => SDX035.finiteSumHamiltonian_pair H hf hg⟩
    (SDX035.finiteSumHamiltonian_heatRegular H hreg) hreg t ht (colorInclusion a f) σ
  exact (congrArg (fun v : ColoredLabelled a.pathJob.geometry => v σ) he).symm.trans hs

end SFLean.Full.W.RESID322
