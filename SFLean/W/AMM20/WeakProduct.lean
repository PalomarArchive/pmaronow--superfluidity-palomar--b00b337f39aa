module

public import SFLean.W.AMM20.ChainRule

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SFLean.Full.W.AMM20

open SFLean.Full.Contrib SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM20
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Fix2.SAND

theorem formPair_color (a : Application) (D : SectorData (d := 3) a.pathJob.geometry)
    {J : Type} (K : Hamiltonian (Colored a) J) (hK : ColorHeatLinked a D K)
    (f : Colored a) (hf : f ∈ formDomain K) (g : Colored a) (hg : g ∈ formDomain K) :
    formPair K f g = ∑ σ, formPair (D.K σ) (colorInclusion a f σ) (colorInclusion a g σ) := by
  rw [hK.2.1.2 f hf g hg]
  exact SDX035.finiteSumHamiltonian_pair D.K ((hK.2.1.1 f).mp hf) ((hK.2.1.1 g).mp hg)

theorem inner_gradient (a : Application) (ha : a.Valid)
    (G : Colored a →L[ℂ] Colored a) (hG : GradientLinked a G) (f : Colored a) :
    inner ℂ f (G f) = ∑ σ,
      inner ℂ (colorInclusion a f σ) (sectorGradient a ha σ (colorInclusion a f σ)) := by
  rw [← (colorInclusion a).inner_map_map, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun σ _ =>
    congrArg (inner ℂ (colorInclusion a f σ)) (sectorGradient_intertwines a ha G hG f σ)

/-- Reduction to two concrete native smooth-core obligations. -/
theorem WeakProductStatement_of_nativeCore
    (hinj : NativeCoreInjectivityStatement) (hcore : NativeCoreStabilityStatement) :
    SFLean.Full.Contrib.AMM.WeakProductStatement := by
  intro a ha M hM D hD J K hK G hG
  have hproduct := sectorProductRule_of_nativeCore hinj hcore a ha D hD
  have hsector (f : Colored a) (hf : f ∈ formDomain K) (σ) :
      colorInclusion a f σ ∈ formDomain (D.K σ) :=
    (SDX035.finiteSumHamiltonian_domain D.K _).mp ((hK.2.1.1 f).mp hf) σ
  have hdomain : ∀ (t : ℝ) (f : Colored a), f ∈ formDomain K →
      multiplier M.A t f ∈ formDomain K := by
    intro t f hf
    apply (hK.2.1.1 _).mpr
    apply (SDX035.finiteSumHamiltonian_domain D.K _).mpr
    intro σ
    exact (sectorMultiplier_intertwines a ha M hM t f σ).symm ▸
      (hproduct σ).1 t _ (hsector f hf σ)
  refine ⟨hdomain, ?_⟩
  intro t f hf
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
    (hproduct σ).2 t (colorInclusion a f σ) (hsector f hf σ)
  change (formPair K f f).re - t ^ 2 * (inner ℂ f (G f)).re ≤ _
  rw [formPair_color a D K hK f hf f hf,
    formPair_color a D K hK _ (hdomain t f hf) _ (hdomain (-t) f hf),
    inner_gradient a ha G hG f]
  have hexp : ∀ s : ℝ, ∀ σ,
      colorInclusion a (multiplier M.A s f) σ =
        multiplier (sectorLog a ha σ) s (colorInclusion a f σ) :=
    fun s σ => sectorMultiplier_intertwines a ha M hM s f σ
  change (∑ σ, formPair (D.K σ) (colorInclusion a f σ) (colorInclusion a f σ)).re -
    t ^ 2 * (∑ σ, inner ℂ (colorInclusion a f σ)
      (sectorGradient a ha σ (colorInclusion a f σ))).re ≤
    (∑ σ, formPair (D.K σ)
      (colorInclusion a (multiplier M.A t f) σ)
      (colorInclusion a (multiplier M.A (-t) f) σ)).re
  have hright : (∑ σ, formPair (D.K σ)
      (colorInclusion a (multiplier M.A t f) σ)
      (colorInclusion a (multiplier M.A (-t) f) σ)) =
      ∑ σ, formPair (D.K σ)
        (multiplier (sectorLog a ha σ) t (colorInclusion a f σ))
        (multiplier (sectorLog a ha σ) (-t) (colorInclusion a f σ)) := by
    apply Finset.sum_congr rfl
    intro σ _
    exact congrArg₂ (formPair (D.K σ)) (hexp t σ) (hexp (-t) σ)
  rw [hright, Complex.re_sum, Complex.re_sum, Complex.re_sum]
  simpa only [formValue, Finset.sum_sub_distrib, Finset.mul_sum] using hsum

end SFLean.Full.W.AMM20
