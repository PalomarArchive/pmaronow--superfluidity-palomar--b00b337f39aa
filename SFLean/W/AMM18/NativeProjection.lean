module

public import SFLean.W.AMM18.NativeForms
public import SFLean.W.SDX021.FormPair

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.AMM18
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.W.SDX004

theorem average_formPair {G H I : Type*} [Fintype G] [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Hamiltonian H I) (hK : HeatRegular K) (R : G → H →ₗᵢ[ℂ] H)
    (h1 : ∀ f, R 1 f = f) (hmul : ∀ r s f, R r (R s f) = R (r * s) f)
    (hdom : ∀ r f, f ∈ formDomain K → R r f ∈ formDomain K)
    (hpair : ∀ r f g, f ∈ formDomain K → g ∈ formDomain K →
      formPair K (R r f) (R r g) = formPair K f g)
    {f g : H} (hf : f ∈ formDomain K) (hg : g ∈ formDomain K) :
    formPair K (groupAverage R f) g = formPair K f (groupAverage R g) := by
  classical
  have hswap (r : G) : formPair K (R r f) g = formPair K f (R r⁻¹ g) := by
    have he := hpair r f (R r⁻¹ g) hf (hdom r⁻¹ g hg)
    rw [hmul, mul_inv_cancel, h1] at he
    exact he
  have hsum : FormDomainPairSummabilityStatement K :=
    fun _ _ hu _ hv => SDX035.formPair_summable K hu hv
  let c : ℂ := (Fintype.card G : ℂ)⁻¹
  have hc : star c = c := by simp [c]
  simp only [groupAverage_apply, Finset.smul_sum]
  change formPair K (∑ r, c • R r f) g = formPair K f (∑ r, c • R r g)
  rw [SDX021.formPair_sum_left K hsum hK (fun r => R r f) (fun r => hdom r f hf)
    (fun _ => c) g hg,
    SDX021.formPair_sum_right K hsum hK f hf (fun r => R r g) (fun r => hdom r g hg)
      (fun _ => c)]
  simp_rw [hc, hswap]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)

theorem ColorProjectionPairStatement_holds :
    Contrib.AMM18.ColorProjectionPairStatement := by
  intro a ha D hD f hf g hg
  let hB := geometry_colorBounds a.pathJob ha.2.2
  let hperm := geometry_permutationInvariant a.pathJob
  simp only [colorProjection_eq_average a hB hperm]
  apply average_formPair (SDX035.finiteSumHamiltonian D.K)
    (SDX035.finiteSumHamiltonian_heatRegular D.K hD.1)
    (coloredAction a.pathJob.geometry hB hperm)
    (coloredAction_one _ _ _) (coloredAction_mul _ _ _) _ _ hf hg
  · intro π u hu
    exact coloredAction_formDomain a.pathJob hB hperm D hD π hu
  · intro π u v hu hv
    exact coloredAction_formPair a.pathJob ha.2.2 (Contrib.SUPT.length a.q) rfl
      hB hperm D hD π hu hv

end SFLean.Full.W.AMM18
