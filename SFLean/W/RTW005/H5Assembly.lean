module

public import SFLean.Full.Routes.ConsumerBridge

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW005

open SFLean.Full.Routes

theorem mem_allTorus (K : ℕ) [NeZero K] (z : Cell K) : z ∈ allTorus K := by
  exact Finset.mem_image.mpr ⟨z.coord, Finset.mem_univ _, rfl⟩

theorem mem_cubeCells {H : ℕ} {x z : Vertex} (hz : z ∈ cube H x) :
    z ∈ cubeCells H x := by
  let t : Fin 3 → Fin H := fun i =>
    ⟨(intCoord z i - intCoord x i).toNat, by
      have hi := hz i
      omega⟩
  apply Finset.mem_image.mpr
  refine ⟨t, Finset.mem_univ _, ?_⟩
  apply (cellEquiv 0).injective
  funext i
  change intCoord x i + (t i).val = intCoord z i
  dsimp [t]
  have hi := hz i
  omega

theorem iterated_bound {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (μ : Measure Ω) [SFinite μ]
    (J : Ω × Ω → ℝ) (A : E × (Ω × Ω) → ℝ)
    (hJ : Measurable J) (hA : Measurable A) (ε c b : ℝ)
    (h : (∫⁻ V, ∫⁻ z, ENNReal.ofReal (Real.exp (ε * J z + c * A (V,z)))
      ∂(μ.prod μ) ∂ν) ≤ ENNReal.ofReal b) :
    (∫⁻ V, ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal (Real.exp
      (ε * J (ω,ω') + c * A (V,(ω,ω')))) ∂μ ∂μ ∂ν) ≤ ENNReal.ofReal b := by
  calc
    _ = ∫⁻ V, ∫⁻ z, ENNReal.ofReal (Real.exp (ε * J z + c * A (V,z)))
        ∂(μ.prod μ) ∂ν := by
      apply lintegral_congr
      intro V
      symm
      apply lintegral_prod
      exact ((hJ.const_mul ε).add
        ((hA.comp (measurable_const.prodMk measurable_id)).const_mul c)).exp.ennreal_ofReal.aemeasurable
    _ ≤ _ := h

theorem H5AssemblyStatement_holds : SFLean.Full.Routes.H5AssemblyStatement := by
  intro hreal hr hg hseed hstat hs hm hrej hfinal hw R Rc hR hRc
  have hRc1 : 1 ≤ Rc := by omega
  obtain ⟨κ, hκ, ξ, hξ, C, hC, hmW, hmA⟩ := hm R Rc hRc1
  obtain ⟨Cacc, hCacc, hrejW, hrejA⟩ := hrej
  have hwin := fun c : ℝ => hw Rc hRc1 (max c 0) ξ (le_max_right _ _) hξ.1
  choose penv hpenv hwindow using hwin
  have hconditions (c p ε : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p)
      (hpp : p ≤ penv c) (hε : 0 ≤ ε) (hεκ : ε ≤ κ / 2) :
      finalConditions R Rc κ ξ C p c ε := by
    have hq := hwindow c p hp hpp
    rw [max_eq_left hc] at hq
    exact ⟨hRc1, hκ, hξ, hC, ⟨hmW, hmA⟩, hp, hc, hε, by linarith,
      hq.1, hq.2.2⟩
  have hrealized := hreal hr hg hseed hstat hs R Rc hRc
  refine ⟨κ, ξ, C, Cacc, penv, hκ.1, hξ.1, hC, hCacc,
    (fun c _ => hpenv c), ?_, ?_⟩
  · intro K hK
    let : NeZero K := ⟨by omega⟩
    obtain ⟨hsk, hrouter, _, _, hstab⟩ := hrealized.1 K hK
    change SFLean.Skeleton.H5 (windingModel K) (allTorus K) K
      (routeConstants R Rc κ ξ C Cacc penv)
    refine ⟨hsk, hrouter, (hseed.1 K hK).1, hR, hRc, hκ.1, by norm_num [routeConstants],
      hCacc, charge_nonneg R, (fun c _ => ⟨hpenv c, hC⟩), ?_, ?_, hstab, ?_⟩
    · intro B hB
      refine ⟨hrouter.1 B, ?_⟩
      intro ω γ hout z hz
      change List (Cell K) at γ
      have hz' : z ∈ γ := List.mem_toFinset.mp hz
      exact ⟨mem_allTorus K z, ((hr.1 K hK ω).2 B γ hout).1 hz'⟩
    · intro ν p hν hp hpp hactive hrare
      exact hrejW K hK ν p hν hp hpp hrare
    · intro c p ε ν hc hp hpp hε hεκ hν hactive hrare
      let : IsProbabilityMeasure (windingLaw K) := (hseed.1 K hK).1
      have hb := (hfinal R Rc κ ξ C p c ε
        (hconditions c p ε hc hp hpp hε hεκ)).1 K hK ν hν hrare
      exact iterated_bound ν (windingLaw K) _
        (fun z => (overlap Rc z.1 (winding K z.2.1) (winding K z.2.2) : ℝ))
        (hstat.1 K R Rc hK).1
        ((measurable_of_countable _).comp (hstat.1 K R Rc hK).2.2) ε c (1 + C / K) hb
  · intro H hH x
    obtain ⟨hsk, hrouter, _, _, hstab⟩ := hrealized.2 H hH x
    refine ⟨hsk, hrouter, (hseed.2 H hH).1, hR, hRc, hκ.1, by norm_num [routeConstants],
      hCacc, charge_nonneg R, (fun c _ => ⟨hpenv c, hC⟩), ?_, ?_, hstab, ?_⟩
    · intro B hB
      refine ⟨hrouter.1 B, ?_⟩
      intro ω γ hout z hz
      change List Vertex at γ
      have hz' : z ∈ γ := List.mem_toFinset.mp hz
      have hout' := (hr.2.1 H hH x ω).2 B γ hout
      exact ⟨mem_cubeCells (hout'.2.2.2.2.2 (hout'.2.2.2.2.1 hz')), hout'.1 hz'⟩
    · intro ν p hν hp hpp hactive hrare
      exact hrejA H hH x ν p hν hp hpp hrare
    · intro c p ε ν hc hp hpp hε hεκ hν hactive hrare
      let : IsProbabilityMeasure (areaLaw H) := (hseed.2 H hH).1
      have hb := (hfinal R Rc κ ξ C p c ε
        (hconditions c p ε hc hp hpp hε hεκ)).2 H hH x ν hν hrare
      exact iterated_bound ν (areaLaw H) _
        (fun z => (overlap Rc z.1 (polygon H x z.2.1) (polygon H x z.2.2) : ℝ))
        (hstat.2 H R Rc hH x).1
        ((measurable_of_countable _).comp (hstat.2 H R Rc hH x).2.2) ε c (1 + C / H) hb

end SFLean.Full.W.RTW005
