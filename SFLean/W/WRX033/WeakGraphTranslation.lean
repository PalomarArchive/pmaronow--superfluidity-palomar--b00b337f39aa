module

public import SFLean.Full.Response.TranslationNodes

@[expose] public section

/-! Translation invariance of the concrete weak Hamiltonian graph. -/

noncomputable section
set_option autoImplicit false

open Set
open SFLean.Full.Operators SFLean.Full.Response

namespace SFLean.Full.W.WRX033

/-- A unitary preserving the scalar generators preserves their closed span. -/
theorem physicalSpace_map_mem
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype ι]
    (D : Set (FormJet H ι)) (T : H ≃ₗᵢ[ℂ] H)
    (J : FormJet H ι → FormJet H ι)
    (hJ : ∀ u ∈ D, J u ∈ D)
    (hs : ∀ u, scalar (J u) = T (scalar u))
    {f : H} (hf : f ∈ physicalSpace D) : T f ∈ physicalSpace D := by
  have hmap : (Submodule.span ℂ (scalar '' D)).map T.toLinearEquiv.toLinearMap ≤
      Submodule.span ℂ (scalar '' D) := by
    rw [Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨J u, hJ u hu, hs u⟩
  have hclosure := (Submodule.span ℂ (scalar '' D)).topologicalClosure_map
    T.toLinearIsometry.toContinuousLinearMap
  exact (hclosure.trans (Submodule.topologicalClosure_mono hmap)) ⟨f, hf, rfl⟩

/-- Translation by the opposite vector reverses translation of every jet component. -/
theorem jetTranslate_cancel {N : ℕ} {L : Length}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (hU : IsTranslation U)
    (z : R3) (u : TorusJet N L) : jetTranslate U z (jetTranslate U (-z) u) = u := by
  have hcancel (f : TorusL2 N L) : U z (U (-z) f) = f := by
    rw [← hU.2.2.1 z (-z) f, add_neg_cancel]
    exact hU.2.1 f
  apply WithLp.ofLp_injective
  funext p
  cases p <;> simp [jetTranslate, makeJet, scalar, gradient, hcancel]

theorem WeakGraphTranslationStatement_holds :
    SFLean.Full.Response.WeakGraphTranslationStatement := by
  intro _ N L a U hU hform z f g hfg
  have hphysical (w : R3) (h : torusSpace N L a) :
      U w (h : TorusL2 N L) ∈ physicalSpace (torusFormDomain N L a) :=
    physicalSpace_map_mem (torusFormDomain N L a) (U w) (jetTranslate U w)
      (fun u hu => (hform.1 w u).mp hu) (fun _ => rfl) h.property
  let f' : torusSpace N L a := ⟨U z (f : TorusL2 N L), hphysical z f⟩
  let g' : torusSpace N L a := ⟨U z (g : TorusL2 N L), hphysical z g⟩
  refine ⟨f', g', rfl, rfl, ?_⟩
  obtain ⟨u, hu, huf, heq⟩ := hfg
  refine ⟨jetTranslate U z u, (hform.1 z u).mp hu, ?_, ?_⟩
  · change U z (scalar u) = U z (f : TorusL2 N L)
    exact congrArg (U z) huf
  · intro v hv
    have hvneg := (hform.1 (-z) v).mp hv
    change kineticPair v (jetTranslate U z u) =
      inner ℂ (scalar v) (U z (g : TorusL2 N L))
    calc
      kineticPair v (jetTranslate U z u) =
          kineticPair (jetTranslate U z (jetTranslate U (-z) v)) (jetTranslate U z u) := by
            rw [jetTranslate_cancel U hU z v]
      _ = kineticPair (jetTranslate U (-z) v) u := hform.2 z _ _ hvneg hu
      _ = inner ℂ (scalar (jetTranslate U (-z) v)) (g : TorusL2 N L) :=
        heq _ hvneg
      _ = inner ℂ (scalar v) (U z (g : TorusL2 N L)) := by
        rw [← (U z).inner_map_map (scalar (jetTranslate U (-z) v)) (g : TorusL2 N L)]
        change inner ℂ (U z (U (-z) (scalar v))) (U z (g : TorusL2 N L)) = _
        rw [← hU.2.2.1 z (-z) (scalar v), add_neg_cancel, hU.2.1]

end SFLean.Full.W.WRX033
