module

public import SFLean.Full.Routes.ConsumerBridge

@[expose] public section

noncomputable section

open scoped Classical

namespace SFLean.Full.W.RTW002

open SFLean.Full.Routes

def rawOutput {K : ℕ} (γ : Option (SFLean.Surgery.Route (surgeryGeom K))) :
    Option (List (Cell K)) :=
  γ.map SFLean.Surgery.Route.cells

theorem route_cells_injective (K : ℕ) :
    Function.Injective (SFLean.Surgery.Route.cells (G := surgeryGeom K)) := by
  intro γ γ' h
  cases γ
  cases γ'
  cases h
  rfl

theorem rawOutput_injective (K : ℕ) : Function.Injective (rawOutput (K := K)) := by
  exact Option.map_injective (route_cells_injective K)

theorem rawOutput_typedOutput {K : ℕ} (γ : Option (List (Cell K)))
    (hγ : ∀ P, γ = some P → isRoute P) : rawOutput (typedOutput γ) = γ := by
  cases γ with
  | none => rfl
  | some P => simp [typedOutput, hγ P rfl, rawOutput, typedRoute]

theorem typedOutput_eq_iff {K : ℕ} (γ : Option (List (Cell K)))
    (hγ : ∀ P, γ = some P → isRoute P)
    (δ : Option (SFLean.Surgery.Route (surgeryGeom K))) :
    typedOutput γ = δ ↔ γ = rawOutput δ := by
  rw [← (rawOutput_injective K).eq_iff, rawOutput_typedOutput γ hγ]

theorem neighborhood_rawOutput {K : ℕ} (r : ℕ)
    (γ : Option (SFLean.Surgery.Route (surgeryGeom K))) :
    SFLean.Surgery.neighborhood (surgeryGeom K) r γ = near r (outputCells (rawOutput γ)) := by
  cases γ <;> simp [SFLean.Surgery.neighborhood, near, outputCells, cells, rawOutput,
    surgeryGeom]

theorem neighborhood_typedOutput {K : ℕ} (r : ℕ) (γ : Option (List (Cell K)))
    (hγ : ∀ P, γ = some P → isRoute P) :
    SFLean.Surgery.neighborhood (surgeryGeom K) r (typedOutput γ) =
      near r (outputCells γ) := by
  rw [neighborhood_rawOutput, rawOutput_typedOutput γ hγ]

theorem routeList_dictionary {K : ℕ} {Ω : Type} (walk : Ω → List (Cell K))
    (router : Set (Cell K) → Ω → Option (List (Cell K)))
    (hrouter : ∀ B ω P, router B ω = some P → isRoute P)
    (V B₀ : Finset (Cell K)) (ω ω' : Ω) :
    SFLean.Surgery.routeList (surgeryRouteMap walk router) V B₀ ω ω' =
      (feasiblePairs V B₀ (fun B => router B ω) (fun B => router B ω')).image
        (fun p => (typedOutput p.1, typedOutput p.2)) := by
  simp only [SFLean.Surgery.routeList, feasiblePairs, Finset.image_image]
  congr 1
  apply Finset.filter_congr
  intro b hb
  dsimp only [localChanges, surgeryRouteMap]
  rw [neighborhood_typedOutput 1 _ (fun P h => hrouter _ _ P h),
    neighborhood_typedOutput 1 _ (fun P h => hrouter _ _ P h)]

theorem H5cRealizationStatement_holds : SFLean.Full.Routes.H5cRealizationStatement := by
  intro hstab hast K Ω walk router R Rc hK hRc hw ω ω' V B₀ hB₀
  have hvalid : ∀ B ω P, router B ω = some P → isRoute P :=
    fun B ω P hp => (hw ω).2.2.1 B P hp
  have hctx : stabilityContext (walk ω) (walk ω')
      (fun B => router B ω) (fun B => router B ω') R Rc :=
    ⟨hK, (hw ω).1, (hw ω').1, (hw ω).2.1, (hw ω').2.1,
      (hw ω).2.2, (hw ω').2.2, hRc⟩
  have hA := hast K Ω walk router Rc V ω ω' hK (by omega)
  unfold SFLean.Surgery.H5c
  rw [hA]
  refine ⟨?_, ?_, ?_⟩
  · rw [routeList_dictionary walk router hvalid]
    exact Finset.card_image_le.trans
      (hstab.2.1 K (walk ω) (walk ω') _ _ R Rc hctx V B₀ hB₀)
  · intro hzero γ γ' B₁ B₂ hB₁ hB₂ hch₁ hch₂
    rw [neighborhood_rawOutput] at hch₁ hch₂
    change (typedOutput (router (B₁ : Set (Cell K)) ω) = γ ∧
      typedOutput (router (B₂ : Set (Cell K)) ω') = γ') ↔
      (typedOutput (router (B₀ : Set (Cell K)) ω) = γ ∧
      typedOutput (router (B₀ : Set (Cell K)) ω') = γ')
    simp only [typedOutput_eq_iff _ (fun P hp => hvalid _ _ P hp) _]
    exact hstab.2.2.1 K (walk ω) (walk ω') _ _ R Rc hctx V B₀ B₁ B₂
      (rawOutput γ) (rawOutput γ') hB₀ hB₁ hB₂ hzero ⟨hch₁, hch₂⟩
  · intro B₁ B₂ hB₁ hB₂
    have hcharge := hstab.2.2.2 K (walk ω) (walk ω') _ _ R Rc hctx V B₁ B₂ hB₁ hB₂
    dsimp only [surgeryRouteMap]
    rw [SFLean.Surgery.JR,
      typedOutputDictionary K _ (fun P hp => hvalid _ _ P hp),
      typedOutputDictionary K _ (fun P hp => hvalid _ _ P hp),
      encounterDictionary, encounterDictionary]
    exact_mod_cast hcharge

end SFLean.Full.W.RTW002
