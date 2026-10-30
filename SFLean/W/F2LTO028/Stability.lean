module

public import SFLean.W.F2LTO028.RouteCoding

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO028

theorem JR_raw {K : ℕ} {D : Type} (e : SFLean.Full.Routes.Cell K ≃ D)
    (g : SFLean.Surgery.CellGeom D)
    (hd : ∀ x y, g.dist (e x) (e y) = SFLean.Full.Routes.dist x y)
    (R : ℕ) (γ γ' : Option (SFLean.Surgery.Route g)) :
    SFLean.Surgery.JR R γ γ' = SFLean.Full.Routes.encounter R
      (raw e γ).toList.flatten (raw e γ').toList.flatten := by
  have hd' (x y : D) : SFLean.Full.Routes.dist (e.symm x) (e.symm y) = g.dist x y := by
    simpa only [Equiv.apply_symm_apply] using (hd (e.symm x) (e.symm y)).symm
  rw [raw_flat, raw_flat]
  exact (encounter_map e.symm g (SFLean.Full.Routes.surgeryGeom K) hd' R _ _).symm.trans
    (SFLean.Full.Routes.encounterDictionary _ _ _ _)

theorem h5c_transfer {K : ℕ} (S : SFLean.SkeletonB.SurgeryModel)
    (e : SFLean.Full.Routes.Cell K ≃ S.Cell)
    (f : SFLean.Full.Routes.WindingSeed K ≃ S.Skel)
    (hd : ∀ x y, S.geom.dist (e x) (e y) = SFLean.Full.Routes.dist x y)
    (hr : ∀ B ω, raw e (S.router.route B (f ω)) =
      SFLean.Full.Routes.windingRouter K (back e B) ω)
    (hw : ∀ ω, S.router.skelCells (f ω) = (SFLean.Full.Routes.winding K ω).map e)
    (hA : ∀ V ω ω', SFLean.Surgery.Astar S.router S.cmp.Rc V (f ω) (f ω') =
      SFLean.Full.Routes.overlap S.cmp.Rc (back e V)
        (SFLean.Full.Routes.winding K ω) (SFLean.Full.Routes.winding K ω'))
    (Cch : ℝ)
    (hs : SFLean.Full.Routes.RawStability (SFLean.Full.Routes.winding K)
      (SFLean.Full.Routes.windingRouter K) S.cmp.R S.cmp.Rc Cch)
    (ω ω' : SFLean.Full.Routes.WindingSeed K) (V B₀ : Finset S.Cell) (hB : B₀ ⊆ V) :
    SFLean.Surgery.H5c S.router S.cmp.R S.cmp.Rc Cch (f ω) (f ω') V B₀ := by
  have hstab := hs ω ω' (back e V) (back e B₀) (back_subset e hB)
  unfold SFLean.Surgery.H5c
  rw [hA]
  refine ⟨?_, ?_, ?_⟩
  · let code := fun z : Option (SFLean.Surgery.Route S.geom) ×
        Option (SFLean.Surgery.Route S.geom) => (raw e z.1, raw e z.2)
    have hi : Function.Injective code := by
      intro x y h
      exact Prod.ext ((raw_injective e) (congrArg Prod.fst h))
        ((raw_injective e) (congrArg Prod.snd h))
    have hsub : (SFLean.Surgery.routeList S.router V B₀ (f ω) (f ω')).image code ⊆
        SFLean.Full.Routes.feasiblePairs (back e V) (back e B₀)
          (fun B => SFLean.Full.Routes.windingRouter K B ω)
          (fun B => SFLean.Full.Routes.windingRouter K B ω') := by
      intro z hz
      obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨⟨B₁,B₂⟩,hpair,rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨hBs,hch₁,hch₂⟩ := Finset.mem_filter.mp hpair
      have hBs' := Finset.mem_product.mp hBs
      apply Finset.mem_image.mpr
      refine ⟨(back e B₁, back e B₂), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
          (back_subset e (Finset.mem_powerset.mp hBs'.1)),
          Finset.mem_powerset.mpr (back_subset e (Finset.mem_powerset.mp hBs'.2))⟩, ?_⟩
        have hc := localChanges_back e S.geom hd B₀ B₁ B₂ _ _ hch₁ hch₂
        simpa only [hr] using hc
      · exact (Prod.ext (hr B₁ ω) (hr B₂ ω')).symm
    rw [← Finset.card_image_of_injective _ hi]
    exact (Finset.card_le_card hsub).trans hstab.1
  · intro hz γ γ' B₁ B₂ h₁ h₂ hc₁ hc₂
    have hc := localChanges_back e S.geom hd B₀ B₁ B₂ γ γ' hc₁ hc₂
    have ht := hstab.2.1 hz (back e B₁) (back e B₂) (raw e γ) (raw e γ')
      (back_subset e h₁) (back_subset e h₂) hc
    simpa only [← hr, (raw_injective e).eq_iff] using ht
  · intro B₁ B₂ h₁ h₂
    have ht := hstab.2.2 (back e B₁) (back e B₂) (back_subset e h₁) (back_subset e h₂)
    rw [← hr, ← hr] at ht
    rw [JR_raw e S.geom hd, hw, hw,
      encounter_map e (SFLean.Full.Routes.surgeryGeom K) S.geom hd,
      SFLean.Full.Routes.encounterDictionary]
    exact ht

end SFLean.Full.W.F2LTO028
