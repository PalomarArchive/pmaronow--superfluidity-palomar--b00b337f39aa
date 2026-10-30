module

public import SFLean.W.F2LTO028.Transport

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO028
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem flatten_option_injective {C : Type} {x y : Option (List C)}
    (hx : x ≠ some []) (hy : y ≠ some [])
    (h : x.toList.flatten = y.toList.flatten) : x = y := by
  cases x <;> cases y <;> simp_all

theorem windingRouter_nonempty (K : ℕ) (B : Set (SFLean.Full.Routes.Cell K))
    (ω : SFLean.Full.Routes.WindingSeed K) :
    SFLean.Full.Routes.windingRouter K B ω ≠ some [] := by
  open SFLean.Full.Routes in
  intro h
  unfold windingRouter at h
  split at h
  · simp only [selectWinding, Option.map_eq_some_iff] at h
    obtain ⟨P, hP, hnil⟩ := h
    have hp : 0 < homology P 0 := by simpa using List.find?_some hP
    have hn : P = [] := List.eq_nil_of_length_eq_zero (by
      simpa only [canonical, List.length_rotate, List.length_nil] using
        congrArg List.length hnil)
    simp [hn, homology, edges] at hp
  · cases h

def raw {C D : Type} {g : SFLean.Surgery.CellGeom D} (e : C ≃ D)
    (γ : Option (SFLean.Surgery.Route g)) : Option (List C) :=
  γ.map (fun r => r.cells.map e.symm)

theorem raw_nonempty {C D : Type} {g : SFLean.Surgery.CellGeom D} (e : C ≃ D)
    (γ : Option (SFLean.Surgery.Route g)) : raw e γ ≠ some [] := by
  cases γ with
  | none => simp [raw]
  | some r =>
    intro h
    have hl := congrArg (fun o : Option (List C) => o.toList.flatten.length) h
    simp only [raw, Option.map_some, Option.toList_some, List.flatten_singleton,
      List.length_map, List.length_nil] at hl
    have := r.three_le
    omega

theorem route_cells_injective {C : Type} (g : SFLean.Surgery.CellGeom C) :
    Function.Injective (SFLean.Surgery.Route.cells (G := g)) := by
  rintro ⟨x,hx,h3,ha⟩ ⟨y,hy,h3',ha'⟩ h
  cases h
  rfl

theorem raw_injective {C D : Type} {g : SFLean.Surgery.CellGeom D} (e : C ≃ D) :
    Function.Injective (raw (g := g) e) := by
  apply Option.map_injective
  intro x y h
  apply route_cells_injective g
  have hm := congrArg (List.map e) h
  simpa [List.map_map] using hm

theorem raw_flat {C D : Type} {g : SFLean.Surgery.CellGeom D} (e : C ≃ D)
    (γ : Option (SFLean.Surgery.Route g)) :
    (raw e γ).toList.flatten = (γ.toList.flatMap SFLean.Surgery.Route.cells).map e.symm := by
  cases γ <;> simp [raw]

def back {C D : Type} [DecidableEq C] (e : C ≃ D) (B : Finset D) : Finset C :=
  B.image e.symm

@[simp] theorem mem_back {C D : Type} [DecidableEq C] (e : C ≃ D)
    (B : Finset D) (x : C) : x ∈ back e B ↔ e x ∈ B := by
  simp [back, Equiv.symm_apply_eq]

@[simp] theorem image_back {C D : Type} [DecidableEq C] [DecidableEq D]
    (e : C ≃ D) (B : Finset D) : (back e B).image e = B := by
  ext x
  simp only [Finset.mem_image, mem_back]
  constructor
  · rintro ⟨a,ha,rfl⟩; exact ha
  · intro hx; exact ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩

theorem back_subset {C D : Type} [DecidableEq C] (e : C ≃ D) {B V : Finset D}
    (h : B ⊆ V) : back e B ⊆ back e V := by
  intro x hx
  exact (mem_back e V x).mpr (h ((mem_back e B x).mp hx))

theorem back_coe {C D : Type} [DecidableEq C] (e : C ≃ D) (B : Finset D) :
    (back e B : Set C) = {x | e x ∈ B} := by ext x; simp

theorem back_symmDiff {C D : Type} [DecidableEq C] [DecidableEq D]
    (e : C ≃ D) (B V : Finset D) :
    back e (symmDiff B V) = symmDiff (back e B) (back e V) := by
  ext x
  simp [Finset.mem_symmDiff]

theorem near_raw {K : ℕ} {D : Type} (e : SFLean.Full.Routes.Cell K ≃ D)
    (g : SFLean.Surgery.CellGeom D)
    (hd : ∀ x y, g.dist (e x) (e y) = SFLean.Full.Routes.dist x y)
    (r : ℕ) (γ : Option (SFLean.Surgery.Route g)) (x : SFLean.Full.Routes.Cell K) :
    e x ∈ SFLean.Surgery.neighborhood g r γ ↔
      x ∈ SFLean.Full.Routes.near r (SFLean.Full.Routes.outputCells (raw e γ)) := by
  change (∃ y ∈ γ.toList.flatMap SFLean.Surgery.Route.cells, g.dist (e x) y ≤ r) ↔
    ∃ y ∈ (raw e γ).toList.flatten, SFLean.Full.Routes.dist x y ≤ r
  rw [raw_flat]
  constructor
  · rintro ⟨y,hy,hdist⟩
    refine ⟨e.symm y, List.mem_map.mpr ⟨y,hy,rfl⟩, ?_⟩
    simpa only [← hd, Equiv.apply_symm_apply] using hdist
  · rintro ⟨y,hy,hdist⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact ⟨z,hz, by simpa only [← hd, Equiv.apply_symm_apply] using hdist⟩

theorem localChanges_back {K : ℕ} {D : Type} [DecidableEq D]
    (e : SFLean.Full.Routes.Cell K ≃ D) (g : SFLean.Surgery.CellGeom D)
    (hd : ∀ x y, g.dist (e x) (e y) = SFLean.Full.Routes.dist x y)
    (B₀ B₁ B₂ : Finset D) (γ γ' : Option (SFLean.Surgery.Route g))
    (h₁ : (↑(symmDiff B₁ B₀) : Set D) ⊆ SFLean.Surgery.neighborhood g 1 γ')
    (h₂ : (↑(symmDiff B₂ B₀) : Set D) ⊆ SFLean.Surgery.neighborhood g 1 γ) :
    SFLean.Full.Routes.localChanges (back e B₀) (back e B₁) (back e B₂)
      (raw e γ) (raw e γ') := by
  constructor
  · intro x hx
    apply (near_raw e g hd 1 γ' x).mp
    apply h₁
    simpa only [Finset.mem_coe, Finset.mem_symmDiff, mem_back] using hx
  · intro x hx
    apply (near_raw e g hd 1 γ x).mp
    apply h₂
    simpa only [Finset.mem_coe, Finset.mem_symmDiff, mem_back] using hx

theorem encoding_raw (c : Choices) (p : SlabParams) (A : SurgeryAdapter p)
    (h : EncodingAgreementV2 c p A) (B : Finset (model A).Cell)
    (ω : SFLean.Full.Routes.WindingSeed p.K.val) :
    raw A.routeCellEquiv ((model A).router.route B (A.skelEquiv ω)) =
      SFLean.Full.Routes.windingRouter p.K.val (back A.routeCellEquiv B) ω := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hr,_⟩
  dsimp only [model, canonicalModel, installConstruction] at B hr ⊢
  apply flatten_option_injective (raw_nonempty _ _) (windingRouter_nonempty _ _ _)
  rw [raw_flat, hr]
  simp only [List.map_map, Function.comp_def, Equiv.symm_apply_apply,
    back_coe, List.map_id_fun', id_eq]
  rfl

theorem encoding_Astar (c : Choices) (p : SlabParams) (A : SurgeryAdapter p)
    (h : EncodingAgreementV2 c p A) (Rc : ℕ) (V : Finset (model A).Cell)
    (hK : 3 ≤ p.K.val) (hRc : 1 ≤ Rc)
    (ω ω' : SFLean.Full.Routes.WindingSeed p.K.val) :
    SFLean.Surgery.Astar (model A).router Rc V (A.skelEquiv ω) (A.skelEquiv ω') =
      SFLean.Full.Routes.overlap Rc (back A.routeCellEquiv V)
        (SFLean.Full.Routes.winding p.K.val ω) (SFLean.Full.Routes.winding p.K.val ω') := by
  have hw : ∀ ω, (model A).router.skelCells (A.skelEquiv ω) =
      (SFLean.Full.Routes.winding p.K.val ω).map A.routeCellEquiv := by
    rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hw,_⟩
    exact hw
  have hd := encoding_dist c p A h
  dsimp only [model, canonicalModel, installConstruction] at V hw hd ⊢
  have ht := Astar_map A.routeCellEquiv (SFLean.Full.Routes.surgeryGeom p.K.val)
    A.seed.geom hd (SFLean.Full.Routes.windingRouteMap p.K.val) A.seed.router
    A.skelEquiv hw Rc (back A.routeCellEquiv V) ω ω'
  have hdict := SFLean.Full.W.RTW001.AstarDictionaryStatement_holds p.K.val
    (SFLean.Full.Routes.WindingSeed p.K.val) (SFLean.Full.Routes.winding p.K.val)
    (SFLean.Full.Routes.windingRouter p.K.val) Rc (back A.routeCellEquiv V) ω ω'
    (Or.inr hK) hRc
  have ht' : SFLean.Surgery.Astar A.seed.router Rc V (A.skelEquiv ω) (A.skelEquiv ω') =
      SFLean.Surgery.Astar (SFLean.Full.Routes.windingRouteMap p.K.val) Rc
        (back A.routeCellEquiv V) ω ω' := by
    simpa only [image_back] using ht
  exact ht'.trans hdict

end SFLean.Full.W.F2LTO028
