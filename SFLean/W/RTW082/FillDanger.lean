module

public import SFLean.W.RTW082.ComponentGeometry
public import SFLean.W.RTW082.ProjectedBox
public import SFLean.W.RTW082.FillBox
public import SFLean.W.RTW082.LiftSpan

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

theorem fill_danger (K : ℕ) (hK : 20 ≤ K) (B : Set (Cell K)) (P : List (Cell K))
    (a : Vertex) (hsize : windingSizeOK K B P) (hfill : ¬ windingFillOK K B P a) :
    ∃ n : ℕ, ∃ y ∈ projectedBox n (project K a),
      y ∈ B ∧ atLeast (n+1) (component 1 B y) := by
  change ¬ ∀ C ∈ metComponents B P, ∀ D : Set Vertex,
    isComponent 1 (project K ⁻¹' C) D → project K a ∉ project K '' fill D at hfill
  push Not at hfill
  obtain ⟨C, hCP, D, hD, a', ha'fill, hpa⟩ := hfill
  obtain ⟨hCf, hCs⟩ := hsize C hCP
  let F := hCf.toFinset
  have hFC : (F : Set (Cell K)) = C := hCf.coe_toFinset
  have hFcard : F.card = C.ncard := (Set.ncard_eq_toFinset_card C hCf).symm
  obtain ⟨x, hx, hxC⟩ := met_component_root B P C hCP
  have hconn : connected 1 (F : Set (Cell K)) := by
    rw [hFC, hxC]
    exact component_connected B x hx
  have hsmall : F.card < K := by rw [hFcard]; exact hCs.trans_le (Nat.div_le_self _ _)
  obtain ⟨hDf, hspan⟩ := small_lift_span K (by omega) F hconn hsmall D
    (by simpa only [hFC] using hD)
  obtain ⟨r, hr, hDeq⟩ := hD
  have hrD : r ∈ D := by rw [hDeq]; exact component_refl hr
  have hrC : project K r ∈ C := hr
  have hm : 1 ≤ C.ncard := (Set.ncard_pos hCf).mpr ⟨project K r, hrC⟩
  have hbox := fill_subset_box D hDf ha'fill
  have hbound (i : Fin 3) : |intCoord r i-intCoord a' i| ≤ ((C.ncard-1:ℕ):ℤ) := by
    obtain ⟨⟨l, hl, hla⟩, ⟨u, hu, hau⟩⟩ := hbox i
    have h1 := hspan r hrD l hl i
    have h2 := hspan r hrD u hu i
    rw [hFcard] at h1 h2
    rw [Nat.cast_sub hm, Nat.cast_one]
    obtain ⟨h1l, h1u⟩ := abs_le.mp h1
    obtain ⟨h2l, h2u⟩ := abs_le.mp h2
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hrB : project K r ∈ B := by rw [hxC] at hrC; exact hrC.2.1
  have hsame : component 1 B (project K r) = C := by
    rw [hxC]
    exact component_eq_of_mem (by rwa [← hxC])
  refine ⟨C.ncard-1, project K r,
    mem_projectedBox _ _ a' r hpa hbound, hrB, F, ?_, ?_⟩
  · rw [hsame, hFC]
  · rw [hFcard]
    omega

end SFLean.Full.W.RTW082
