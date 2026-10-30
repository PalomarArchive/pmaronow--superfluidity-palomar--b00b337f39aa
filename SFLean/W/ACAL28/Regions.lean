module

public import SFLean.W.ACAL28.Blocks
public import SFLean.W.THW079.Support

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL28
open Thermal.Energy Thermal.Spatial

theorem coordinateDistance_continuous (g : Geometry) (y : Point) (c : Fin 3) :
    Continuous (fun x : Point => coordinateDistance g x y c) := by
  cases g <;> dsimp only [coordinateDistance] <;> fun_prop

def closedCentral (g : Geometry) (A : Finset Site) (a : ℝ) : Set Point :=
  {x | ∃ v ∈ A, ∀ c, coordinateDistance g x (sitePoint v) c ≤ a}

theorem closedCentral_isClosed (g : Geometry) (A : Finset Site) (a : ℝ) :
    IsClosed (closedCentral g A a) := by
  have heq : closedCentral g A a = ⋃ v ∈ A,
      ⋂ c : Fin 3, {x : Point | coordinateDistance g x (sitePoint v) c ≤ a} := by
    ext x
    simp [closedCentral]
  rw [heq]
  apply isClosed_biUnion_finset
  intro v _
  exact isClosed_iInter fun c => isClosed_le (coordinateDistance_continuous g _ c) continuous_const

theorem centralRegion_isOpen (g : Geometry) (A : Finset Site) (a : ℝ) :
    IsOpen (centralRegion g A a) := by
  have heq : centralRegion g A a = ⋃ v ∈ A,
      ⋂ c : Fin 3, {x : Point | coordinateDistance g x (sitePoint v) c < a} := by
    ext x
    simp [centralRegion]
  rw [heq]
  exact isOpen_iUnion fun v => isOpen_iUnion fun _ =>
    isOpen_iInter_of_finite fun c =>
      isOpen_lt (coordinateDistance_continuous g _ c) continuous_const

theorem centralRegion_subset_closedCentral (g : Geometry) (A : Finset Site) (a : ℝ) :
    centralRegion g A a ⊆ closedCentral g A a := by
  rintro x ⟨v, hv, hx⟩
  exact ⟨v, hv, fun c => (hx c).le⟩

theorem closedCentral_subset_centralRegion (g : Geometry) (A : Finset Site)
    {a b : ℝ} (hab : a < b) : closedCentral g A a ⊆ centralRegion g A b := by
  rintro x ⟨v, hv, hx⟩
  exact ⟨v, hv, fun c => (hx c).trans_lt hab⟩

theorem filling_regions_disjoint (g : Geometry) (A : Finset Site) :
    Disjoint (centralRegion g A (1/4))ᶜ (closedCentral g A (1/8)) := by
  apply Set.disjoint_left.mpr
  intro x hout hin
  exact hout (closedCentral_subset_centralRegion g A (by norm_num : (1:ℝ)/8 < 1/4) hin)

end SFLean.Full.W.ACAL28
