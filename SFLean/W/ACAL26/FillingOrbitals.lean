module

public import SFLean.W.ACAL26.Assembly
public import SFLean.W.ACAL26.TorusCells
public import SFLean.W.ACAL26.ContainerCells

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.ACAL26
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

lemma uniform_cell_orbitals : ∃ C : ℝ, 0 < C ∧
    ∀ g, geometryValid g → ∀ v : Site, interiorSites g {v} →
    ∃ w : Orbital, orbitalValid g w ∧
      tsupport w.value ⊆ centralRegion g {v} (1/8) ∧ w.bound ≤ C ∧ w.cost ≤ C := by
  obtain ⟨Bt, Et, hBt, hEt, ht⟩ := torus_cell_orbitals
  obtain ⟨Bc, Ec, hBc, hEc, hc⟩ := container_cell_orbitals
  let C := Bt + Et + Bc + Ec
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro g hg v hv
  cases g with
  | torus L =>
    have hL : 100 ≤ L.val := by
      obtain ⟨K, hK, hk⟩ := hg.1
      rw [hk]
      exact_mod_cast hK
    obtain ⟨w, hw, hs, hb, he⟩ := ht L hL v
    exact ⟨w, hw, hs, hb.trans (by dsimp [C]; linarith), he.trans (by dsimp [C]; linarith)⟩
  | container U =>
    obtain ⟨w, hw, hs, hb, he⟩ := hc U v hv
    exact ⟨w, hw, hs, hb.trans (by dsimp [C]; linarith), he.trans (by dsimp [C]; linarith)⟩

theorem FillingOrbitalsStatement_holds : SFLean.Full.Contrib.ACAL.FillingOrbitalsStatement := by
  classical
  obtain ⟨C, hC, hcells⟩ := uniform_cell_orbitals
  refine ⟨C, hC, ?_⟩
  intro g hg A hA hInt
  have hcell : ∀ v : Site, ∃ w : Orbital, v ∈ A →
      orbitalValid g w ∧ tsupport w.value ⊆ centralRegion g {v} (1/8) ∧
        w.bound ≤ C ∧ w.cost ≤ C := by
    intro v
    by_cases hv : v ∈ A
    · have hs : interiorSites g {v} := by
        constructor
        · intro u hu
          have huv : u = v := Finset.mem_singleton.mp hu
          subst u
          exact hInt.1 v hv
        · cases g with
          | torus L => trivial
          | container U =>
            intro u hu x hx
            have huv : u = v := Finset.mem_singleton.mp hu
            subst u
            exact hInt.2 v hv x hx
      obtain ⟨w, hw⟩ := hcells g hg v hs
      exact ⟨w, fun _ => hw⟩
    · exact ⟨⟨fun _ => 0, 0, 0⟩, fun hn => (hv hn).elim⟩
  choose w hw using hcell
  exact filling_orbital_of_cells g hg A hA hInt C C hC.le w
    (fun v hv => (hw v hv).1) (fun v hv => (hw v hv).2.1)
    (fun v hv => (hw v hv).2.2.1) (fun v hv => (hw v hv).2.2.2)

end SFLean.Full.W.ACAL26
