module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-!
# Theorem 7.14, Step 3: stability of the four route indicators

Source: `06-surgery.tex`, lines 583–603, at commit `edaf382`.
The four field pairs are the ones in the printed Step 3 table.
The field-change statement is the sole node dependency.
-/

noncomputable section

open Finset
open scoped Classical

namespace SFLean.Surgery

variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]

omit [DecidableEq I] [DecidableEq J] in
/-- The base bad field is contained in its vulnerable field. -/
theorem a9_bad_subset_vuln (D : RowData I J Cell Grp) (a : Grp) (σ : I ≃ J) :
    bad D a σ ⊆ vuln D a σ := by
  intro v hv
  obtain ⟨hvact, hvcount⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hvact, by omega⟩

/-- Every route cell belongs to its distance-one neighborhood. -/
theorem a9_route_cells_subset_neighborhood {G : CellGeom Cell} (hG : GeomLaws G)
    (γ : Route G) : (↑γ.cells.toFinset : Set Cell) ⊆ neighborhood G 1 (some γ) := by
  intro v hv
  refine ⟨v, ?_, ?_⟩
  · simpa using (List.mem_toFinset.mp hv)
  · rw [hG.1 v]
    exact Nat.zero_le 1

/-- A compatible pair of fields witnesses membership in the common route list. -/
theorem a9_route_list_mem_of_fields {G : CellGeom Cell} (RM : RouteMap G Skel)
    (V B₀ B₁ B₂ : Finset Cell) (Γ Γ' : Skel) (γ γ' : Option (Route G))
    (hB₁ : B₁ ⊆ V) (hB₂ : B₂ ⊆ V)
    (hΔ₁ : (↑(symmDiff B₁ B₀) : Set Cell) ⊆ neighborhood G 1 γ')
    (hΔ₂ : (↑(symmDiff B₂ B₀) : Set Cell) ⊆ neighborhood G 1 γ)
    (hroutes : RM.route B₁ Γ = γ ∧ RM.route B₂ Γ' = γ') :
    (γ, γ') ∈ routeList RM V B₀ Γ Γ' := by
  apply mem_image.mpr
  refine ⟨(B₁, B₂), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mem_product.mpr ⟨mem_powerset.mpr hB₁, mem_powerset.mpr hB₂⟩
  · simpa only [hroutes.1, hroutes.2] using And.intro hΔ₁ hΔ₂
  · exact Prod.ext hroutes.1 hroutes.2

/-- Theorem 7.14 (`thm:surgery`), Step 3, with exactly the frozen node interface. -/
theorem node_a9 (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (RM : RouteMap G Skel) : NodeA9Statement G D RM := by
  intro hfields hG R Rc Cch a σ Γ Γ' h5 p q
  obtain ⟨_, hchanges, hΔp, hΔq, hΔconj⟩ := hfields hG a p q σ
  have hbase := a9_bad_subset_vuln D a σ
  have hp : bad D a (ract σ p.perm) ⊆ vuln D a σ :=
    (hchanges _ (by simp)).2.2.2
  have hq : bad D a (ract σ q.perm) ⊆ vuln D a σ :=
    (hchanges _ (by simp)).2.2.2
  have hconj : bad D a (ract σ (conjugate p.perm q.perm)) ⊆ vuln D a σ :=
    (hchanges _ (by simp)).2.2.2
  have hNp : (↑(symmDiff (bad D a (ract σ p.perm)) (bad D a σ)) : Set Cell) ⊆
      neighborhood G 1 (some p.1.toRoute) :=
    hΔp.trans (a9_route_cells_subset_neighborhood hG p.1.toRoute)
  have hNq : (↑(symmDiff (bad D a (ract σ q.perm)) (bad D a σ)) : Set Cell) ⊆
      neighborhood G 1 (some q.1.toRoute) :=
    hΔq.trans (a9_route_cells_subset_neighborhood hG q.1.toRoute)
  have hzero (γ : Option (Route G)) :
      (↑(symmDiff (bad D a σ) (bad D a σ)) : Set Cell) ⊆ neighborhood G 1 γ := by
    simp
  constructor
  · intro hind
    rcases hind with hii | hio | hoi | hoo
    · exact a9_route_list_mem_of_fields RM _ _ _ _ Γ Γ' _ _
        hq hconj hNq hΔconj hii
    · exact a9_route_list_mem_of_fields RM _ _ _ _ Γ Γ' _ _
        hbase hp (hzero _) hNp hio
    · exact a9_route_list_mem_of_fields RM _ _ _ _ Γ Γ' _ _
        hq hbase hNq (hzero _) hoi
    · exact a9_route_list_mem_of_fields RM _ _ _ _ Γ Γ' _ _
        hbase hbase (hzero _) (hzero _) hoo
  · intro hA
    exact ⟨h5.2.1 hA _ _ _ _ hq hconj hNq hΔconj,
      h5.2.1 hA _ _ _ _ hbase hp (hzero _) hNp,
      h5.2.1 hA _ _ _ _ hq hbase hNq (hzero _)⟩

end SFLean.Surgery
