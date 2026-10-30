module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-! Route and changed-row facts for Lemma 7.12. -/
noncomputable section
open Finset
open scoped Classical
namespace SFLean.Surgery.A6
variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {a : Grp}
variable {γ γ' : Route G}

theorem rows_nodup (ℓ : Labeling D γ a) : ℓ.rows.Nodup := by
  rw [Labeling.rows, List.nodup_ofFn]
  intro k k' h
  have h' : (ℓ k).1 = (ℓ k').1 := h
  have heq : γ.cells[k] = γ.cells[k'] := by
    rw [← (ℓ k).2.1, ← (ℓ k').2.1, h']
  exact Fin.ext ((List.Nodup.getElem_inj_iff γ.nodup).1 heq)

theorem mem_selected (ℓ : Labeling D γ a) (i : I) :
    i ∈ ℓ.selected ↔ ∃ k, (ℓ k).1 = i := by
  simp [Labeling.selected, Labeling.rows, List.mem_ofFn]

theorem label_mem (ℓ : Labeling D γ a) (k : Fin γ.cells.length) :
    (ℓ k).1 ∈ ℓ.selected := (mem_selected ℓ _).2 ⟨k, rfl⟩

theorem anchor_injective (ℓ : Labeling D γ a) : Set.InjOn D.anch ℓ.selected := by
  intro i hi j hj hij
  obtain ⟨k, rfl⟩ := (mem_selected ℓ i).1 hi
  obtain ⟨k', rfl⟩ := (mem_selected ℓ j).1 hj
  have heq : γ.cells[k] = γ.cells[k'] := by
    rw [← (ℓ k).2.1, ← (ℓ k').2.1]
    exact hij
  have hk : k = k' := Fin.ext ((List.Nodup.getElem_inj_iff γ.nodup).1 heq)
  rw [hk]

theorem perm_apply (ℓ : Labeling D γ a) (k : Fin γ.cells.length) :
    ℓ.perm (ℓ k).1 =
      (ℓ ⟨(k.val + 1) % γ.cells.length, Nat.mod_lt _ (Fin.pos k)⟩).1 := by
  have h := List.formPerm_apply_getElem ℓ.rows (rows_nodup ℓ) k
    (by simp [Labeling.rows])
  simpa [Labeling.perm, Labeling.rows] using h

theorem perm_fixed (ℓ : Labeling D γ a) {i : I} (hi : i ∉ ℓ.selected) :
    ℓ.perm i = i := by
  apply List.formPerm_apply_of_notMem
  simpa [Labeling.selected] using hi

theorem perm_predecessor (ℓ : Labeling D γ a) (k : Fin γ.cells.length) :
    ℓ.perm⁻¹ (ℓ k).1 = (ℓ (predecessor γ k)).1 := by
  change ℓ.perm.symm (ℓ k).1 = _
  apply (Equiv.symm_apply_eq ℓ.perm).2
  rw [perm_apply]
  have hk : (⟨((predecessor γ k).val + 1) % γ.cells.length,
      Nat.mod_lt _ (Fin.pos k)⟩ : Fin γ.cells.length) = k := by
    apply Fin.ext
    dsimp [predecessor]
    have hn : 0 < γ.cells.length := Fin.pos k
    by_cases hz : k.val = 0
    · simp only [hz, zero_add]
      rw [Nat.mod_eq_of_lt (show γ.cells.length - 1 < γ.cells.length by omega),
        Nat.sub_add_cancel (show 1 ≤ γ.cells.length by omega), Nat.mod_self]
    · have he : k.val + γ.cells.length - 1 = γ.cells.length + (k.val - 1) := by omega
      rw [he]
      have hin : (γ.cells.length + (k.val - 1)) % γ.cells.length = k.val - 1 := by
        simp only [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hin, Nat.sub_add_cancel (show 1 ≤ k.val by omega), Nat.mod_eq_of_lt k.isLt]
  rw [hk]

theorem shared_card (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) :
    (sharedCells D ℓ ℓ').card = (ℓ.selected ∩ ℓ'.selected).card := by
  apply card_image_of_injOn
  exact (anchor_injective ℓ).mono (by intro i hi; exact (mem_inter.1 hi).1)

theorem shared_of_mem (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a)
    {i : I} (hi : i ∈ ℓ.selected) (hi' : i ∈ ℓ'.selected) :
    D.anch i ∈ sharedCells D ℓ ℓ' := mem_image.2 ⟨i, mem_inter.2 ⟨hi, hi'⟩, rfl⟩

theorem exists_active (γ : Route G) (h : ∀ v ∈ γ.cells, v ∈ D.Λact) :
    ∃ γ₀ : ActiveRoute G D, γ₀.toRoute = γ := by
  let l : List {v : Cell // v ∈ D.Λact} :=
    γ.cells.attach.map fun v => ⟨v.1, h v.1 v.2⟩
  have hl : l.map Subtype.val = γ.cells := by simp [l, List.map_map]
  have hn : l.Nodup := List.Nodup.of_map Subtype.val (by rw [hl]; exact γ.nodup)
  have hr : IsRouteCells G (l.map Subtype.val) := by
    rw [hl]
    exact ⟨γ.nodup, γ.three_le, γ.adj⟩
  refine ⟨⟨⟨l, hn⟩, hr⟩, ?_⟩
  cases γ
  simp_all [ActiveRoute.toRoute]

theorem accepted_counts (RM : RouteMap G Skel) (h5 : H5a D RM)
    (τ : I ≃ J) (Γ : Skel) (h : RM.route (bad D a τ) Γ = some γ) :
    ∀ v ∈ γ.cells, v ∈ D.Λact ∧ D.mstar ≤ count D a τ v := by
  intro v hv
  have hh := h5 (bad D a τ) (by intro w hw; exact (mem_filter.1 hw).1) Γ γ h v hv
  refine ⟨hh.1, ?_⟩
  by_contra hc
  exact hh.2 (mem_filter.2 ⟨hh.1, by omega⟩)

theorem field_counts (hF : LemSurgeryFieldsStatement G D) (hG : GeomLaws G)
    (hγ : ∀ v ∈ γ.cells, v ∈ D.Λact) (hγ' : ∀ v ∈ γ'.cells, v ∈ D.Λact)
    (ℓ : Labeling D γ a) (ℓ' : Labeling D γ' a) (σ : I ≃ J) :
    (conjugate ℓ.perm ℓ'.perm).support = ℓ.selected.image ℓ'.perm ∧
    ∀ τ ∈ ({ract σ ℓ.perm, ract σ ℓ'.perm,
        ract σ (conjugate ℓ.perm ℓ'.perm)} : Finset (I ≃ J)),
      (∀ v, #{i | D.anch i = v ∧ τ i ≠ σ i} ≤ 2) ∧
      (∀ i, τ i ≠ σ i → D.grp i = a) ∧
      (∀ v, |(count D a τ v : ℤ) - (count D a σ v : ℤ)| ≤ 2) ∧
      bad D a τ ⊆ vuln D a σ := by
  obtain ⟨γ₀, h₀⟩ := exists_active γ hγ
  obtain ⟨γ₁, h₁⟩ := exists_active γ' hγ'
  subst γ
  subst γ'
  exact ⟨(hF hG a ⟨γ₀, ℓ⟩ ⟨γ₁, ℓ'⟩ σ).1,
    (hF hG a ⟨γ₀, ℓ⟩ ⟨γ₁, ℓ'⟩ σ).2.1⟩

end SFLean.Surgery.A6
