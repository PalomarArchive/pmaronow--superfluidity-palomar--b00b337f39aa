module

public import SFLean.Full.Magnetic.ContainerNodes

@[expose] public section

/-! Physical domains must occupy a single canonical cell before chart transport. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Fix2.MAG
open SFLean.Full.Defs SFLean.Full.Magnetic

def translatedStart {N : ℕ} (offset : R3) (X : Paths.Start N) : Paths.Start N :=
  fun i => X i + offset

def physicalProjection (g : Gas) (M : Length) (offset : R3) :
    Paths.Start g.N → Paths.Configuration g.N M :=
  fun X => Paths.projectConfiguration g.N M (translatedStart offset X)

def ContainerCellEmbedding (g : Gas) (M : Length) (offset : R3) : Prop :=
  closure (translatedStart offset ''
    Paths.containerAllowed g.N g.L g.exclusion g.shape) ⊆ interiorCube g.N M

theorem representative_project_of_interior {N : ℕ} {M : Length} {X : Paths.Start N}
    (hX : X ∈ interiorCube N M) :
    Paths.representative N M (Paths.projectConfiguration N M X) = X := by
  let : Fact (0 < M.val) := ⟨M.property⟩
  funext i
  apply PiLp.ext
  intro c
  exact AddCircle.equivIco_coe_of_mem (by
    simpa only [zero_add] using (Ioo_subset_Ico_self (hX i c)))

theorem embedded_representative (g : Gas) (M : Length) (offset : R3)
    (he : ContainerCellEmbedding g M offset) (X : Paths.Start g.N)
    (hX : X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape) :
    Paths.representative g.N M (physicalProjection g M offset X) =
      translatedStart offset X :=
  representative_project_of_interior (he (subset_closure ⟨X, hX, rfl⟩))

theorem physicalProjection_injective (g : Gas) (M : Length) (offset : R3)
    (he : ContainerCellEmbedding g M offset) :
    Set.InjOn (physicalProjection g M offset)
      (Paths.containerAllowed g.N g.L g.exclusion g.shape) := by
  intro X hX Y hY h
  have ht : translatedStart offset X = translatedStart offset Y := by
    rw [← embedded_representative g M offset he X hX,
      ← embedded_representative g M offset he Y hY, h]
  funext i
  exact add_right_cancel (congrFun ht i)

theorem continuous_physicalProjection (g : Gas) (M : Length) (offset : R3) :
    Continuous (physicalProjection g M offset) := by
  unfold physicalProjection Paths.projectConfiguration Paths.project translatedStart
  fun_prop

theorem physicalProjection_mem (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (X : Paths.Start g.N)
    (hX : X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape) :
    physicalProjection g M offset X ∈
      (embeddedProblem g M offset center field mode b R).domain :=
  ⟨translatedStart offset X, ⟨X, hX, rfl⟩, rfl⟩

theorem containerAllowed_permute (g : Gas) (σ : Equiv.Perm (Fin g.N))
    (X : Paths.Start g.N)
    (hX : X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape) :
    (fun i => X (σ i)) ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape := by
  refine ⟨fun i => hX.1 (σ i), ?_⟩
  intro i j hij
  exact hX.2 (σ i) (σ j) (fun h => hij (σ.injective h))

theorem not_embedding_of_upper_coordinate (g : Gas) (M : Length) (offset : R3)
    (X : Paths.Start g.N)
    (hX : X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape)
    (i : Fin g.N) (c : Fin 3) (h : M.val ≤ (X i + offset) c) :
    ¬ ContainerCellEmbedding g M offset := by
  intro he
  exact (not_lt_of_ge h) ((he (subset_closure ⟨X, hX, rfl⟩)) i c).2

end SFLean.Full.Fix2.MAG
