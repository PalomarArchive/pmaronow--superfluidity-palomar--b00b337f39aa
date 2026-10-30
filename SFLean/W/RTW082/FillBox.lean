module

public import SFLean.Full.Routes.RoutingData
public import SFLean.W.RTW082.DonorCells
public import OAI.Analysis.HardSphere.Geometry.StarOffsets

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes


theorem nearestStep_face (x y : donorVertex)
    (h : OAI.HardSphere.Lattice.nearestStep x y) : face (ofInt x) (ofInt y) := by
  obtain ⟨i, hi, hrest⟩ := h
  refine ⟨i, ?_, hrest⟩
  change (x i-y i).natAbs = 1
  exact_mod_cast (show ((x i-y i).natAbs : ℤ) = 1 by rwa [Int.natCast_natAbs])

theorem fill_subset_box (D : Set Vertex) (hD : D.Finite) : fill D ⊆ coordinateBox D := by
  let E : Finset donorVertex := hD.toFinset.image integerCoords
  have hmem (y : donorVertex) : y ∈ E ↔ ofInt y ∈ D := by
    change y ∈ hD.toFinset.image integerCoords ↔ ofInt y ∈ D
    rw [Finset.mem_image]
    simp only [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨ofInt y, hy, rfl⟩
  have hreach {x y : donorVertex} (hx : x ∉ E)
      (hxy : OAI.HardSphere.Lattice.avoidingReach E x y) :
      nnReach Dᶜ (ofInt x) (ofInt y) := by
    refine ⟨by simpa only [Set.mem_compl_iff, ← hmem] using hx, ?_, ?_⟩
    · have hy : y ∉ E := by
        induction hxy with
        | refl => exact hx
        | tail _ hab _ => exact hab.2.1
      simpa only [Set.mem_compl_iff, ← hmem] using hy
    · induction hxy with
      | refl => exact .refl
      | @tail a b hab hstep ih =>
        exact ih.tail ⟨by simpa only [Set.mem_compl_iff, ← hmem] using hstep.1,
          by simpa only [Set.mem_compl_iff, ← hmem] using hstep.2.1,
          nearestStep_face a b hstep.2.2⟩
  intro x hx
  have hfill : integerCoords x ∈ OAI.HardSphere.Lattice.fill E := by
    intro hext
    apply hx
    refine ⟨fun hxD => hext.1 ((hmem (integerCoords x)).mpr hxD), ?_⟩
    have himage := hext.2.image ofInt_injective.injOn
    apply himage.mono
    rintro z ⟨y, hy, rfl⟩
    simpa using hreach hext.1 hy
  have hbox := OAI.HardSphere.Lattice.fill_subset_coordinateBox E hfill
  intro i
  obtain ⟨⟨u, hu, hul⟩, ⟨v, hv, hlv⟩⟩ := hbox i
  exact ⟨⟨ofInt u, (hmem u).mp hu, hul⟩, ⟨ofInt v, (hmem v).mp hv, hlv⟩⟩

end SFLean.Full.W.RTW082
