module

public import SFLean.W.RTW082.TraceCounting
public import SFLean.W.RTW082.DonorCells
public import OAI.Analysis.HardSphere.Geometry.DiscreteTorus

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

theorem coord_injective (K : ℕ) : Function.Injective (Cell.coord (K := K)) := by
  rintro ⟨x⟩ ⟨y⟩ h
  cases h
  rfl

theorem lattice_range_to_donor (x y : Vertex) (h : rangeAdj 1 x y) :
    OAI.HardSphere.Lattice.rangeStep 1 (integerCoords x) (integerCoords y) := by
  refine ⟨fun heq => h.1 (integerCoords_injective heq), ?_⟩
  intro i
  have hn : (x.coord i-y.coord i).natAbs ≤ 1 :=
    (Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)).trans h.2
  have hh : ((x.coord i-y.coord i).natAbs : ℤ) ≤ 1 := by exact_mod_cast hn
  change |(integerCoords x) i-(integerCoords y) i| ≤ (1:ℤ)
  have heq : (x.coord i-y.coord i).natAbs = Int.natAbs ((integerCoords x) i-(integerCoords y) i) := rfl
  rw [heq, Int.natCast_natAbs] at hh
  exact hh

theorem torus_range_to_donor {K : ℕ} (x y : Cell K) (h : rangeAdj 1 x y) :
    OAI.HardSphere.Lattice.torusRangeStep K 1 x.coord y.coord := by
  have hadj := dist_one_localAdj x y h.2
  have hc : ∀ i, ∃ d : ℤ, |d| ≤ 1 ∧ y.coord i = x.coord i+(d:ZMod K) := by
    intro i
    rcases hadj i with hi | hi | hi
    · refine ⟨-1, by norm_num, ?_⟩
      simpa only [Int.cast_neg, Int.cast_one, sub_eq_add_neg] using hi
    · exact ⟨0, by norm_num, by simpa using hi⟩
    · exact ⟨1, by norm_num, by simpa using hi⟩
  choose d hd he using hc
  exact ⟨fun hxy => h.1 (coord_injective K hxy), d, hd, he⟩

theorem reach_subtype {α : Type*} {R : α → α → Prop} {C : Set α} {x y : α}
    (h : Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ R a b) x y)
    (hx : x ∈ C) (hy : y ∈ C) :
    Relation.ReflTransGen (fun a b : C => R a.val b.val) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => exact .refl
  | @tail a b hxa hab ih => exact (ih hab.1).tail hab.2.2

theorem small_lift_span (K : ℕ) (hK : 2 < K) (C : Finset (Cell K))
    (hC : connected 1 (C : Set (Cell K))) (hsmall : C.card < K)
    (D : Set Vertex) (hD : isComponent 1 (project K ⁻¹' (C : Set (Cell K))) D) :
    D.Finite ∧ ∀ u ∈ D, ∀ v ∈ D, ∀ i,
      |intCoord u i-intCoord v i| ≤ (C.card:ℤ)-1 := by
  let : NeZero K := ⟨by omega⟩
  let S := C.image Cell.coord
  have hScard : S.card = C.card := Finset.card_image_of_injective _ (coord_injective K)
  have hmemS {z : Cell K} (hz : z ∈ C) : z.coord ∈ S :=
    Finset.mem_image.mpr ⟨z, hz, rfl⟩
  obtain ⟨f, hf, hedge⟩ := OAI.HardSphere.Lattice.small_set_lift S 1 (by simpa [hScard] using hsmall)
  obtain ⟨a, ha, rfl⟩ := hD
  have hlift (u : Vertex) (hu : u ∈ component 1 (project K ⁻¹' (C : Set (Cell K))) a) :
      integerCoords u ∈ OAI.HardSphere.Lattice.periodicLift K 1 S (integerCoords a) := by
    refine ⟨hmemS hu.2.1, ?_⟩
    induction hu.2.2 with
    | refl => exact .refl
    | @tail z w haz hzw ih =>
      exact (ih ⟨ha, hzw.1, haz⟩).tail ⟨hmemS hzw.1, hmemS hzw.2.1, lattice_range_to_donor z w hzw.2.2⟩
  have hoff (u : Vertex) (hu : u ∈ component 1 (project K ⁻¹' (C : Set (Cell K))) a) :=
    OAI.HardSphere.Lattice.lift_offset_reach (by simpa using hK) S f hf hedge (hlift u hu)
  have hprojection (u : Vertex) :
      OAI.HardSphere.Lattice.torusProjection K (integerCoords u) = (project K u).coord := rfl
  have hfin : (component 1 (project K ⁻¹' (C : Set (Cell K))) a).Finite := by
    apply (S.finite_toSet.image (fun z => ofInt
      (f z+(integerCoords a-f (OAI.HardSphere.Lattice.torusProjection K (integerCoords a)))))).subset
    intro u hu
    refine ⟨(project K u).coord, hmemS hu.2.1, ?_⟩
    apply integerCoords_injective
    funext i
    have hh := congrFun (hoff u hu) i
    simp only [Pi.sub_apply, hprojection] at hh
    change f ((project K u).coord) i+((integerCoords a) i-f ((project K a).coord) i) = (integerCoords u) i
    omega
  let G : SimpleGraph C :=
    { Adj := fun u v => rangeAdj 1 u.val v.val
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [cell_dist_symm]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hG : G.Preconnected := by
    intro u v
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact reach_subtype (hC.2 u.val u.property v.val v.property).2.2 u.property v.property
  have hspan (u v : C) (i : Fin 3) :
      |f u.val.coord i-f v.val.coord i| ≤ (C.card:ℤ)-1 := by
    have hh := OAI.HardSphere.Lattice.connected_coordinate_span G hG
      (fun z : C => f z.val.coord) 1
      (fun z hz h => (hedge _ (hmemS z.property) _ (hmemS hz.property)
        (torus_range_to_donor z.val hz.val h)).2) u v i
    simpa using hh
  refine ⟨hfin, ?_⟩
  intro u hu v hv i
  have hcu := hu.2.1
  have hcv := hv.2.1
  have hh := hspan ⟨project K u, hcu⟩ ⟨project K v, hcv⟩ i
  have heq : intCoord u i-intCoord v i = f ((project K u).coord) i-f ((project K v).coord) i := by
    have h1 := congrFun (hoff u hu) i
    have h2 := congrFun (hoff v hv) i
    simp only [Pi.sub_apply, hprojection] at h1 h2
    change (integerCoords u) i-(integerCoords v) i = _
    omega
  rwa [heq]

end SFLean.Full.W.RTW082
