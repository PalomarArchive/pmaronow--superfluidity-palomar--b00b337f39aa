module

public import SFLean.W.RTW074.LiftComponents
public import SFLean.W.RTW074.SelectionSupport

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.W.RTW074
open SFLean.Full.Routes

theorem component_eq_of_isComponent {K : ℕ} {r : ℕ} {B C : Set (Cell K)}
    (hC : isComponent r B C) {x : Cell K} (hx : x ∈ C) : component r B x = C := by
  obtain ⟨a, _, ha⟩ := hC
  exact (component_eq_of_mem (ha ▸ hx)).trans ha.symm

theorem explored_bad_component {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {x : Cell K} (hx : x ∈ explored B P) (hxB : x ∈ B) :
    ∃ C ∈ metComponents B P, x ∈ C := by
  rcases hx with hx | ⟨y, hy, hxy⟩
  · exact ⟨component 1 B x, met_component hx hxB, component_self hxB⟩
  · obtain ⟨C, hC, hyC⟩ := Set.mem_iUnion₂.mp hy
    exact ⟨C, hC, component_neighbor (met_isComponent hC) hyC hxB hxy⟩

theorem explored_lift_component_eq {K : ℕ} (hK : 3 ≤ K)
    {B B' : Set (Cell K)} {P : List (Cell K)}
    (h : metComponents B P = metComponents B' P) {x : Vertex}
    (hx : project K x ∈ explored B P) (hxB : project K x ∈ B) :
    component 1 (project K ⁻¹' B) x = component 1 (project K ⁻¹' B') x := by
  obtain ⟨C, hC, hxC⟩ := explored_bad_component hx hxB
  have hC' : C ∈ metComponents B' P := h ▸ hC
  have hxB' := met_subset hC' hxC
  rw [← lifted_component_restrict hK B hxB, ← lifted_component_restrict hK B' hxB',
    component_eq_of_isComponent (met_isComponent hC) hxC,
    component_eq_of_isComponent (met_isComponent hC') hxC]

theorem atCell_mem {K : ℕ} {W : List (Cell K)} {i : ℕ} (hi : i < W.length) :
    atCell W i ∈ W := by
  simp only [atCell, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem badIndices_congr_explored {K : ℕ} {B B' : Set (Cell K)}
    {P : List (Cell K)} (h : metComponents B P = metComponents B' P)
    {W : List Vertex} (hW : ∀ z ∈ W, project K z ∈ explored B P) :
    badIndices (project K ⁻¹' B) W = badIndices (project K ⁻¹' B') W := by
  unfold badIndices
  apply List.filter_congr
  intro i hi
  exact congrArg (fun p : Prop => decide p) (propext (met_eq_explored_membership h
    (hW _ (atCell_mem (List.mem_range.mp hi)))))

theorem spliceStep_congr_explored {K : ℕ} (hK : 3 ≤ K) {B B' : Set (Cell K)}
    {P : List (Cell K)} (h : metComponents B P = metComponents B' P)
    {W : List Vertex} (hW : ∀ z ∈ W, project K z ∈ explored B P) :
    spliceStep (project K ⁻¹' B) W = spliceStep (project K ⁻¹' B') W := by
  have hi := badIndices_congr_explored h hW
  cases hb : badIndices (project K ⁻¹' B) W with
  | nil => simp only [spliceStep, ← hi, hb]
  | cons k ks =>
    have hk : k ∈ badIndices (project K ⁻¹' B) W := by rw [hb]; exact .head _
    have hk' : k < W.length ∧ project K (atCell W k) ∈ B := by
      simpa only [badIndices, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Set.mem_preimage] using hk
    have hc := explored_lift_component_eq hK h (hW _ (atCell_mem hk'.1)) hk'.2
    simp only [spliceStep, ← hi, hb, hc]

theorem detour_congr_of_explored {K : ℕ} (hK : 3 ≤ K) {B B' : Set (Cell K)}
    {P : List (Cell K)} (h : metComponents B P = metComponents B' P)
    (W : List Vertex)
    (hW : ∀ t ≤ W.length, ∀ z ∈ (spliceStep (project K ⁻¹' B))^[t] W,
      project K z ∈ explored B P) :
    detour (project K ⁻¹' B) W = detour (project K ⁻¹' B') W := by
  have hit : ∀ t ≤ W.length,
      (spliceStep (project K ⁻¹' B))^[t] W = (spliceStep (project K ⁻¹' B'))^[t] W := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have ht' : t ≤ W.length := by omega
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih ht']
      exact spliceStep_congr_explored hK h (hW t ht')
  exact hit W.length le_rfl

theorem project_shell_explored {K : ℕ} (hK : 3 ≤ K) {B : Set (Cell K)}
    {P : List (Cell K)} {C : Set (Cell K)} (hC : C ∈ metComponents B P)
    {D : Set Vertex} (hD : isComponent 1 (project K ⁻¹' C) D)
    {z : Cell K} (hz : z ∈ project K '' shell D) : z ∈ explored B P := by
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨_, y, hy, hxy⟩ := hx
  obtain ⟨a, _, ha⟩ := hD
  have hyC : project K y ∈ C := component_subset 1 (project K ⁻¹' C) a (ha ▸ hy)
  exact Or.inr ⟨project K y, Set.mem_iUnion₂.mpr ⟨C, hC, hyC⟩,
    project_near_one hK hxy.le⟩

theorem winding_explored_of_corrected_support (hs : WindingDetourSupportStatement) :
    ∀ K, 20 ≤ K → ∀ (ω : WindingSeed K) B,
      outputCells (windingRouter K B ω) ⊆ explored B (winding K ω) := by
  intro K hK ω B
  by_cases hp : windingPass K B ω
  · unfold windingRouter
    have hpass := hp
    simp only [windingPass] at hpass
    rw [if_pos hpass]
    intro z hz
    have hzW := selectWinding_support (windingCorrected K B ω) hz
    rcases hs K hK B ω hp z hzW with hn | ⟨C, hC, D, hD, hzD⟩
    · exact Or.inl hn
    · exact project_shell_explored (by omega) hC hD hzD
  · exact windingRouter_support_of_reject hp

theorem componentDependence_of_iterate_support
    (hs : ∀ K, 20 ≤ K → ∀ B (ω : WindingSeed K), windingPass K B ω →
      ∀ t ≤ (windingLift K ω).length,
        ∀ z ∈ (spliceStep (project K ⁻¹' B))^[t] (windingLift K ω),
          project K z ∈ explored B (winding K ω)) :
    WindingComponentDependenceStatement := by
  intro K hK ω
  constructor
  · intro B B' he
    by_cases hp : windingPass K B ω
    · have hp' := (windingPass_eq he).mp hp
      have hd := detour_congr_of_explored (by omega : 3 ≤ K) he (windingLift K ω)
        (hs K hK B ω hp)
      have hc : windingCorrected K B ω = windingCorrected K B' ω :=
        congrArg (fun W => W.dropLast.map (project K)) hd
      unfold windingRouter
      simp only [windingPass] at hp hp'
      rw [if_pos hp, if_pos hp', hc]
    · exact windingRouter_eq_of_reject he hp
  · intro B
    by_cases hp : windingPass K B ω
    · unfold windingRouter
      have hp' := hp
      simp only [windingPass] at hp'
      rw [if_pos hp']
      intro z hz
      have hz' := selectWinding_support (windingCorrected K B ω) hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz'
      exact hs K hK B ω hp (windingLift K ω).length le_rfl x
        (List.mem_of_mem_dropLast hx)
    · exact windingRouter_support_of_reject hp

end SFLean.Full.W.RTW074
