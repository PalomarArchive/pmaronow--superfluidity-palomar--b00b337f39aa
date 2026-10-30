module

public import SFLean.W.RTW070.Geometry
public import SFLean.Full.Routes.Splits

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW070
open SFLean.Full.Routes

def periodEnd (K : ℕ) (a : Vertex) : Vertex :=
  ofInt fun i => intCoord a i + if i = 0 then (K : ℤ) else 0

theorem project_periodEnd (K : ℕ) (a : Vertex) :
    project K (periodEnd K a) = project K a := by
  apply congrArg Cell.mk
  funext i
  change ((intCoord a i + if i = 0 then (K : ℤ) else 0 : ℤ) : ZMod K) =
    (intCoord a i : ZMod K)
  by_cases hi : i = 0 <;> simp [hi, Int.cast_add, Int.cast_natCast]

theorem periodEnd_ne {K : ℕ} (hK : 0 < K) (a : Vertex) : a ≠ periodEnd K a := by
  intro h
  have he := congrArg (fun z => intCoord z 0) h
  simp [periodEnd, intCoord, ofInt] at he
  omega

theorem head_mem_dropLast {W : List Vertex} {a b : Vertex}
    (ha : W.head? = some a) (hb : W.getLast? = some b) (hab : a ≠ b) : a ∈ W.dropLast := by
  have hlen : 1 < W.length := by
    cases W with
    | nil => simp at ha
    | cons x W =>
      cases W with
      | nil =>
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at ha hb
        exact False.elim (hab (ha.symm.trans hb))
      | cons y L => simp
  apply List.mem_of_mem_head?
  rw [List.head?_dropLast, ite_eq_left hlen]
  exact ha

theorem project_mem_dropLast {K : ℕ} {W : List Vertex} {a b z : Vertex}
    (ha : W.head? = some a) (hb : W.getLast? = some b) (hab : a ≠ b)
    (hp : project K b = project K a) (hz : z ∈ W) :
    project K z ∈ W.dropLast.map (project K) := by
  rw [← List.dropLast_append_getLast? b hb] at hz
  rcases List.mem_append.mp hz with hz | hz
  · exact List.mem_map.mpr ⟨z, hz, rfl⟩
  · have hzb : z = b := List.mem_singleton.mp hz
    subst z
    exact List.mem_map.mpr ⟨a, head_mem_dropLast ha hb hab, hp.symm⟩

theorem met_component_of_bad {K : ℕ} {B : Set (Cell K)} {P : List (Cell K)}
    {z : Cell K} (hzP : z ∈ P) (hzB : z ∈ B) :
    component 1 B z ∈ metComponents B P := by
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hzP, by simpa using hzB⟩, rfl⟩

theorem windingDetourTermination_of_finite_lifts
    (hshell : ShellPathStatement)
    (hfinite : ∀ K (F : Finset (Cell K)), 3 ≤ K → F.card < K →
      connected 1 (F : Set (Cell K)) → ∀ a : Vertex, project K a ∈ F →
      (component 1 (project K ⁻¹' (F : Set (Cell K))) a).Finite)
    (hfield : LiftFieldComponentStatement) (hends : WindingLiftEndpointsStatement) :
    WindingDetourTerminationStatement := by
  intro K hK B ω hpass
  let a := windingBase K ω 0
  let b := periodEnd K a
  obtain ⟨hwalk, hhead, hlast⟩ := hends K hK ω
  change (windingLift K ω).head? = some a at hhead
  change (windingLift K ω).getLast? = some b at hlast
  apply detour_correct hshell _ _ hwalk hhead hlast
  intro z hz hzB
  have hpz : project K z ∈ winding K ω :=
    project_mem_dropLast hhead hlast (periodEnd_ne (by omega) a)
      (project_periodEnd K a) hz
  let C := component 1 B (project K z)
  have hmet : C ∈ metComponents B (winding K ω) := met_component_of_bad hpz hzB
  obtain ⟨hfin, hsize⟩ := hpass.1 C hmet
  let F := hfin.toFinset
  have he : (F : Set (Cell K)) = C := hfin.coe_toFinset
  have hcard : F.card < K := by
    rw [← Set.ncard_eq_toFinset_card C hfin]
    exact lt_of_lt_of_le hsize (Nat.div_le_self K 20)
  have hconn : connected 1 (F : Set (Cell K)) := by
    rw [he]
    exact component_connected hzB
  have hzC : project K z ∈ C := component_self hzB
  have hzF : project K z ∈ F := by change project K z ∈ (F : Set (Cell K)); rwa [he]
  have hsm := hfinite K F (by omega) hcard hconn z hzF
  simp only [he] at hsm
  let D := component 1 (project K ⁻¹' C) z
  have hDC : isComponent 1 (project K ⁻¹' C) D := ⟨z, hzC, rfl⟩
  have hCF : isComponent 1 B (F : Set (Cell K)) := ⟨project K z, hzB, he⟩
  have hDF : isComponent 1 (project K ⁻¹' (F : Set (Cell K))) D := by rwa [he]
  obtain ⟨w, hw, hwD⟩ := hfield K B F (by omega) hcard hCF D hDF
  have hzD : z ∈ D := component_self hzC
  have hzFull : z ∈ component 1 (project K ⁻¹' B) w := by rwa [← hwD]
  have hfull : component 1 (project K ⁻¹' B) z = D :=
    (component_eq_of_mem hzFull).trans hwD.symm
  have hnotfill := hpass.2 C hmet D hDC
  have haext : a ∈ exterior D := by
    have hnf : a ∉ fill D := fun haD => hnotfill ⟨a, haD, rfl⟩
    simpa only [fill, Set.mem_compl_iff, not_not] using hnf
  have hbext : b ∈ exterior D := by
    have hnf : b ∉ fill D := fun hbD => hnotfill ⟨b, hbD, project_periodEnd K a⟩
    simpa only [fill, Set.mem_compl_iff, not_not] using hnf
  rw [hfull]
  exact ⟨hsm, haext, hbext⟩

theorem windingDetourTermination_of_geometry
    (hshell : ShellPathStatement) (hsmall : SmallLiftStatement)
    (hfield : LiftFieldComponentStatement) (hends : WindingLiftEndpointsStatement) :
    WindingDetourTerminationStatement := by
  apply windingDetourTermination_of_finite_lifts hshell _ hfield hends
  intro K F hK hcard hconn a ha
  exact (hsmall K 1 F (by omega) (by omega) (by simpa using hcard) hconn a ha).1

end SFLean.Full.W.RTW070
