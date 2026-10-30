module

public import SFLean.Full.Fix2.THM1.Close
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2TA002
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

def siteBox (x : Point) : Finset Site :=
  Finset.Icc (fun c => ⌊x c⌋ - 6) (fun c => ⌊x c⌋ + 6)

theorem siteBox_card (x : Point) : (siteBox x).card = 13^3 := by
  unfold siteBox
  rw [Pi.card_Icc]
  have hc (c : Fin 3) :
      (Finset.Icc (⌊x c⌋-6) (⌊x c⌋+6)).card = 13 := by
    rw [Int.card_Icc]
    omega
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem mem_siteBox (x : Point) (v : Site)
    (h : ∀ c, |(v c : ℝ) - x c| ≤ 5) : v ∈ siteBox x := by
  apply Finset.mem_Icc.mpr
  have hc (c : Fin 3) : ⌊x c⌋ - 6 ≤ v c ∧ v c ≤ ⌊x c⌋ + 6 := by
    have hl := Int.floor_le (x c)
    have hu := Int.lt_floor_add_one (x c)
    obtain ⟨h₁, h₂⟩ := abs_le.mp (h c)
    constructor <;> (apply (Int.cast_le (R := ℝ)).mp; push_cast; linarith)
  exact ⟨fun c => (hc c).1, fun c => (hc c).2⟩

theorem container_coordinate_bound (U : Set Point) (x : Point) (v : Site)
    (h : distance (.container U) x (sitePoint v) ≤ 5) :
    ∀ c, |(v c : ℝ) - x c| ≤ 5 := by
  intro c
  have hc : (x c - (v c : ℝ))^2 ≤ ∑ k : Fin 3, (x k - (v k : ℝ))^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (x k - (v k : ℝ))) (Finset.mem_univ c)
  calc
    _ = Real.sqrt ((x c - (v c : ℝ))^2) := by rw [Real.sqrt_sq_eq_abs, abs_sub_comm]
    _ ≤ distance (.container U) x (sitePoint v) := Real.sqrt_le_sqrt hc
    _ ≤ 5 := h

def liftedSite (L : OAI.HardSphere.Length) (K : ℕ) (x : Point) (v : Site) : Site :=
  fun c => v c - round (L.val⁻¹*((v c : ℝ)-x c))*(K : ℤ)

theorem liftedSite_mem (L : OAI.HardSphere.Length) (K : ℕ) (hK : L.val = K)
    (x : Point) (v : Site) (h : distance (.torus L) x (sitePoint v) ≤ 5) :
    liftedSite L K x v ∈ siteBox x := by
  apply mem_siteBox
  intro c
  have hd := (OAI.HardSphere.CellOrbital.dist_coord_le_torusDistance L
    (fun c => ((x c : ℝ) : AddCircle L.val))
    (fun c => ((v c : ℝ) : AddCircle L.val)) c).trans h
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at hd
  convert hd using 1
  dsimp [liftedSite]
  push_cast
  rw [hK]
  ring_nf

theorem liftedSite_injective (L : OAI.HardSphere.Length) (K : ℕ) (hK : L.val = K)
    (x : Point) (A : Finset Site) (hA : sitesValid (.torus L) A) :
    Set.InjOn (liftedSite L K x) (A : Set Site) := by
  intro v hv w hw heq
  ext c
  have hvc := hA v hv c
  have hwc := hA w hw c
  have hvK : v c < (K : ℤ) := by exact_mod_cast (hK ▸ hvc.2)
  have hwK : w c < (K : ℤ) := by exact_mod_cast (hK ▸ hwc.2)
  have hh := congrArg (fun z : Site => z c % (K : ℤ)) heq
  simpa [liftedSite, Int.sub_emod,
    Int.emod_eq_of_lt hvc.1 hvK, Int.emod_eq_of_lt hwc.1 hwK] using hh

theorem near_sites_card_le (g : Geometry) (hg : geometryValid g)
    (x : Point) (A : Finset Site) (hA : sitesValid g A)
    (hnear : ∀ v ∈ A, distance g x (sitePoint v) ≤ 5) : A.card ≤ 13^3 := by
  cases g with
  | container U =>
    have hsub : A ⊆ siteBox x := fun v hv =>
      mem_siteBox x v (container_coordinate_bound U x v (hnear v hv))
    exact (Finset.card_le_card hsub).trans_eq (siteBox_card x)
  | torus L =>
    obtain ⟨K, _, hK⟩ := hg.1
    have hsub : A.image (liftedSite L K x) ⊆ siteBox x := by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      exact liftedSite_mem L K hK x v (hnear v hv)
    calc
      A.card = (A.image (liftedSite L K x)).card :=
        (Finset.card_image_iff.mpr (liftedSite_injective L K hK x A hA)).symm
      _ ≤ (siteBox x).card := Finset.card_le_card hsub
      _ = 13^3 := siteBox_card x

end SFLean.Full.W.F2TA002
