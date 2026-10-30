module

public import SFLean.Full.Thermal.Slab.MarkedKernel
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval

@[expose] public section

noncomputable section
open Classical Set
open scoped BigOperators
namespace SFLean.Full.W.AMM11
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem distance_comm (g : Geometry) (x y : R3) : distance g x y = distance g y x := by
  cases g <;> simp only [distance, torusDistance, dist_comm, norm_sub_rev]

theorem distance_nonneg (g : Geometry) (x y : R3) : 0 ≤ distance g x y := by
  cases g
  · exact Real.sqrt_nonneg _
  · exact norm_nonneg _

theorem distance_triangle (g : Geometry) (x y z : R3) :
    distance g x z ≤ distance g x y+distance g y z := by
  cases g with
  | container U => exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  | torus L =>
    simpa only [PiLp.dist_eq_of_L2, distance, torusDistance] using
      dist_triangle (WithLp.toLp 2 (project L x)) (WithLp.toLp 2 (project L y))
        (WithLp.toLp 2 (project L z))

theorem distance_le_norm (g : Geometry) (x y : R3) : distance g x y ≤ ‖x-y‖ := by
  cases g with
  | container U => exact le_rfl
  | torus L =>
    rw [distance, torusDistance, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro c _
    apply pow_le_pow_left₀ dist_nonneg
    change dist (x c : AddCircle L.val) (y c : AddCircle L.val) ≤ ‖(x-y) c‖
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm

def siteBox (x : R3) : Finset Site :=
  Finset.Icc (fun c => ⌊x c⌋-14) (fun c => ⌊x c⌋+14)

theorem siteBox_card (x : R3) : (siteBox x).card = 29^3 := by
  unfold siteBox
  rw [Pi.card_Icc]
  have hc (c : Fin 3) : (Finset.Icc (⌊x c⌋-14) (⌊x c⌋+14)).card = 29 := by
    rw [Int.card_Icc]
    omega
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem mem_siteBox (x : R3) (v : Site)
    (h : ∀ c, |(v c : ℝ)-x c| ≤ 13) : v ∈ siteBox x := by
  apply Finset.mem_Icc.mpr
  have hc (c : Fin 3) : ⌊x c⌋-14 ≤ v c ∧ v c ≤ ⌊x c⌋+14 := by
    have hl := Int.floor_le (x c)
    have hu := Int.lt_floor_add_one (x c)
    obtain ⟨h₁, h₂⟩ := abs_le.mp (h c)
    constructor <;> (apply (Int.cast_le (R := ℝ)).mp; push_cast; linarith)
  exact ⟨fun c => (hc c).1, fun c => (hc c).2⟩

def liftedSite (L : Length) (K : ℕ) (x : R3) (v : Site) : Site :=
  fun c => v c-round (L.val⁻¹*((v c : ℝ)-x c))*(K : ℤ)

theorem liftedSite_mem (L : Length) (K : ℕ) (hK : L.val = K)
    (x : R3) (v : Site) (h : distance (.torus L) x (center v) ≤ 13) :
    liftedSite L K x v ∈ siteBox x := by
  apply mem_siteBox
  intro c
  have hcoord : dist (project L x c) (project L (center v) c) ≤
      distance (.torus L) x (center v) := by
    simpa only [PiLp.dist_eq_of_L2, distance, torusDistance] using
      PiLp.dist_apply_le (WithLp.toLp 2 (project L x))
        (WithLp.toLp 2 (project L (center v))) c
  have hd := hcoord.trans h
  change dist (x c : AddCircle L.val) ((v c : ℝ) : AddCircle L.val) ≤ 13 at hd
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at hd
  convert hd using 1
  dsimp [liftedSite]
  push_cast
  rw [hK]
  ring_nf

theorem liftedSite_injective (L : Length) (K : ℕ) (hK : L.val = K)
    (x : R3) (A : Finset Site) (hA : latticeSet (.torus L) A) :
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

theorem near_sites_card (g : Geometry) (hg : geometricRanges g)
    (x : R3) (A : Finset Site) (hA : latticeSet g A)
    (hnear : ∀ v ∈ A, distance g x (center v) ≤ 13) : A.card ≤ 29^3 := by
  cases g with
  | container U =>
    have hsub : A ⊆ siteBox x := by
      intro v hv
      apply mem_siteBox
      intro c
      have hh := (PiLp.norm_apply_le (x-center v) c).trans (hnear v hv)
      simpa only [PiLp.sub_apply, Thermal.Slab.center, PiLp.toLp_apply, Real.norm_eq_abs,
        abs_sub_comm] using hh
    exact (Finset.card_le_card hsub).trans_eq (siteBox_card x)
  | torus L =>
    obtain ⟨K, _, hK⟩ := hg
    have hsub : A.image (liftedSite L K x) ⊆ siteBox x := by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      exact liftedSite_mem L K hK x v (hnear v hv)
    calc
      A.card = (A.image (liftedSite L K x)).card :=
        (Finset.card_image_iff.mpr (liftedSite_injective L K hK x A hA)).symm
      _ ≤ (siteBox x).card := Finset.card_le_card hsub
      _ = 29^3 := siteBox_card x

theorem visits_card_of_cover (g : Geometry) (hg : geometricRanges g)
    (A : Finset Site) (hA : latticeSet g A) (z : SinglePath) (F : Finset R3)
    (hcover : ∀ a : Time, ∃ x ∈ F, ‖z a-x‖ ≤ 1) :
    visitsTo g A z ≤ 29^3*F.card := by
  let B : R3 → Finset Site := fun x => A.filter (fun v => distance g x (center v) ≤ 13)
  have hB : ∀ x ∈ F, (B x).card ≤ 29^3 := by
    intro x _
    apply near_sites_card g hg x (B x)
    · cases g with
      | container U => trivial
      | torus L => exact fun v hv => hA v (Finset.mem_filter.mp hv).1
    · exact fun v hv => (Finset.mem_filter.mp hv).2
  have hsub : A.filter (fun v => visits g v z) ⊆ F.biUnion B := by
    intro v hv
    obtain ⟨hvA, a, ha⟩ := Finset.mem_filter.mp hv
    obtain ⟨x, hx, hax⟩ := hcover a
    apply Finset.mem_biUnion.mpr
    refine ⟨x, hx, Finset.mem_filter.mpr ⟨hvA, ?_⟩⟩
    have ht := distance_triangle g x (z a) (center v)
    have hn := distance_le_norm g x (z a)
    rw [norm_sub_rev x (z a)] at hn
    linarith
  calc
    visitsTo g A z ≤ (F.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ F, (B x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ F, 29^3 := Finset.sum_le_sum hB
    _ = 29^3*F.card := by simp [Nat.mul_comm]

end SFLean.Full.W.AMM11
