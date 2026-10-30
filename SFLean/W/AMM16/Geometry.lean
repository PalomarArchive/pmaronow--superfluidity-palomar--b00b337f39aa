module

public import SFLean.Full.Contrib.AMM.KernelLeaves
public import Mathlib.Data.Fintype.Pi

@[expose] public section

noncomputable section
open Classical Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.AMM16
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

def offsets (r : ℕ) : Finset Site :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(r : ℤ)) r)

theorem mem_offsets (r : ℕ) (w : Site) :
    w ∈ offsets r ↔ ∀ c, -(r : ℤ) ≤ w c ∧ w c ≤ r := by
  simp [offsets]

theorem card_offsets (r : ℕ) : (offsets r).card = (2*r+1)^3 := by
  simp [offsets, Int.card_Icc, Fintype.card_fin]
  omega

def rawCover (A : Finset Site) (r : ℕ) : Finset Site :=
  A.biUnion (fun v => (offsets r).image (fun w => v+w))

theorem card_rawCover (A : Finset Site) (r : ℕ) :
    (rawCover A r).card ≤ (2*r+1)^3*A.card := by
  calc
    _ ≤ ∑ v ∈ A, ((offsets r).image (fun w => v+w)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ A, (offsets r).card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = _ := by simp [card_offsets, mul_comm]

theorem floor_cell (d : ℝ) : d-(⌊d+1/2⌋ : ℤ) ∈ Ico (-1/2 : ℝ) (1/2) := by
  constructor
  · linarith [Int.floor_le (d+1/2)]
  · linarith [Int.lt_floor_add_one (d+1/2)]

theorem floor_offset (n : ℕ) (d : ℝ) (hd : |d| < 32*((n:ℝ)+1)+2) :
    -(40*(n+1) : ℕ) ≤ (⌊d+1/2⌋ : ℤ) ∧
      (⌊d+1/2⌋ : ℤ) ≤ (40*(n+1) : ℕ) := by
  have h := floor_cell d
  have hp : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hl : -((40*(n+1) : ℕ) : ℝ) ≤ (⌊d+1/2⌋ : ℤ) := by
    push_cast
    linarith [(abs_lt.mp hd).1, h.2]
  have hu : ((⌊d+1/2⌋ : ℤ) : ℝ) ≤ ((40*(n+1) : ℕ) : ℝ) := by
    push_cast
    linarith [(abs_lt.mp hd).2, h.1]
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem distanceTo_attained (g : Geometry) (A : Finset Site) (hA : A.Nonempty)
    (x : R3) : ∃ v ∈ A, distanceTo g A x = distance g x (center v) := by
  obtain ⟨v, hv, hmin⟩ := A.exists_min_image (fun v => distance g x (center v)) hA
  refine ⟨v, hv, ?_⟩
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (show {a : ℝ | ∃ w ∈ A, a = distance g x (center w)}.Nonempty from
      ⟨_, v, hv, rfl⟩)
  · rintro a ⟨w, hw, rfl⟩
    exact hmin w hw
  · intro b hb
    exact ⟨_, ⟨v, hv, rfl⟩, hb⟩

def wrap (K : ℕ) (v : Site) : Site := fun c => v c % (K : ℤ)

theorem wrap_allowed (L : Length) (K : ℕ) (hK : 0 < K) (hL : L.val = K)
    (v : Site) (c : Fin 3) : 0 ≤ wrap K v c ∧ (wrap K v c : ℝ) < L.val := by
  refine ⟨Int.emod_nonneg _ (by omega), ?_⟩
  rw [hL]
  exact_mod_cast Int.emod_lt_of_pos (v c) (by omega : (0 : ℤ) < K)

theorem wrap_coe (L : Length) (K : ℕ) (hL : L.val = K) (v : Site) (c : Fin 3) :
    (((wrap K v c : ℤ) : ℝ) : AddCircle L.val) = ((v c : ℝ) : AddCircle L.val) := by
  have he : ((((v c / (K : ℤ) : ℤ) : ℝ)*L.val : ℝ) : AddCircle L.val) = 0 := by
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
  have hdiv := congrArg (fun z : ℤ => ((z : ℝ) : AddCircle L.val))
    (Int.emod_add_ediv_mul (v c) K)
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ← hL,
    AddCircle.coe_add, he, add_zero, wrap] using hdiv

theorem torus_cell_of_residual (L : Length) (hL : 1 ≤ L.val)
    (v : Site) (x : R3) (d : Fin 3 → ℝ)
    (hd : ∀ c, d c ∈ Ico (-1/2 : ℝ) (1/2))
    (he : ∀ c, ((x c-(v c : ℝ) : ℝ) : AddCircle L.val) =
      (d c : AddCircle L.val)) : inCell (.torus L) v x := by
  intro c
  rw [he c, QuotientAddGroup.equivIcoMod_coe]
  change toIcoMod L.property (-L.val/2) (d c) ∈ Ico (-1/2 : ℝ) (1/2)
  have hi : d c ∈ Ico (-L.val/2) (-L.val/2+L.val) := by
    constructor <;> linarith [(hd c).1, (hd c).2]
  rw [(toIcoMod_eq_self L.property).mpr hi]
  exact hd c

theorem torus_coordinate_le (L : Length) (x y : Torus L) (c : Fin 3) :
    dist (x c) (y c) ≤ torusDistance L x y := by
  calc
    _ = Real.sqrt (dist (x c) (y c)^2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum
      (fun i _ => sq_nonneg (dist (x i) (y i))) (Finset.mem_univ c))

theorem container_cover_point (U : Set R3) (A : Finset Site) (n : ℕ)
    (x : R3) (v : Site) (hv : v ∈ A)
    (hx : distance (.container U) x (center v) < 32*((n:ℝ)+1)+2) :
    ∃ b ∈ rawCover A (40*(n+1)), inCell (.container U) b x := by
  let w : Site := fun c => ⌊x c-(v c : ℝ)+1/2⌋
  have hd (c : Fin 3) : |x c-(v c : ℝ)| < 32*((n:ℝ)+1)+2 := by
    have hc := PiLp.norm_apply_le (x-center v) c
    exact (show |x c-(v c : ℝ)| ≤ ‖x-center v‖ from hc).trans_lt hx
  have hw : w ∈ offsets (40*(n+1)) := (mem_offsets _ _).mpr
    (fun c => floor_offset n _ (hd c))
  refine ⟨v+w, Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩, ?_⟩
  intro c
  convert floor_cell (x c-(v c : ℝ)) using 1
  simp only [Pi.add_apply, Int.cast_add, w]
  ring_nf

theorem torus_cover_point (L : Length) (K : ℕ) (hK : 100 ≤ K) (hL : L.val = K)
    (A : Finset Site) (n : ℕ) (x : R3) (v : Site) (hv : v ∈ A)
    (hx : distance (.torus L) x (center v) < 32*((n:ℝ)+1)+2) :
    ∃ b ∈ (rawCover A (40*(n+1))).image (wrap K), inCell (.torus L) b x := by
  let d : Fin 3 → ℝ := fun c => x c-(v c : ℝ)-
    (round (L.val⁻¹*(x c-(v c : ℝ))) : ℝ)*L.val
  have hd (c : Fin 3) : |d c| < 32*((n:ℝ)+1)+2 := by
    have he : |d c| = dist (project L x c) (project L (center v) c) := by
      simp only [dist_eq_norm, project, SFLean.Full.Thermal.Slab.center, PiLp.toLp_apply,
        ← AddCircle.coe_sub, AddCircle.norm_eq, d]
    rw [he]
    exact (torus_coordinate_le L _ _ c).trans_lt hx
  have hp (k : ℤ) : (((k : ℝ)*L.val : ℝ) : AddCircle L.val) = 0 := by
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
  have hdcoe (c : Fin 3) : (d c : AddCircle L.val) =
      ((x c-(v c : ℝ) : ℝ) : AddCircle L.val) := by
    simp only [d, AddCircle.coe_sub, hp, sub_zero]
  let w : Site := fun c => ⌊d c+1/2⌋
  have hw : w ∈ offsets (40*(n+1)) := (mem_offsets _ _).mpr
    (fun c => floor_offset n _ (hd c))
  refine ⟨wrap K (v+w), Finset.mem_image.mpr
    ⟨v+w, Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩, rfl⟩, ?_⟩
  apply torus_cell_of_residual L (by rw [hL]; exact_mod_cast (by omega : 1 ≤ K))
    _ x (fun c => d c-(w c : ℝ)) (fun c => floor_cell (d c))
  intro c
  simp only [AddCircle.coe_sub, wrap_coe L K hL, Pi.add_apply,
    Int.cast_add, AddCircle.coe_add, hdcoe]
  abel

theorem cover_card_budget (A : Finset Site) (n : ℕ) :
    (rawCover A (40*(n+1))).card ≤ 1000000*(n+1)^3*A.card := by
  apply (card_rawCover _ _).trans
  apply Nat.mul_le_mul_right
  calc
    (2*(40*(n+1))+1)^3 ≤ (100*(n+1))^3 := by gcongr; omega
    _ = 1000000*(n+1)^3 := by ring

theorem finite_neighborhood_cover (g : Geometry) (hg : geometricRanges g)
    (A : Finset Site) (hA : A.Nonempty) (n : ℕ) :
    ∃ B : Finset Site, latticeSet g B ∧ B.card ≤ 1000000*(n+1)^3*A.card ∧
      ∀ x ∈ neighborhood g A n, ∃ b ∈ B, inCell g b x := by
  cases g with
  | container U =>
    refine ⟨rawCover A (40*(n+1)), trivial, cover_card_budget A n, ?_⟩
    intro x hx
    obtain ⟨v, hv, he⟩ := distanceTo_attained (.container U) A hA x
    exact container_cover_point U A n x v hv (he ▸ hx)
  | torus L =>
    obtain ⟨K, hK, hL⟩ := hg
    refine ⟨(rawCover A (40*(n+1))).image (wrap K), ?_,
      Finset.card_image_le.trans (cover_card_budget A n), ?_⟩
    · rintro b hb c
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
      exact wrap_allowed L K (by omega) hL v c
    · intro x hx
      obtain ⟨v, hv, he⟩ := distanceTo_attained (.torus L) A hA x
      exact torus_cover_point L K hK hL A n x v hv (he ▸ hx)

end SFLean.Full.W.AMM16
