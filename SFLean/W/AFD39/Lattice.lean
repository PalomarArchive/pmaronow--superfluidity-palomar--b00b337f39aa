module

public import SFLean.W.AFD39.Geometry

@[expose] public section

noncomputable section
open Classical Set
open scoped BigOperators

namespace SFLean.Full.W.AFD39
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def latticeProduct (z : ℤ × ℤ × ℤ) : ℝ :=
  Real.exp (-|(z.1 : ℝ)|/3) * Real.exp (-|(z.2.1 : ℝ)|/3) *
    Real.exp (-|(z.2.2 : ℝ)|/3)

theorem latticeProduct_nonneg (z : ℤ × ℤ × ℤ) : 0 ≤ latticeProduct z := by
  exact le_of_lt (by unfold latticeProduct; positivity)

theorem latticeProduct_summable : Summable latticeProduct := by
  have h := OAI.HardSphere.latticeExponential_summable
  have hn (z : ℤ) : 0 ≤ Real.exp (-|(z : ℝ)|/3) := Real.exp_nonneg _
  convert h.mul_of_nonneg (h.mul_of_nonneg h hn hn) hn
    (fun z => mul_nonneg (hn z.1) (hn z.2)) using 1
  funext z
  simp only [latticeProduct]
  ring

def latticeConstant : ℝ := ∑' z, latticeProduct z

theorem latticeConstant_pos : 0 < latticeConstant := by
  have h := latticeProduct_summable.le_tsum (0, 0, 0)
    (fun z _ => latticeProduct_nonneg z)
  norm_num [latticeProduct] at h
  exact zero_lt_one.trans_le h

def latticeDisplacement (g : Geometry) (w v : Site) : Site :=
  match g with
  | .container _ => v - w
  | .torus L => fun c => v c - w c -
      round (L.val⁻¹ * ((v c : ℝ) - (w c : ℝ))) * ⌊L.val⌋

theorem latticeDisplacement_injOn (g : Geometry) (hg : geometryValid g) (w : Site) :
    Set.InjOn (latticeDisplacement g w) {v | siteValid g v} := by
  cases g with
  | container U =>
    intro v _ u _ he
    simpa only [latticeDisplacement, sub_left_inj] using he
  | torus L =>
    obtain ⟨K, hK, hL⟩ := hg.1
    have hred (v : Site) (c : Fin 3) :
        (latticeDisplacement (.torus L) w v c + w c) % (K : ℤ) = v c % (K : ℤ) := by
      dsimp [latticeDisplacement]
      rw [hL, Int.floor_natCast]
      rw [show v c - w c - round ((K : ℝ)⁻¹ * ((v c : ℝ) - (w c : ℝ))) *
        (K : ℤ) + w c = v c -
        round ((K : ℝ)⁻¹ * ((v c : ℝ) - (w c : ℝ))) * (K : ℤ) by ring]
      exact Int.sub_mul_emod_self_right _ _ _
    intro v hv u hu he
    funext c
    have hvK : v c < (K : ℤ) := by exact_mod_cast (hL ▸ (hv c).2)
    have huK : u c < (K : ℤ) := by exact_mod_cast (hL ▸ (hu c).2)
    have hh := congrArg (fun z : ℤ => (z + w c) % (K : ℤ)) (congrFun he c)
    rwa [hred, hred, Int.emod_eq_of_lt (hv c).1 hvK,
      Int.emod_eq_of_lt (hu c).1 huK] at hh

theorem latticeDisplacement_coordinate (g : Geometry) (hg : geometryValid g)
    (w v : Site) (c : Fin 3) :
    |(latticeDisplacement g w v c : ℝ)| ≤ distance g (sitePoint v) (sitePoint w) := by
  cases g with
  | container U =>
    apply Real.le_sqrt_of_sq_le
    simpa only [latticeDisplacement, Pi.sub_apply, Int.cast_sub, sq_abs, sitePoint] using
      (Finset.single_le_sum (fun i _ => sq_nonneg ((v i : ℝ) - (w i : ℝ)))
        (Finset.mem_univ c))
  | torus L =>
    obtain ⟨K, hK, hL⟩ := hg.1
    have he : dist (((v c : ℤ) : ℝ) : AddCircle L.val)
        (((w c : ℤ) : ℝ) : AddCircle L.val) =
        |(latticeDisplacement (.torus L) w v c : ℝ)| := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
      dsimp [latticeDisplacement]
      rw [hL, Int.floor_natCast]
      push_cast
      rfl
    rw [← he]
    exact OAI.HardSphere.coordinate_distance_le L
      (fun i => ((v i : ℝ) : AddCircle L.val))
      (fun i => ((w i : ℝ) : AddCircle L.val)) c

theorem latticeDisplacement_exp (g : Geometry) (hg : geometryValid g) (w v : Site) :
    Real.exp (-distance g (sitePoint v) (sitePoint w)) ≤
      latticeProduct (latticeDisplacement g w v 0,
        latticeDisplacement g w v 1, latticeDisplacement g w v 2) := by
  unfold latticeProduct
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h0 := latticeDisplacement_coordinate g hg w v 0
  have h1 := latticeDisplacement_coordinate g hg w v 1
  have h2 := latticeDisplacement_coordinate g hg w v 2
  dsimp only at *
  linarith

def siteKernel (g : Geometry) (w v : Site) : ℝ :=
  if siteValid g v then Real.exp (-distance g (sitePoint v) (sitePoint w)) else 0

theorem siteKernel_nonneg (g : Geometry) (w v : Site) : 0 ≤ siteKernel g w v := by
  unfold siteKernel
  split_ifs <;> positivity

theorem siteKernel_sum_le (g : Geometry) (hg : geometryValid g) (w : Site)
    (s : Finset Site) : ∑ v ∈ s, siteKernel g w v ≤ latticeConstant := by
  let d : Site → ℤ × ℤ × ℤ := fun v => (latticeDisplacement g w v 0,
    latticeDisplacement g w v 1, latticeDisplacement g w v 2)
  have hinj : Set.InjOn d {v | siteValid g v} := by
    intro v hv u hu he
    apply latticeDisplacement_injOn g hg w hv hu
    funext c
    fin_cases c
    · exact congrArg Prod.fst he
    · exact congrArg (fun z => z.2.1) he
    · exact congrArg (fun z => z.2.2) he
  calc
    _ = ∑ v ∈ s.filter (siteValid g), Real.exp (-distance g (sitePoint v) (sitePoint w)) := by
      rw [Finset.sum_filter]
      rfl
    _ ≤ ∑ v ∈ s.filter (siteValid g), latticeProduct (d v) :=
      Finset.sum_le_sum fun v _ => latticeDisplacement_exp g hg w v
    _ = ∑ z ∈ (s.filter (siteValid g)).image d, latticeProduct z := by
      rw [Finset.sum_image]
      exact hinj.mono (fun v hv => (Finset.mem_filter.mp hv).2)
    _ ≤ latticeConstant := latticeProduct_summable.sum_le_tsum _
      (fun z _ => latticeProduct_nonneg z)

theorem siteKernel_summable (g : Geometry) (hg : geometryValid g) (w : Site) :
    Summable (siteKernel g w) :=
  summable_of_sum_le (siteKernel_nonneg g w) (siteKernel_sum_le g hg w)

theorem siteKernel_tsum_le (g : Geometry) (hg : geometryValid g) (w : Site) :
    (∑' v, siteKernel g w v) ≤ latticeConstant :=
  Real.tsum_le_of_sum_le (siteKernel_nonneg g w) (siteKernel_sum_le g hg w)

end SFLean.Full.W.AFD39
