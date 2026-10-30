module

public import SFLean.Full.Torus.MassNodes
public import SFLean.Full.Defs.Paths.LiftNodes

@[expose] public section

noncomputable section
open Set
open scoped Classical

namespace SFLean.Full.W.LTX041

open SFLean.Full.Torus SFLean.Full.Defs.Paths

def clampMinus : C(Time, Time) :=
  ⟨fun s => ⟨min s.val (1/2), le_min s.property.1 (by norm_num),
    (min_le_left _ _).trans s.property.2⟩, by fun_prop⟩

def clampPlus : C(Time, Time) :=
  ⟨fun s => ⟨max s.val (1/2), s.property.1.trans (le_max_left _ _),
    max_le s.property.2 (by norm_num)⟩, by fun_prop⟩

theorem clampMinus_eq (s : Time) (hs : s.val ≤ 1/2) : clampMinus s = s :=
  Subtype.ext (min_eq_left hs)

theorem clampPlus_eq (s : Time) (hs : 1/2 ≤ s.val) : clampPlus s = s :=
  Subtype.ext (max_eq_left hs)

theorem lift_increment_reparam (p : SlabParams) (ω η : RowPath p)
    (f : C(Time, Time)) (h : ∀ s, ω (f s) = η (f s)) (s t : Time) :
    lift p ω (f s) - lift p ω (f t) = lift p η (f s) - lift p η (f t) := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have hω : isLift (side p) ω (lift p ω) := Classical.epsilon_spec (lift_exists _ ω)
  have hη : isLift (side p) η (lift p η) := Classical.epsilon_spec (lift_exists _ η)
  ext c
  have hc (u : Time) :
      ((lift p ω (f u) c - lift p η (f u) c : ℝ) : AddCircle (side p).val) = 0 := by
    rw [AddCircle.coe_sub, hω, hη, congrFun (h u) c, sub_self]
  have hh := (AddCircle.isCoveringMap_coe (side p).val).const_of_comp
    (show Continuous (fun u : Time => lift p ω (f u) c - lift p η (f u) c) by fun_prop)
    (fun u v => (hc u).trans (hc v).symm) s t
  change lift p ω (f s) c - lift p ω (f t) c =
    lift p η (f s) c - lift p η (f t) c
  linarith

theorem lift_increment_minus (p : SlabParams) (ω η : RowPath p)
    (h : ∀ s : Time, s.val ≤ 1/2 → ω s = η s)
    (u v : Time) (hu : u.val ≤ 1/2) (hv : v.val ≤ 1/2) :
    lift p ω u - lift p ω v = lift p η u - lift p η v := by
  have he := lift_increment_reparam p ω η clampMinus
    (fun s => h _ (min_le_right _ _)) u v
  simpa only [clampMinus_eq u hu, clampMinus_eq v hv] using he

theorem lift_increment_plus (p : SlabParams) (ω η : RowPath p)
    (h : ∀ s : Time, 1/2 ≤ s.val → ω s = η s)
    (u v : Time) (hu : 1/2 ≤ u.val) (hv : 1/2 ≤ v.val) :
    lift p ω u - lift p ω v = lift p η u - lift p η v := by
  have he := lift_increment_reparam p ω η clampPlus
    (fun s => h _ (le_max_right _ _)) u v
  simpa only [clampPlus_eq u hu, clampPlus_eq v hv] using he

theorem diameterOn_congr (p : SlabParams) (ω η : RowPath p) (A : Set Time)
    (h : ∀ u ∈ A, ∀ v ∈ A, lift p ω u - lift p ω v = lift p η u - lift p η v) :
    diameterOn p ω A = diameterOn p η A := by
  unfold diameterOn
  congr 1
  ext d
  constructor <;> rintro ⟨u, hu, v, hv, hd⟩
  · exact ⟨u, hu, v, hv, hd.trans (congrArg norm (h u hu v hv))⟩
  · exact ⟨u, hu, v, hv, hd.trans (congrArg norm (h u hu v hv)).symm⟩

theorem mt_pos (p : SlabParams) (hs : standing p) : 0 < mt p := by
  have hD : 0 < D p := lt_trans (by norm_num) hs.2.2.2.1
  have hα : 0 < p.α := by linarith [hs.1.1, hs.2.2.2.2.1.1]
  have hr : 0 < r p := div_pos hα hD
  exact Nat.ceil_pos.mpr (div_pos p.t.property (sq_pos_of_pos hr))

theorem meshWindow_minus (p : SlabParams) (hs : standing p)
    (k : ℕ) (hk : k ∈ Finset.range (mt p)) (s : Time) (hs' : s ∈ meshWindow p k) :
    s.val ≤ 1/2 := by
  have hm : 0 < (mt p : ℝ) := by exact_mod_cast mt_pos p hs
  have hk' : (k : ℝ) + 1 ≤ (mt p : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
  have hbound : ((k+1 : ℕ) : ℝ) / (2 * (mt p : ℝ)) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    linarith
  exact hs'.2.trans hbound

theorem meshWindow_plus (p : SlabParams) (hs : standing p)
    (k : ℕ) (hk : k ∈ Finset.Ico (mt p) (2 * mt p))
    (s : Time) (hs' : s ∈ meshWindow p k) : 1/2 ≤ s.val := by
  have hm : 0 < (mt p : ℝ) := by exact_mod_cast mt_pos p hs
  have hk' : (mt p : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
  have hbound : (1/2 : ℝ) ≤ (k : ℝ) / (2 * (mt p : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  exact hbound.trans hs'.1

theorem firstWindow_minus (p : SlabParams) (hs : standing p)
    (s : Time) (hs' : s ∈ firstWindow p) : s.val ≤ 1/2 := by
  have htime : (D p)⁻¹ < p.t.val/4 := hs.2.2.2.2.2.2.2.1.2.2.1
  have hbound : (D p)⁻¹ / (2 * p.t.val) ≤ 1/2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) p.t.property)).mpr
    linarith [p.t.property]
  exact hs'.trans hbound

theorem lastWindow_plus (p : SlabParams) (hs : standing p)
    (s : Time) (hs' : s ∈ lastWindow p) : 1/2 ≤ s.val := by
  have htime : (D p)⁻¹ < p.t.val/4 := hs.2.2.2.2.2.2.2.1.2.2.1
  have hbound : (D p)⁻¹ / (2 * p.t.val) ≤ 1/2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) p.t.property)).mpr
    linarith [p.t.property]
  change 1 - (D p)⁻¹ / (2 * p.t.val) ≤ s.val at hs'
  linarith

theorem halfMinus_congr (p : SlabParams) (hs : standing p) (y : Torus (side p))
    (ω η : RowPath p) (h : ∀ s : Time, s.val ≤ 1/2 → ω s = η s) :
    halfMinus p y ω ↔ halfMinus p y η := by
  have h0 := h zeroTime (by norm_num [zeroTime])
  have hosc (k : ℕ) (hk : k ∈ Finset.range (mt p)) :
      oscillation p ω k = oscillation p η k := by
    unfold SFLean.Full.Torus.oscillation
    rw [diameterOn_congr p ω η (meshWindow p k) (fun u hu v hv =>
      lift_increment_minus p ω η h u v
        (meshWindow_minus p hs k hk u hu) (meshWindow_minus p hs k hk v hv))]
  have hsum : (∑ k ∈ Finset.range (mt p), (1 + oscillation p ω k)^3) =
      ∑ k ∈ Finset.range (mt p), (1 + oscillation p η k)^3 := by
    exact Finset.sum_congr rfl (fun k hk => by rw [hosc k hk])
  have hdiam : diameterOn p ω (firstWindow p) = diameterOn p η (firstWindow p) :=
    diameterOn_congr p ω η _ (fun u hu v hv => lift_increment_minus p ω η h u v
      (firstWindow_minus p hs u hu) (firstWindow_minus p hs v hv))
  have hrad :
      (∀ s : Time, s.val ≤ 1/2 → ‖lift p ω s - lift p ω zeroTime‖ ≤ 20) ↔
      (∀ s : Time, s.val ≤ 1/2 → ‖lift p η s - lift p η zeroTime‖ ≤ 20) := by
    apply forall_congr'
    intro s
    apply forall_congr'
    intro hs'
    rw [lift_increment_minus p ω η h s zeroTime hs' (by norm_num [zeroTime])]
  have hmesh : (∀ k ∈ Finset.range (mt p), oscillation p ω k ≤ D p ^ (1/12 : ℝ)) ↔
      (∀ k ∈ Finset.range (mt p), oscillation p η k ≤ D p ^ (1/12 : ℝ)) := by
    apply forall_congr'
    intro k
    apply forall_congr'
    intro hk
    rw [hosc k hk]
  unfold halfMinus
  exact and_congr (by rw [h0]) (and_congr hrad (and_congr hmesh (by rw [hsum, hdiam])))

theorem halfPlus_congr (p : SlabParams) (hs : standing p) (z : Torus (side p))
    (ω η : RowPath p) (h : ∀ s : Time, 1/2 ≤ s.val → ω s = η s) :
    halfPlus p z ω ↔ halfPlus p z η := by
  have h1 := h oneTime (by norm_num [oneTime])
  have hosc (k : ℕ) (hk : k ∈ Finset.Ico (mt p) (2 * mt p)) :
      oscillation p ω k = oscillation p η k := by
    unfold SFLean.Full.Torus.oscillation
    rw [diameterOn_congr p ω η (meshWindow p k) (fun u hu v hv =>
      lift_increment_plus p ω η h u v
        (meshWindow_plus p hs k hk u hu) (meshWindow_plus p hs k hk v hv))]
  have hsum : (∑ k ∈ Finset.Ico (mt p) (2 * mt p), (1 + oscillation p ω k)^3) =
      ∑ k ∈ Finset.Ico (mt p) (2 * mt p), (1 + oscillation p η k)^3 := by
    exact Finset.sum_congr rfl (fun k hk => by rw [hosc k hk])
  have hdiam : diameterOn p ω (lastWindow p) = diameterOn p η (lastWindow p) :=
    diameterOn_congr p ω η _ (fun u hu v hv => lift_increment_plus p ω η h u v
      (lastWindow_plus p hs u hu) (lastWindow_plus p hs v hv))
  have hrad :
      (∀ s : Time, 1/2 ≤ s.val → ‖lift p ω s - lift p ω oneTime‖ ≤ 20) ↔
      (∀ s : Time, 1/2 ≤ s.val → ‖lift p η s - lift p η oneTime‖ ≤ 20) := by
    apply forall_congr'
    intro s
    apply forall_congr'
    intro hs'
    rw [lift_increment_plus p ω η h s oneTime hs' (by norm_num [oneTime])]
  have hmesh :
      (∀ k ∈ Finset.Ico (mt p) (2 * mt p), oscillation p ω k ≤ D p ^ (1/12 : ℝ)) ↔
      (∀ k ∈ Finset.Ico (mt p) (2 * mt p), oscillation p η k ≤ D p ^ (1/12 : ℝ)) := by
    apply forall_congr'
    intro k
    apply forall_congr'
    intro hk
    rw [hosc k hk]
  unfold halfPlus
  exact and_congr (by rw [h1]) (and_congr hrad (and_congr hmesh (by rw [hsum, hdiam])))

theorem HalfDependenceStatement_holds : SFLean.Full.Torus.HalfDependenceStatement := by
  intro p hs
  exact ⟨halfMinus_congr p hs, halfPlus_congr p hs⟩

end SFLean.Full.W.LTX041
