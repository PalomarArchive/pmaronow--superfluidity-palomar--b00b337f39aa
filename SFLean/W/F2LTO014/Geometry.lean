module

public import SFLean.Full.Fix2.LTOR.SamplingNodes
public import SFLean.Full.Defs.Paths.LiftNodes

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.F2LTO014
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem lift_sub_eq (L : Length) (ω : C(Time, Torus L))
    (z z' : C(Time, R3)) (hz : isLift L ω z) (hz' : isLift L ω z')
    (s t : Time) : z s - z t = z' s - z' t := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  ext c
  have hc (u : Time) : ((z u c - z' u c : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hz u c, hz' u c, sub_self]
  have hh := (AddCircle.isCoveringMap_coe L.val).const_of_comp
    (show Continuous (fun u : Time => z u c - z' u c) by fun_prop)
    (fun u v => (hc u).trans (hc v).symm) t s
  change z s c - z t c = z' s c - z' t c
  linarith

theorem lift_isLift (p : SlabParams) (ω : RowPath p) : isLift (side p) ω (lift p ω) :=
  Classical.epsilon_spec (lift_exists (side p) ω)

def clipMinus : C(Time, Time) :=
  ⟨fun s => ⟨min s.val (1/2), le_min s.property.1 (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩, by fun_prop⟩

def clipPlus : C(Time, Time) :=
  ⟨fun s => ⟨max s.val (1/2), (by norm_num : (0 : ℝ) ≤ 1/2).trans (le_max_right _ _),
    max_le s.property.2 (by norm_num)⟩, by fun_prop⟩

theorem lift_sub_comp (p : SlabParams) (ω η : RowPath p) (q : C(Time, Time))
    (h : ∀ s, ω (q s) = η (q s)) (s t : Time) :
    lift p ω (q s) - lift p ω (q t) = lift p η (q s) - lift p η (q t) := by
  apply lift_sub_eq (side p) (ω.comp q) ((lift p ω).comp q) ((lift p η).comp q)
  · exact fun u c => lift_isLift p ω (q u) c
  · intro u c
    exact (lift_isLift p η (q u) c).trans (congrFun (h u).symm c)

theorem minus_lift_sub (p : SlabParams) (ω η : RowPath p)
    (h : ∀ s : Time, s.val ≤ 1/2 → ω s = η s)
    (s t : Time) (hs : s.val ≤ 1/2) (ht : t.val ≤ 1/2) :
    lift p ω s - lift p ω t = lift p η s - lift p η t := by
  have he := lift_sub_comp p ω η clipMinus
    (fun u => h _ (min_le_right _ _)) s t
  have hqs : clipMinus s = s := Subtype.ext (min_eq_left hs)
  have hqt : clipMinus t = t := Subtype.ext (min_eq_left ht)
  simpa only [hqs, hqt] using he

theorem plus_lift_sub (p : SlabParams) (ω η : RowPath p)
    (h : ∀ s : Time, 1/2 ≤ s.val → ω s = η s)
    (s t : Time) (hs : 1/2 ≤ s.val) (ht : 1/2 ≤ t.val) :
    lift p ω s - lift p ω t = lift p η s - lift p η t := by
  have he := lift_sub_comp p ω η clipPlus
    (fun u => h _ (le_max_right _ _)) s t
  have hqs : clipPlus s = s := Subtype.ext (max_eq_left hs)
  have hqt : clipPlus t = t := Subtype.ext (max_eq_left ht)
  simpa only [hqs, hqt] using he

theorem diameter_eq_of_sub_eq (p : SlabParams) (ω η : RowPath p) (A : Set Time)
    (h : ∀ s ∈ A, ∀ t ∈ A, lift p ω s - lift p ω t = lift p η s - lift p η t) :
    diameterOn p ω A = diameterOn p η A := by
  unfold diameterOn
  congr 1
  ext d
  constructor <;> rintro ⟨s, hs, t, ht, rfl⟩
  · exact ⟨s, hs, t, ht, congrArg norm (h s hs t ht)⟩
  · exact ⟨s, hs, t, ht, (congrArg norm (h s hs t ht)).symm⟩

theorem mesh_minus (p : SlabParams) (k : ℕ) (hk : k ∈ Finset.range (mt p))
    (s : Time) (hs : s ∈ meshWindow p k) : s.val ≤ 1/2 := by
  have hkn : k < mt p := Finset.mem_range.mp hk
  have hmt : (0 : ℝ) < mt p := Nat.cast_pos.mpr (by omega)
  have hk' : ((k+1 : ℕ) : ℝ) ≤ mt p := Nat.cast_le.mpr (by omega)
  exact hs.2.trans ((div_le_iff₀ (by positivity : (0 : ℝ) < 2*(mt p : ℝ))).mpr
    (by nlinarith))

theorem mesh_plus (p : SlabParams) (k : ℕ) (hk : k ∈ Finset.Ico (mt p) (2*mt p))
    (s : Time) (hs : s ∈ meshWindow p k) : 1/2 ≤ s.val := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
  have hmt : (0 : ℝ) < mt p := Nat.cast_pos.mpr (by omega)
  have hk' : (mt p : ℝ) ≤ k := Nat.cast_le.mpr hlo
  exact ((le_div_iff₀ (by positivity : (0 : ℝ) < 2*(mt p : ℝ))).mpr
    (by nlinarith)).trans hs.1

theorem window_bounds (p : SlabParams) (hp : standing p) :
    (∀ s ∈ firstWindow p, s.val ≤ 1/2) ∧
    (∀ s ∈ lastWindow p, 1/2 ≤ s.val) := by
  rcases hp with ⟨_, _, _, _, _, _, _, hlocal, _, _⟩
  have hsmall : (D p)⁻¹ < p.t.val/4 := hlocal.2.2.1
  have hbound : (D p)⁻¹/(2*p.t.val) ≤ 1/2 :=
    (div_le_iff₀ (by nlinarith [p.t.property])).mpr (by linarith [p.t.property])
  constructor
  · exact fun s hs => hs.trans hbound
  · intro s hs
    change 1-(D p)⁻¹/(2*p.t.val) ≤ s.val at hs
    linarith

theorem halfMinus_transfer (p : SlabParams) (hp : standing p) (y : Torus (side p))
    (ω η : RowPath p) (h : ∀ s : Time, s.val ≤ 1/2 → ω s = η s)
    (hm : halfMinus p y ω) : halfMinus p y η := by
  have hosc (k : ℕ) (hk : k ∈ Finset.range (mt p)) :
      oscillation p ω k = oscillation p η k := by
    unfold SFLean.Full.Torus.oscillation
    congr 1
    exact diameter_eq_of_sub_eq p ω η _ (fun s hs t ht =>
      minus_lift_sub p ω η h s t (mesh_minus p k hk s hs) (mesh_minus p k hk t ht))
  refine ⟨(h zeroTime (by norm_num [zeroTime])).symm.trans hm.1, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [← minus_lift_sub p ω η h s zeroTime hs (by norm_num [zeroTime])]
    exact hm.2.1 s hs
  · intro k hk
    rw [← hosc k hk]
    exact hm.2.2.1 k hk
  · convert hm.2.2.2.1 using 2
    exact Finset.sum_congr rfl (fun k hk => by rw [hosc k hk])
  · rw [← diameter_eq_of_sub_eq p ω η _ (fun s hs t ht =>
      minus_lift_sub p ω η h s t ((window_bounds p hp).1 s hs)
        ((window_bounds p hp).1 t ht))]
    exact hm.2.2.2.2

theorem halfPlus_transfer (p : SlabParams) (hp : standing p) (y : Torus (side p))
    (ω η : RowPath p) (h : ∀ s : Time, 1/2 ≤ s.val → ω s = η s)
    (hm : halfPlus p y ω) : halfPlus p y η := by
  have hosc (k : ℕ) (hk : k ∈ Finset.Ico (mt p) (2*mt p)) :
      oscillation p ω k = oscillation p η k := by
    unfold SFLean.Full.Torus.oscillation
    congr 1
    exact diameter_eq_of_sub_eq p ω η _ (fun s hs t ht =>
      plus_lift_sub p ω η h s t (mesh_plus p k hk s hs) (mesh_plus p k hk t ht))
  refine ⟨(h oneTime (by norm_num [oneTime])).symm.trans hm.1, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [← plus_lift_sub p ω η h s oneTime hs (by norm_num [oneTime])]
    exact hm.2.1 s hs
  · intro k hk
    rw [← hosc k hk]
    exact hm.2.2.1 k hk
  · convert hm.2.2.2.1 using 2
    exact Finset.sum_congr rfl (fun k hk => by rw [hosc k hk])
  · rw [← diameter_eq_of_sub_eq p ω η _ (fun s hs t ht =>
      plus_lift_sub p ω η h s t ((window_bounds p hp).2 s hs)
        ((window_bounds p hp).2 t ht))]
    exact hm.2.2.2.2

theorem nearestLift_projects (p : SlabParams) (c : R3) (x : Torus (side p)) :
    project (side p) (nearestLift p c x) = x := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  funext j
  change (c j : AddCircle (side p).val) +
    (((AddCircle.equivIco (side p).val (-((side p).val/2)))
      (x j-(c j : AddCircle (side p).val))).val : AddCircle (side p).val) = x j
  rw [AddCircle.coe_equivIco]
  exact add_sub_cancel _ _

theorem nearestLift_of_close (p : SlabParams) (hp : standing p) (u z : R3)
    (h : ‖z-u‖ ≤ 20) : nearestLift p u (project (side p) z) = z := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have hK : (2000 : ℝ) ≤ p.K.val := Nat.cast_le.mpr hp.2.2.1
  ext j
  have hc : |z j-u j| ≤ 20 := (PiLp.norm_apply_le (z-u) j).trans h
  have hr : z j-u j ∈ Ico (-((side p).val/2))
      (-((side p).val/2)+(side p).val) := by
    dsimp [side]
    obtain ⟨hlo, hhi⟩ := abs_le.mp hc
    exact ⟨by linarith, by linarith⟩
  change u j + ((AddCircle.equivIco (side p).val (-((side p).val/2)))
    ((z j : AddCircle (side p).val)-(u j : AddCircle (side p).val))).val = z j
  rw [← AddCircle.coe_sub, AddCircle.equivIco_coe_eq hr]
  ring

end SFLean.Full.W.F2LTO014
