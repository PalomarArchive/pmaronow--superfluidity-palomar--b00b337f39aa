module

public import SFLean.W.THW036.Fiber

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW036

open SFLean.Full.Thermal.Energy

theorem distance_comm (g : Geometry) (x y : Point) : distance g x y = distance g y x := by
  cases g with
  | torus L =>
    change Real.sqrt (∑ c : Fin 3, dist (x c : AddCircle L.val) (y c : AddCircle L.val) ^ 2) =
      Real.sqrt (∑ c : Fin 3, dist (y c : AddCircle L.val) (x c : AddCircle L.val) ^ 2)
    simp_rw [dist_comm]
  | container U =>
    change Real.sqrt (∑ c : Fin 3, (x c - y c) ^ 2) =
      Real.sqrt (∑ c : Fin 3, (y c - x c) ^ 2)
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    ring

def insertedValue {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (F : Config j → ℂ) (Y : Config (j+1)) : ℂ :=
  F (Fin.tail Y) * (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ)

theorem continuous_insertedValue {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (hw : orbitalValid g w) (F : Config j → ℂ) (hF : Continuous F) :
    Continuous (insertedValue g r w F) := by
  have ht : Continuous (Fin.tail : Config (j+1) → Config j) :=
    continuous_pi (fun i => continuous_apply i.succ)
  exact (hF.comp ht).mul (Complex.continuous_ofReal.comp
    ((continuous_normalizedOrbital g r w hw).comp (ht.prodMk (continuous_apply 0))))

theorem insertedValue_eq_zero_of_near {j : ℕ} {g : Geometry} {r : ℝ}
    (hr : 0 < r) (w : Orbital) (F : Config j → ℂ) (Y : Config (j+1))
    (i : Fin j) (hd : distance g (Y 0) (Y i.succ) ≤ 11*r/10) :
    insertedValue g r w F Y = 0 := by
  rw [insertedValue, normalizedOrbital_eq_zero_of_near hr w (Fin.tail Y) (Y 0) i hd]
  simp

theorem insertedValue_tsupport_clearance {j : ℕ} {g : Geometry} {r : ℝ}
    (hr : 0 < r) (w : Orbital) (F : Config j → ℂ) :
    tsupport (insertedValue g r w F) ⊆
      {Y | ∀ i : Fin j, r < distance g (Y 0) (Y i.succ)} := by
  intro Y hY i
  have hc : Continuous (fun Z : Config (j+1) => distance g (Z 0) (Z i.succ)) :=
    (continuous_distance g).comp
      ((show Continuous (fun Z : Config (j+1) => Z 0) from continuous_apply 0).prodMk
        (continuous_apply i.succ))
  have hsub : Function.support (insertedValue g r w F) ⊆
      {Z | 11*r/10 ≤ distance g (Z 0) (Z i.succ)} := by
    intro Z hZ
    by_contra hdist
    change ¬ 11*r/10 ≤ distance g (Z 0) (Z i.succ) at hdist
    exact hZ (insertedValue_eq_zero_of_near hr w F Z i (lt_of_not_ge hdist).le)
  have hd := (closure_minimal hsub (isClosed_le continuous_const hc)) hY
  change 11*r/10 ≤ distance g (Y 0) (Y i.succ) at hd
  linarith

theorem insertedValue_tsupport_tail {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (F : Config j → ℂ) :
    tsupport (insertedValue g r w F) ⊆ Fin.tail ⁻¹' tsupport F := by
  apply closure_minimal
  · intro Y hY
    change F (Fin.tail Y) * (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ) ≠ 0 at hY
    exact subset_tsupport F ((mul_ne_zero_iff.mp hY).1)
  · exact (isClosed_tsupport F).preimage (continuous_pi (fun i => continuous_apply i.succ))

theorem insertedValue_tsupport_head {j : ℕ} (g : Geometry) (r : ℝ) (w : Orbital)
    (F : Config j → ℂ) :
    tsupport (insertedValue g r w F) ⊆ (fun Y => Y 0) ⁻¹' tsupport w.value := by
  apply closure_minimal
  · intro Y hY
    change F (Fin.tail Y) * (normalizedOrbital g r w (Fin.tail Y) (Y 0) : ℂ) ≠ 0 at hY
    apply subset_tsupport w.value
    intro hw
    apply (mul_ne_zero_iff.mp hY).2
    simp [normalizedOrbital, rawOrbital, hw]
  · exact (isClosed_tsupport w.value).preimage (continuous_apply 0)

theorem allowed_of_tail_and_head {j : ℕ} {g : Geometry} {r : ℝ} {O : Set Point}
    (Y : Config (j+1)) (htail : Fin.tail Y ∈ allowed g r j O)
    (hhead : Y 0 ∈ physicalRegion g ∩ O)
    (hsep : ∀ i : Fin j, r < distance g (Y 0) (Y i.succ)) :
    Y ∈ allowed g r (j+1) O := by
  constructor
  · intro i
    exact Fin.cases hhead (fun k => htail.1 k) i
  · intro i k hik
    cases i using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact (hik rfl).elim
      | succ k => exact hsep k
    | succ i =>
      cases k using Fin.cases with
      | zero => simpa only [distance_comm g] using hsep i
      | succ k => exact htail.2 i k (fun h => hik (congrArg Fin.succ h))

theorem insertedValue_tsupport_allowed {j : ℕ} {g : Geometry} {r : ℝ}
    (hr : 0 < r) (w : Orbital) (F : Config j → ℂ)
    (hF : tsupport F ⊆ allowed g r j univ)
    (hw : tsupport w.value ⊆ physicalRegion g) :
    tsupport (insertedValue g r w F) ⊆ allowed g r (j+1) univ := by
  intro Y hY
  apply allowed_of_tail_and_head Y
  · exact hF (insertedValue_tsupport_tail g r w F hY)
  · exact ⟨hw (insertedValue_tsupport_head g r w F hY), mem_univ _⟩
  · exact insertedValue_tsupport_clearance hr w F hY

theorem insertedValue_hasCompactSupport {j : ℕ} (g : Geometry) (r : ℝ)
    (w : Orbital) (F : Config j → ℂ)
    (hw : HasCompactSupport w.value) (hF : HasCompactSupport F) :
    HasCompactSupport (insertedValue g r w F) := by
  have hc : Continuous (fun p : Point × Config j => (Fin.cons p.1 p.2 : Config (j+1))) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd
  have hk := (hw.prod hF).image hc
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  intro Y hY
  refine ⟨(Y 0, Fin.tail Y), ?_, ?_⟩
  · exact ⟨insertedValue_tsupport_head g r w F hY,
      insertedValue_tsupport_tail g r w F hY⟩
  · exact Fin.cons_self_tail Y

theorem container_insertedValue_support {j : ℕ} {U : Set Point} {r : ℝ}
    (hr : 0 < r) (w : Orbital) (hw : orbitalValid (.container U) w)
    (F : Config j → ℂ) (hF : HasCompactSupport F)
    (hallowed : tsupport F ⊆ allowed (.container U) r j univ) :
    HasCompactSupport (insertedValue (.container U) r w F) ∧
      tsupport (insertedValue (.container U) r w F) ⊆
        allowed (.container U) r (j+1) univ := by
  exact ⟨insertedValue_hasCompactSupport _ r w F hw.2.1.1 hF,
    insertedValue_tsupport_allowed hr w F hallowed hw.2.1.2⟩

theorem orbitalValid_tsupport_physicalRegion {g : Geometry} {w : Orbital}
    (hw : orbitalValid g w) : tsupport w.value ⊆ physicalRegion g := by
  cases g with
  | torus L => exact subset_univ _
  | container U => exact hw.2.1.2

theorem insertedValue_valid_tsupport_allowed {j : ℕ} {g : Geometry} {r : ℝ}
    (hr : 0 < r) (w : Orbital) (hw : orbitalValid g w) (F : Config j → ℂ)
    (hF : tsupport F ⊆ allowed g r j univ) :
    tsupport (insertedValue g r w F) ⊆ allowed g r (j+1) univ :=
  insertedValue_tsupport_allowed hr w F hF (orbitalValid_tsupport_physicalRegion hw)

end SFLean.Full.W.THW036
