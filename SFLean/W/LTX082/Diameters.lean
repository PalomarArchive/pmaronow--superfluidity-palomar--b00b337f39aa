module

public import SFLean.Full.Torus.Events
public import SFLean.Full.ThermalLocal.Vocabulary
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section
open Set
open scoped BigOperators
namespace SFLean.Full.W.LTX082
open Defs.Paths

theorem diameter_sup_eq (z : Time → R3) (f : Time → Time) (A : Set Time)
    (hf : range f = A) (g : C(Time × Time, ℝ))
    (hg : ∀ u v, g (u,v) = ‖z (f u)-z (f v)‖) :
    sSup {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u-z v‖} = ‖g‖ := by
  have hmem (u v : Time) :
      ‖z (f u)-z (f v)‖ ∈ {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u-z v‖} :=
    ⟨f u, hf ▸ mem_range_self u, f v, hf ▸ mem_range_self v, rfl⟩
  have hb : BddAbove {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u-z v‖} := by
    refine ⟨‖g‖, ?_⟩
    rintro d ⟨u,hu,v,hv,rfl⟩
    obtain ⟨u,rfl⟩ := hf.symm ▸ hu
    obtain ⟨v,rfl⟩ := hf.symm ▸ hv
    rw [← hg]
    exact (le_abs_self _).trans (g.norm_coe_le_norm (u,v))
  apply le_antisymm
  · apply csSup_le ⟨_, hmem zeroTime zeroTime⟩
    rintro d ⟨u,hu,v,hv,rfl⟩
    obtain ⟨u,rfl⟩ := hf.symm ▸ hu
    obtain ⟨v,rfl⟩ := hf.symm ▸ hv
    rw [← hg]
    exact (le_abs_self _).trans (g.norm_coe_le_norm (u,v))
  · apply (g.norm_le_of_nonempty).mpr
    rintro ⟨u,v⟩
    rw [hg, norm_norm]
    exact le_csSup hb (hmem u v)

theorem interval_zero_one (s : Time) :
    ThermalLocal.interval zeroTime oneTime s = s := by
  apply Subtype.ext
  simp [ThermalLocal.interval, zeroTime, oneTime]

theorem interval_range (a b : Time) (hab : a ≤ b) :
    range (ThermalLocal.interval a b) = Icc a b := by
  apply Subset.antisymm
  · rintro _ ⟨s,rfl⟩
    change a.val ≤ (1-s.val)*a.val+s.val*b.val ∧
      (1-s.val)*a.val+s.val*b.val ≤ b.val
    have hab' : a.val ≤ b.val := hab
    constructor <;> nlinarith [s.property.1, s.property.2]
  · have hc : Continuous (ThermalLocal.interval a b) := by
      unfold ThermalLocal.interval
      fun_prop
    have h0 : ThermalLocal.interval a b zeroTime = a := by
      apply Subtype.ext
      simp [ThermalLocal.interval, zeroTime]
    have h1 : ThermalLocal.interval a b oneTime = b := by
      apply Subtype.ext
      simp [ThermalLocal.interval, oneTime]
    simpa only [h0,h1] using intermediate_value_univ zeroTime oneTime hc

theorem euclideanDiameterMap_apply (a b u v : Time) (z : C(Time,R3)) :
    ThermalLocal.euclideanDiameterMap a b z (u,v) =
      ‖z (ThermalLocal.interval a b u)-z (ThermalLocal.interval a b v)‖ := by
  simp [ThermalLocal.euclideanDiameterMap, EuclideanSpace.norm_eq,
    Real.norm_eq_abs, sq_abs]

theorem diameterOn_interval (p : Torus.SlabParams) (ω : Torus.RowPath p)
    (a b : Time) (hab : a ≤ b) :
    Torus.diameterOn p ω (Icc a b) = ThermalLocal.liftedDiameter (Torus.side p) a b ω := by
  exact diameter_sup_eq (Torus.lift p ω) (ThermalLocal.interval a b) (Icc a b)
    (interval_range a b hab) (ThermalLocal.euclideanDiameterMap a b (Torus.lift p ω))
    (fun u v => euclideanDiameterMap_apply a b u v _)

theorem diameterOn_univ (p : Torus.SlabParams) (ω : Torus.RowPath p) :
    Torus.diameterOn p ω univ =
      ThermalLocal.liftedDiameter (Torus.side p) zeroTime oneTime ω := by
  have he : Icc zeroTime oneTime = (univ : Set Time) := by
    ext s
    exact iff_of_true ⟨s.property.1, s.property.2⟩ (mem_univ s)
  rw [← he]
  exact diameterOn_interval p ω _ _ zero_le_one

theorem meshTime_range (p : Torus.SlabParams) (j : Fin (2*Torus.mt p)) :
    range (ThermalLocal.meshTime j) = Torus.meshWindow p j.val := by
  have hq : (0:ℝ) < 2*Torus.mt p := by exact_mod_cast j.pos
  apply Subset.antisymm
  · rintro _ ⟨s,rfl⟩
    dsimp [ThermalLocal.meshTime, Torus.meshWindow]
    push_cast
    constructor
    · exact (div_le_div_iff_of_pos_right hq).mpr (by linarith [s.property.1])
    · apply (div_le_div_iff_of_pos_right hq).mpr
      linarith [s.property.2]
  · intro s hs
    have hc : Continuous (ThermalLocal.meshTime j) := by
      unfold ThermalLocal.meshTime
      fun_prop
    apply intermediate_value_univ zeroTime oneTime hc
    change (ThermalLocal.meshTime j zeroTime).val ≤ s.val ∧
      s.val ≤ (ThermalLocal.meshTime j oneTime).val
    simpa [ThermalLocal.meshTime, Torus.meshWindow, zeroTime, oneTime, Nat.cast_add,
      Nat.cast_mul] using hs

theorem diameterOn_mesh (p : Torus.SlabParams) (ω : Torus.RowPath p)
    (j : Fin (2*Torus.mt p)) :
    Torus.diameterOn p ω (Torus.meshWindow p j.val) =
      ThermalLocal.euclideanDiameter zeroTime oneTime
        (ThermalLocal.meshLift j (Torus.lift p ω)) := by
  apply diameter_sup_eq (Torus.lift p ω) (ThermalLocal.meshTime j) _
    (meshTime_range p j)
  intro u v
  rw [euclideanDiameterMap_apply, interval_zero_one, interval_zero_one]
  rfl

theorem firstWindow_eq (p : Torus.SlabParams) (hD : 0 < Torus.D p) :
    Torus.firstWindow p = Icc zeroTime
      (ThermalLocal.clampTime ((Torus.D p)⁻¹/(2*p.t.val))) := by
  have ht := p.t.property
  have hh : 0 ≤ (Torus.D p)⁻¹/(2*p.t.val) := by positivity
  ext s
  change (s.val ≤ (Torus.D p)⁻¹/(2*p.t.val)) ↔
    (0 ≤ s.val ∧ s.val ≤ min 1 (max 0 ((Torus.D p)⁻¹/(2*p.t.val))))
  rw [max_eq_right hh, le_min_iff]
  simp only [s.property.1, s.property.2, true_and]

theorem lastWindow_eq (p : Torus.SlabParams) (hD : 0 < Torus.D p) :
    Torus.lastWindow p = Icc
      (ThermalLocal.reverse (ThermalLocal.clampTime ((Torus.D p)⁻¹/(2*p.t.val))))
      oneTime := by
  have ht := p.t.property
  have hh : 0 ≤ (Torus.D p)⁻¹/(2*p.t.val) := by positivity
  ext s
  change (1-(Torus.D p)⁻¹/(2*p.t.val) ≤ s.val) ↔
    (1-min 1 (max 0 ((Torus.D p)⁻¹/(2*p.t.val))) ≤ s.val ∧ s.val ≤ 1)
  rw [max_eq_right hh]
  constructor
  · intro hs
    refine ⟨?_,s.property.2⟩
    rcases le_total ((Torus.D p)⁻¹/(2*p.t.val)) 1 with h | h
    · simpa only [min_eq_right h] using hs
    · simp only [min_eq_left h, sub_self, s.property.1]
  · rintro ⟨hs,_⟩
    exact (sub_le_sub_left (min_le_right _ _) 1).trans hs

end SFLean.Full.W.LTX082
