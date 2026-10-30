module

public import SFLean.W.ARM24.JensenTrace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.ARM24
open SFLean.Full.Thermal.Energy

theorem partition_of_basis {p : Parameters} {n : ℕ} (hn : 0 < n)
    (hsector : nonzeroSector p.geometry (radius p) n)
    (d : ThermalData p.geometry) (hd : MinmaxBasisStatement p d) :
    partition p n (fun _ => 0) = ∑' i, ENNReal.ofReal
      (Real.exp (-fieldEnergy (fun _ => 0) (d.eigenjet n (fun _ => 0) i)/p.T)) := by
  obtain ⟨hlevel, hweak, hon, _⟩ := hd n hn hsector (fun _ => 0) boundedField_zero
  rw [partition, ite_eq_right (ne_of_gt hn)]
  apply tsum_congr
  intro i
  have he := energy_of_weak (hon.norm_eq_one i) ((hweak i).2 _ (hweak i).1)
  rw [he]
  simp only [heatWeight, (hlevel i).2, (hlevel i).1, ↓reduceIte]

theorem FrameTraceStatement_holds : SFLean.Full.Contrib.ARM.FrameTraceStatement := by
  intro hexp hmin q hq hbasisOld _ n E v hbasis f Cins Cframe _ hbound henergy
  obtain ⟨d, hd⟩ := hbasisOld
  have hdist : distinguishedPartition (SFLean.Full.Contrib.ARM.energyParameters q)
      (n+1) (fun _ => 0) =
      ∑' r, ENNReal.ofReal (Real.exp
        (-E r/(SFLean.Full.Contrib.ARM.energyParameters q).T)) := by
    simp only [distinguishedPartition, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      ↓reduceIte]
    apply tsum_congr
    intro r
    change heatWeight (SFLean.Full.Contrib.ARM.energyParameters q).T
      (minmaxOn (distinguishedDomain (SFLean.Full.Contrib.ARM.energyParameters q).geometry
        (radius (SFLean.Full.Contrib.ARM.energyParameters q)) n) (fieldEnergy (fun _ => 0)) r) = _
    rw [hmin q hq n E v hbasis r]
    simp only [heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]
  unfold InsertionFrameTraceStatement
  rw [hdist]
  change ENNReal.ofReal (f.frequencies.card : ℝ) *
      ENNReal.ofReal (Real.exp (-(Cins*(SFLean.Full.Contrib.ARM.energyParameters q).alpha+1) /
        (SFLean.Full.Contrib.ARM.energyParameters q).T)) *
      partition (SFLean.Full.Contrib.ARM.energyParameters q) n (fun _ => 0) ≤ _
  by_cases hn : n = 0
  · subst n
    let u : Unit → Jet (SFLean.Full.Contrib.ARM.energyParameters q).geometry 0 :=
      fun _ => SFLean.Full.W.THW025.vacuumJet _
    have hon : Orthonormal ℂ (fun i => (u i).1) := by
      apply orthonormal_subsingleton_iff.mpr
      intro i
      exact SFLean.Full.W.THW025.vacuumJet_norm _
    have hu (i : Unit) : u i ∈ formDomain
        (SFLean.Full.Contrib.ARM.energyParameters q).geometry
        (radius (SFLean.Full.Contrib.ARM.energyParameters q)) 0 univ true :=
      SFLean.Full.W.THW025.vacuumJet_formDomain _ _ _ _
    have hvac (i : Unit) : fieldEnergy (fun _ => 0) (u i) = 0 := by
      simp [fieldEnergy, potential, particleSum, SFLean.Full.W.THW025.kinetic_zero]
    have hf := frame_trace_family hq hbasis hexp f Cins Cframe hbound henergy u hu hon
    simpa only [hvac, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one,
      tsum_fintype, Fintype.sum_unique, mul_one, partition_vacuum] using hf
  · by_cases hsector : nonzeroSector (SFLean.Full.Contrib.ARM.energyParameters q).geometry
        (radius (SFLean.Full.Contrib.ARM.energyParameters q)) n
    · have hspec := hd n (Nat.pos_of_ne_zero hn) hsector (fun _ => 0) boundedField_zero
      rw [partition_of_basis (Nat.pos_of_ne_zero hn) hsector d hd]
      exact frame_trace_family hq hbasis hexp f Cins Cframe hbound henergy
        (d.eigenjet n (fun _ => 0)) (fun i => (hspec.2.1 i).1) hspec.2.2.1
    · rw [partition_zero_of_empty _ hn hsector, mul_zero]
      exact zero_le

end SFLean.Full.W.ARM24
