module

public import SFLean.Full.Contrib.CMM.TraceLeaves
public import SFLean.W.CMM.Shared

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CMM
open Thermal.Slab

theorem occupation_payment (a : Application) (_ha : a.Valid) (Ci C : ℝ)
    (_hCi : 0 ≤ Ci) (hremove : RemovalStatement a.q Ci)
    (hgap : GapPaymentStatement a.constants a.q Ci)
    (hW : boundedField a.q.geometry (field a))
    (hpay : MarkedCanonicalPaymentStatement a.constants a.q Ci)
    (hfield : ∀ J, J ≤ a.q.N → fieldPartition a.q J (field a) ≤
      ENNReal.ofReal (Real.exp ((beta a.q/delta a.q)*
        C*density a.q*a.sites.card*finiteEta a.constants a.q a.event a.lam a.nstar))*
        partitionAt a.q.geometry J (radius a.q) (beta a.q)) :
    coloredPartition a.constants a.q a.event a.lam (a.sites) a.nstar /
        partition a.q ≤
      ENNReal.ofReal (Real.exp ((beta a.q/delta a.q)*
        C*density a.q*a.sites.card*finiteEta a.constants a.q a.event a.lam a.nstar))*
        ∏ n : Fin (a.nstar+1), idealGrand a.constants a.q (a.sites) n := by
  let q := a.q
  let B := ENNReal.ofReal (Real.exp ((beta q/delta q)*C*density a.q*a.sites.card*
    finiteEta a.constants q a.event a.lam a.nstar))
  let F (n : Fin (a.nstar+1)) (j : ℕ) :=
    idealCanonical q.geometry (a.sites) n j (beta q) (gap a.constants q n/2) (fun _ => 0)
  have hsector (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (ho : occupationTotal a o ≤ a.q.N) :
      (fieldPartition q (a.q.N-occupationTotal a o) (field a) *
        ∏ n : Fin (a.nstar+1), idealCanonical q.geometry (a.sites) n (o n)
          (beta q) (gap a.constants q n) (field a)) / partition q ≤ B*∏ n, F n (o n) := by
    have hJ : a.q.N-occupationTotal a o ≤ a.q.N := Nat.sub_le _ _
    have he : ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*((q.N:ℝ)-((a.q.N-occupationTotal a o : ℕ):ℝ)))) =
        ∏ n : Fin (a.nstar+1), ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*(o n))) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
      congr 2
      change beta q*Ci*q.alpha*((a.q.N:ℝ)-((a.q.N-occupationTotal a o : ℕ):ℝ)) = _
      rw [Nat.cast_sub ho, sub_sub_cancel]
      simp [occupationTotal, Nat.cast_sum, Finset.mul_sum]
    calc
      _ = (fieldPartition q (a.q.N-occupationTotal a o) (field a)/partition q) *
          ∏ n : Fin (a.nstar+1), idealCanonical q.geometry (a.sites) n (o n)
            (beta q) (gap a.constants q n) (field a) := by simp only [div_eq_mul_inv]; ac_rfl
      _ ≤ (B*(partitionAt q.geometry (a.q.N-occupationTotal a o) (radius q) (beta q)/partition q)) *
          ∏ n : Fin (a.nstar+1), idealCanonical q.geometry (a.sites) n (o n)
            (beta q) (gap a.constants q n) (field a) := by
        apply mul_le_mul_left
        simpa only [B, q, div_eq_mul_inv, mul_assoc] using
          mul_le_mul_left (hfield _ hJ) (partition q)⁻¹
      _ ≤ (B*ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*((q.N:ℝ)-((a.q.N-occupationTotal a o : ℕ):ℝ))))) *
          ∏ n : Fin (a.nstar+1), idealCanonical q.geometry (a.sites) n (o n)
            (beta q) (gap a.constants q n) (field a) := by gcongr; exact hremove _ hJ
      _ = B*∏ n : Fin (a.nstar+1),
          (ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*(o n))) *
            idealCanonical q.geometry (a.sites) n (o n) (beta q) (gap a.constants q n) (field a)) := by
        rw [he, Finset.prod_mul_distrib, mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_right
        apply Finset.prod_le_prod
        intro n _
        exact hpay (a.sites) n (o n) (field a) hW hgap
  calc
    _ ≤ ∑ o : Fin (a.nstar+1) → Fin (a.q.N+1), B*∏ n, F n (o n) := by
      unfold coloredPartition
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro o _
      change (if occupationTotal a o ≤ a.q.N then _ else 0)/partition q ≤ _
      split_ifs with ho
      · exact hsector o ho
      · simp
    _ = B*∏ n : Fin (a.nstar+1), ∑ j : Fin (a.q.N+1), F n j := by
      rw [← Finset.mul_sum, Fintype.prod_sum]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply Finset.prod_le_prod
      intro n _
      rw [Fin.sum_univ_eq_sum_range]
      exact ENNReal.sum_le_tsum _

theorem ideal_bound (hheat : AuxiliaryHeatTraceStatement) (hcanonical : CanonicalCycleStatement)
    (hindex : CycleIndexStatement) (hexp : GrandExponentialStatement)
    (hseries : CycleSeriesBoundStatement) :
    ∃ Cmin : ℝ, 0 < Cmin ∧ ∀ C, Cmin ≤ C → ∀ a : Application, a.Valid → ∀ n,
      1 ≤ beta a.q*gap a.constants a.q n/2 →
      idealGrand a.constants a.q (a.sites) n ≤ ENNReal.ofReal (Real.exp
        (C*a.sites.card*((n:ℝ)+1)^3*(heatCorrection a.q.geometry+a.q.T^(3/2:ℝ))*
          Real.exp (-(a.constants.m0+n)/(2*delta a.q*a.q.T)))) := by
  obtain ⟨Cmin, hCmin, hbound⟩ := hseries hheat
  refine ⟨Cmin, hCmin, ?_⟩
  intro C hC a ha n hgap
  obtain ⟨hs, hb⟩ := hbound C hC a ha n hgap
  rw [hexp a ha n (hindex hheat hcanonical a ha n) hs]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hb)

theorem colored_ratio (a : Application) (ha : a.Valid) (C : ℝ) (hC : 0 ≤ C)
    (hthermal : ThermalInputsStatement a.s a.constants C a.q)
    (hW : boundedField a.q.geometry (field a))
    (hpay : ∀ Ci : ℝ, 0 ≤ Ci → MarkedCanonicalPaymentStatement a.constants a.q Ci)
    (hfield : ∀ J, J ≤ a.q.N → fieldPartition a.q J (field a) ≤
      ENNReal.ofReal (Real.exp ((beta a.q/delta a.q)*
        C*density a.q*a.sites.card*finiteEta a.constants a.q a.event a.lam a.nstar))*
        partitionAt a.q.geometry J (radius a.q) (beta a.q))
    (hideal : ∀ n : ℕ, 1 ≤ beta a.q*gap a.constants a.q n/2 →
      idealGrand a.constants a.q (a.sites) n ≤ ENNReal.ofReal (Real.exp
        (C*a.sites.card*((n:ℝ)+1)^3*(heatCorrection a.q.geometry+a.q.T^(3/2:ℝ))*
          Real.exp (-(a.constants.m0+n)/(2*delta a.q*a.q.T)))))
    {C0 : ℝ} (hsmall : smallness a.constants a.q a.event a.lam C0) :
    coloredPartition a.constants a.q a.event a.lam (a.sites) a.nstar /
      partition a.q ≤
        ENNReal.ofReal (Real.exp (ratioCost a.constants a.q a.event a.lam C (a.sites))) := by
  have hv := ha
  obtain ⟨hk, hq, halpha, hscale, hf, hA, hlat, hlam, hZ⟩ := hv
  obtain ⟨_, _, Ci, hCi, hgap, hremove⟩ := hthermal
  have hgapPay := gapPayment a.s a.constants a.q Ci hk.2.2.1 hCi
    halpha hgap (SFLean.Full.W.CMM.time_pos a ha) hq.2.2.2.2.2.2.2.1 (SFLean.Full.W.CMM.temperature_pos a ha) hq.2.2.2.2.2.2.2.2
  have hp := occupation_payment a ha Ci C hCi hremove hgapPay hW (hpay Ci hCi) hfield
  let f (n : ℕ) : ℝ := ((n:ℝ)+1)^3*
    Real.exp (-(a.constants.m0+n)/(2*delta a.q*a.q.T))
  let M : ℝ := C*a.sites.card*(heatCorrection a.q.geometry+a.q.T^(3/2:ℝ))
  have hM : 0 ≤ M := by
    have hh : 0 ≤ heatCorrection a.q.geometry := by
      cases a.q.geometry with
      | torus L => exact inv_nonneg.mpr (pow_pos L.property 3).le
      | container U => exact le_rfl
    exact mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _))
      (add_nonneg hh (Real.rpow_nonneg (SFLean.Full.W.CMM.temperature_pos a ha).le _))
  have hsum := SFLean.Full.W.CMM.GapSummabilityStatement_holds _ hq a.constants hk
  have hfinite : (∑ n : Fin (a.nstar+1), f n) ≤ gapSum a.constants a.q := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hsum.sum_le_tsum _ (fun _ _ => by dsimp [f]; positivity)
  have hgrand : (∏ n : Fin (a.nstar+1), idealGrand a.constants a.q (a.sites) n) ≤
      ENNReal.ofReal (Real.exp (M*gapSum a.constants a.q)) := by
    calc
      _ ≤ ∏ n : Fin (a.nstar+1), ENNReal.ofReal (Real.exp (M*f n)) := by
        apply Finset.prod_le_prod
        intro n _
        convert hideal n (hgapPay n).2 using 1
        congr 2
        dsimp [M, f]
        ring
      _ = ENNReal.ofReal (Real.exp (M*∑ n : Fin (a.nstar+1), f n)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
          ← Real.exp_sum, Finset.mul_sum]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hfinite hM))
  have hlam' : 0 ≤ a.lam := hlam.le
  have hCk : 0 ≤ a.constants.C := hk.1.le
  have hirr : 0 ≤ a.constants.Cirregular a.q.t := (hk.2.2.2 _ (SFLean.Full.W.CMM.time_pos a ha)).le
  have hD : 0 ≤ density a.q := Fix2.THM2.density_nonneg _
  have heps : 0 ≤ Thermal.Slab.epsilon a.constants a.q a.event := by
    cases a.event <;> dsimp only [Thermal.Slab.epsilon] <;> positivity
  have hEta (n : ℕ) : 0 ≤ ((n:ℝ)+1)^3*eta a.constants a.q a.event a.lam n := by
    unfold eta ell markFactor rareFactor
    positivity
  have hEtaFin : finiteEta a.constants a.q a.event a.lam a.nstar ≤
      weightedEta a.constants a.q a.event a.lam := hsmall.2.1.sum_le_tsum _ (fun n _ => hEta n)
  have ht : 0 < delta a.q := by
    change 0 < 2*a.q.t
    exact mul_pos (by norm_num) (SFLean.Full.W.CMM.time_pos a ha)
  have hcoef : 0 ≤ (beta a.q/delta a.q)*C*
      density a.q*a.sites.card := by
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg (inv_pos.mpr (SFLean.Full.W.CMM.temperature_pos a ha)).le ht.le) hC)
      (Fix2.THM2.density_nonneg a.q)) (Nat.cast_nonneg _)
  apply hp.trans
  apply (mul_le_mul_right hgrand _).trans
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (beta a.q/delta a.q)*C*density a.q*a.sites.card*
        weightedEta a.constants a.q a.event a.lam + M*gapSum a.constants a.q :=
      add_le_add (mul_le_mul_of_nonneg_left hEtaFin hcoef) le_rfl
    _ = _ := by
      rfl

end SFLean.Full.Contrib.CMM
