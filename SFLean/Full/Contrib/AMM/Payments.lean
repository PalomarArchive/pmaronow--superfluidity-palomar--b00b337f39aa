module

public import SFLean.Full.Contrib.AMM.TraceLeaves
public import SFLean.W.AMM.Easy

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AMM
open Thermal.Slab

theorem occupation_payment (a : Application) (ha : a.Valid) (Ci C : ℝ)
    (hCi : 0 ≤ Ci) (hremove : RemovalStatement (SUPT.native a.q) Ci)
    (hgap : GapPaymentStatement a.k (SUPT.native a.q) Ci)
    (hW : boundedField (SUPT.native a.q).geometry (field a))
    (hpay : MarkedCanonicalPaymentStatement a.k (SUPT.native a.q) Ci)
    (hfield : ∀ J, J ≤ a.q.N → fieldPartition (SUPT.native a.q) J (field a) ≤
      ENNReal.ofReal (Real.exp ((beta (SUPT.native a.q)/delta (SUPT.native a.q))*
        C*SUPT.density a.q*a.A.card*finiteEta a.k (SUPT.native a.q) a.E a.lam a.nstar))*
        partitionAt (SUPT.native a.q).geometry J (radius (SUPT.native a.q)) (beta (SUPT.native a.q))) :
    coloredPartition a.k (SUPT.native a.q) a.E a.lam (sites a.q a.A) a.nstar /
        partition (SUPT.native a.q) ≤
      ENNReal.ofReal (Real.exp ((beta (SUPT.native a.q)/delta (SUPT.native a.q))*
        C*SUPT.density a.q*a.A.card*finiteEta a.k (SUPT.native a.q) a.E a.lam a.nstar))*
        ∏ n : Fin (a.nstar+1), idealGrand a.k (SUPT.native a.q) (sites a.q a.A) n := by
  let q := SUPT.native a.q
  let B := ENNReal.ofReal (Real.exp ((beta q/delta q)*C*SUPT.density a.q*a.A.card*
    finiteEta a.k q a.E a.lam a.nstar))
  let F (n : Fin (a.nstar+1)) (j : ℕ) :=
    idealCanonical q.geometry (sites a.q a.A) n j (beta q) (gap a.k q n/2) (fun _ => 0)
  have hsector (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (ho : occupationTotal a o ≤ a.q.N) :
      (fieldPartition q (a.q.N-occupationTotal a o) (field a) *
        ∏ n : Fin (a.nstar+1), idealCanonical q.geometry (sites a.q a.A) n (o n)
          (beta q) (gap a.k q n) (field a)) / partition q ≤ B*∏ n, F n (o n) := by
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
          ∏ n : Fin (a.nstar+1), idealCanonical q.geometry (sites a.q a.A) n (o n)
            (beta q) (gap a.k q n) (field a) := by simp only [div_eq_mul_inv]; ac_rfl
      _ ≤ (B*(partitionAt q.geometry (a.q.N-occupationTotal a o) (radius q) (beta q)/partition q)) *
          ∏ n : Fin (a.nstar+1), idealCanonical q.geometry (sites a.q a.A) n (o n)
            (beta q) (gap a.k q n) (field a) := by
        apply mul_le_mul_left
        simpa only [B, q, div_eq_mul_inv, mul_assoc] using
          mul_le_mul_left (hfield _ hJ) (partition q)⁻¹
      _ ≤ (B*ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*((q.N:ℝ)-((a.q.N-occupationTotal a o : ℕ):ℝ))))) *
          ∏ n : Fin (a.nstar+1), idealCanonical q.geometry (sites a.q a.A) n (o n)
            (beta q) (gap a.k q n) (field a) := by gcongr; exact hremove _ hJ
      _ = B*∏ n : Fin (a.nstar+1),
          (ENNReal.ofReal (Real.exp (beta q*Ci*q.alpha*(o n))) *
            idealCanonical q.geometry (sites a.q a.A) n (o n) (beta q) (gap a.k q n) (field a)) := by
        rw [he, Finset.prod_mul_distrib, mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_right
        apply Finset.prod_le_prod
        intro n _
        exact hpay (sites a.q a.A) n (o n) (field a) hW hgap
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
      1 ≤ beta (SUPT.native a.q)*gap a.k (SUPT.native a.q) n/2 →
      idealGrand a.k (SUPT.native a.q) (sites a.q a.A) n ≤ ENNReal.ofReal (Real.exp
        (C*a.A.card*((n:ℝ)+1)^3*(heatCorrection (SUPT.native a.q).geometry+a.q.T.val^(3/2:ℝ))*
          Real.exp (-(a.k.m0+n)/(2*delta (SUPT.native a.q)*a.q.T.val)))) := by
  obtain ⟨Cmin, hCmin, hbound⟩ := hseries hheat
  refine ⟨Cmin, hCmin, ?_⟩
  intro C hC a ha n hgap
  obtain ⟨hs, hb⟩ := hbound C hC a ha n hgap
  rw [hexp a ha n (hindex hheat hcanonical a ha n) hs]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hb)

theorem colored_ratio (a : Application) (ha : a.Valid) (C : ℝ) (hC : 0 ≤ C)
    (hthermal : ThermalInputsStatement (SUPT.spatial a.s) a.k C (SUPT.native a.q))
    (hW : boundedField (SUPT.native a.q).geometry (field a))
    (hpay : ∀ Ci : ℝ, 0 ≤ Ci → MarkedCanonicalPaymentStatement a.k (SUPT.native a.q) Ci)
    (hfield : ∀ J, J ≤ a.q.N → fieldPartition (SUPT.native a.q) J (field a) ≤
      ENNReal.ofReal (Real.exp ((beta (SUPT.native a.q)/delta (SUPT.native a.q))*
        C*SUPT.density a.q*a.A.card*finiteEta a.k (SUPT.native a.q) a.E a.lam a.nstar))*
        partitionAt (SUPT.native a.q).geometry J (radius (SUPT.native a.q)) (beta (SUPT.native a.q)))
    (hideal : ∀ n : ℕ, 1 ≤ beta (SUPT.native a.q)*gap a.k (SUPT.native a.q) n/2 →
      idealGrand a.k (SUPT.native a.q) (sites a.q a.A) n ≤ ENNReal.ofReal (Real.exp
        (C*a.A.card*((n:ℝ)+1)^3*(heatCorrection (SUPT.native a.q).geometry+a.q.T.val^(3/2:ℝ))*
          Real.exp (-(a.k.m0+n)/(2*delta (SUPT.native a.q)*a.q.T.val)))))
    {C0 : ℝ} (hsmall : smallness a.k (SUPT.native a.q) a.E a.lam C0) :
    coloredPartition a.k (SUPT.native a.q) a.E a.lam (sites a.q a.A) a.nstar /
      partition (SUPT.native a.q) ≤
        ENNReal.ofReal (Real.exp (ratioCost a.k (SUPT.native a.q) a.E a.lam C (sites a.q a.A))) := by
  obtain ⟨hk, hq, halpha, hscale, hf, hA, hlat, hlam, hZ⟩ := ha.2.2
  obtain ⟨_, _, Ci, hCi, hgap, hremove⟩ := hthermal
  have hgapPay := gapPayment (SUPT.spatial a.s) a.k (SUPT.native a.q) Ci hk.2.2.1 hCi
    halpha hgap a.q.t.property hq.2.2.2.2.2.2.2.1 a.q.T.property hq.2.2.2.2.2.2.2.2
  have hp := occupation_payment a ha Ci C hCi hremove hgapPay hW (hpay Ci hCi) hfield
  let f (n : ℕ) : ℝ := ((n:ℝ)+1)^3*
    Real.exp (-(a.k.m0+n)/(2*delta (SUPT.native a.q)*a.q.T.val))
  let M : ℝ := C*a.A.card*(heatCorrection (SUPT.native a.q).geometry+a.q.T.val^(3/2:ℝ))
  have hM : 0 ≤ M := by
    have hh : 0 ≤ heatCorrection (SUPT.native a.q).geometry := by
      change 0 ≤ ((SUPT.length a.q).val^3)⁻¹
      exact inv_nonneg.mpr (pow_pos (SUPT.length a.q).property 3).le
    exact mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _))
      (add_nonneg hh (Real.rpow_nonneg a.q.T.property.le _))
  have hsum := SFLean.Full.W.AMM.GapSummabilityStatement_holds _ hq a.k hk
  have hfinite : (∑ n : Fin (a.nstar+1), f n) ≤ gapSum a.k (SUPT.native a.q) := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hsum.sum_le_tsum _ (fun _ _ => by dsimp [f]; positivity)
  have hgrand : (∏ n : Fin (a.nstar+1), idealGrand a.k (SUPT.native a.q) (sites a.q a.A) n) ≤
      ENNReal.ofReal (Real.exp (M*gapSum a.k (SUPT.native a.q))) := by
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
  have hCk : 0 ≤ a.k.C := hk.1.le
  have hirr : 0 ≤ a.k.Cirregular (SUPT.native a.q).t := (hk.2.2.2 _ a.q.t.property).le
  have hD : 0 ≤ density (SUPT.native a.q) := Fix2.THM2.density_nonneg _
  have heps : 0 ≤ Thermal.Slab.epsilon a.k (SUPT.native a.q) a.E := by
    cases a.E <;> dsimp only [Thermal.Slab.epsilon] <;> positivity
  have hEta (n : ℕ) : 0 ≤ ((n:ℝ)+1)^3*eta a.k (SUPT.native a.q) a.E a.lam n := by
    unfold eta ell markFactor rareFactor
    positivity
  have hEtaFin : finiteEta a.k (SUPT.native a.q) a.E a.lam a.nstar ≤
      weightedEta a.k (SUPT.native a.q) a.E a.lam := hsmall.2.1.sum_le_tsum _ (fun n _ => hEta n)
  have ht : 0 < delta (SUPT.native a.q) := by
    change 0 < 2*a.q.t.val
    exact mul_pos (by norm_num) a.q.t.property
  have hcoef : 0 ≤ (beta (SUPT.native a.q)/delta (SUPT.native a.q))*C*
      SUPT.density a.q*a.A.card := by
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg (inv_pos.mpr a.q.T.property).le ht.le) hC)
      (SUPT.density_pos a.q ha.2.1.2.1).le) (Nat.cast_nonneg _)
  apply hp.trans
  apply (mul_le_mul_right hgrand _).trans
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (beta (SUPT.native a.q)/delta (SUPT.native a.q))*C*SUPT.density a.q*a.A.card*
        weightedEta a.k (SUPT.native a.q) a.E a.lam + M*gapSum a.k (SUPT.native a.q) :=
      add_le_add (mul_le_mul_of_nonneg_left hEtaFin hcoef) le_rfl
    _ = _ := by
      simp only [ratioCost, SFLean.Full.W.AMM.sites_card, SUPT.native_density]
      dsimp [M]
      rfl

end SFLean.Full.Contrib.AMM
