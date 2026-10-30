module

public import SFLean.Proofs.Surgery.A10_Bounds
public import SFLean.Proofs.Surgery.A10_Zero
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 7.14, Steps 4–6: deterministic same-group bound

Writer A splits A_* = 0 first. When the skeleton encounter count is also
zero, exact separated-route cancellation applies. Otherwise the finite
routing-list estimate and the Step 6 scalar inequality apply.
-/
noncomputable section
open Finset
open scoped Classical
namespace SFLean.Surgery
variable {I J Cell Grp Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp]

namespace A10
variable {G : CellGeom Cell} {D : RowData I J Cell Grp} {RM : RouteMap G Skel}

lemma sum_le_exp (hgeom : GeomLaws G) (hrow : RowLaws D) (ha : H5a D RM)
    (hlabels : LemSurgeryLabelsStatement G D RM) (hstable : IndicatorStabilityStatement G D RM)
    {R Rc : ℕ} {Gcost lam η εmax crec Cch : ℝ} (hR : 1 ≤ R) (hG : 1 ≤ Gcost)
    (hlam : 1 ≤ lam) (hη : 0 ≤ η) (hη' : η ≤ 1/2) (hM : (D.M : ℝ) ≤ lam*D.mstar)
    (hC : 0 ≤ Cch) (hrec : Real.log 4 + Cch*εmax ≤ crec)
    (hε : epsilon D.mstar Gcost lam η ≤ εmax)
    (a : Grp) (σ : I ≃ J) (Γ Γ' : Skel)
    (hc : H5c RM R Rc Cch Γ Γ' (vuln D a σ) (bad D a σ)) :
    (∑ γ : ActiveRoute G D, ∑ γ' : ActiveRoute G D,
      routeSigma D RM R Gcost η a γ.toRoute γ'.toRoute σ Γ Γ') ≤
      2 * Real.exp (εmax*encounter G R (RM.skelCells Γ) (RM.skelCells Γ') +
        crec*Astar RM Rc (vuln D a σ) Γ Γ') := by
  let J₀ := encounter G R (RM.skelCells Γ) (RM.skelCells Γ')
  let A := Astar RM Rc (vuln D a σ) Γ Γ'
  let ε := epsilon D.mstar Gcost lam η
  have hsum := sum_pair_envelope (D := D)
    (routeList RM (vuln D a σ) (bad D a σ) Γ Γ')
    (2 * Real.exp (ε * (J₀ + Cch*A))) (by positivity)
    (fun γ γ' => routeSigma D RM R Gcost η a γ.toRoute γ'.toRoute σ Γ Γ')
    (sigma_envelope hgeom hrow ha hlabels hstable hR hG hlam hη hη' hM a σ Γ Γ' hc)
  have hcard : ((routeList RM (vuln D a σ) (bad D a σ) Γ Γ').card : ℝ) ≤ (4 : ℝ)^A := by
    exact_mod_cast hc.1
  have he : (A : ℝ)*Real.log 4 + ε*((J₀ : ℝ)+Cch*A) ≤ εmax*J₀+crec*A := by
    have hbase : 0 ≤ (J₀ : ℝ)+Cch*A := by positivity
    have h₁ := mul_le_mul_of_nonneg_right hε hbase
    have h₂ := mul_le_mul_of_nonneg_right hrec (Nat.cast_nonneg A : (0 : ℝ) ≤ A)
    dsimp [ε]
    nlinarith only [h₁, h₂]
  calc
    _ ≤ ((routeList RM (vuln D a σ) (bad D a σ) Γ Γ').card : ℝ) *
        (2 * Real.exp (ε*((J₀ : ℝ)+Cch*A))) := hsum
    _ ≤ (4 : ℝ)^A * (2 * Real.exp (ε*((J₀ : ℝ)+Cch*A))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * Real.exp ((A : ℝ)*Real.log 4 + ε*((J₀ : ℝ)+Cch*A)) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      ring
    _ ≤ 2 * Real.exp (εmax*J₀+crec*A) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)

lemma step_six (hscalar : ScalarEstimatesStatement) {εmax crec x : ℝ}
    (hpos : 0 < epsilon0 εmax crec) (hx : epsilon0 εmax crec ≤ x) :
    2 * Real.exp x ≤ sameGroupFactor εmax crec * (Real.exp (2*x)-1) := by
  obtain ⟨hd, he⟩ := hscalar.2.2.2 (epsilon0 εmax crec) x hpos hx
  unfold sameGroupFactor
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).2
  nlinarith only [he]

end A10

/-- Theorem 7.14, Steps 4–6, with the frozen contract's own dependency inputs. -/
theorem node_a10 (G : CellGeom Cell) (D : RowData I J Cell Grp) (RM : RouteMap G Skel) :
    NodeA10Statement G D RM := by
  intro hexact _hshared hlabels hstable hscalar hgeom hrow ha
  intro R Rc Gcost lam η εmax crec Cch hR _hRc hG hlam hM hη hη' hεmax hC hrec hε
  intro a σ Γ Γ' hc
  have hcrec : 0 < crec := by
    have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hmul : 0 ≤ Cch*εmax := mul_nonneg hC hεmax.le
    linarith
  have hpos : 0 < epsilon0 εmax crec := lt_min hεmax hcrec
  refine ⟨hpos, ?_⟩
  let J₀ := encounter G R (RM.skelCells Γ) (RM.skelCells Γ')
  let A := Astar RM Rc (vuln D a σ) Γ Γ'
  let X := εmax*(J₀ : ℝ)+crec*A
  have hbound := A10.sum_le_exp hgeom hrow ha hlabels hstable hR hG hlam hη hη' hM
    hC hrec hε a σ Γ Γ' hc
  have hfinish (hx : epsilon0 εmax crec ≤ X) :
      2*Real.exp X ≤ sameGroupFactor εmax crec *
        (Real.exp (2*εmax*J₀+2*crec*A)-1) := by
    have heq : 2*εmax*(J₀ : ℝ)+2*crec*A = 2*X := by dsimp [X]; ring
    rw [heq]
    exact A10.step_six hscalar hpos hx
  by_cases hA : A = 0
  · by_cases hJ : J₀ = 0
    · have hz : (∑ γ : ActiveRoute G D, ∑ γ' : ActiveRoute G D,
          routeSigma D RM R Gcost η a γ.toRoute γ'.toRoute σ Γ Γ') = 0 := by
        apply Finset.sum_eq_zero
        intro γ _
        apply Finset.sum_eq_zero
        intro γ' _
        exact A10.sigma_zero hgeom hexact hstable hR Gcost η Cch a σ Γ Γ' hc hA hJ γ γ'
      rw [hz]
      change 0 ≤ sameGroupFactor εmax crec * (Real.exp (2*εmax*J₀+2*crec*A)-1)
      simp [hA, hJ]
    · have hJreal : (1 : ℝ) ≤ J₀ := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hJ)
      have hx : epsilon0 εmax crec ≤ X := by
        have hm := mul_le_mul_of_nonneg_left hJreal hεmax.le
        dsimp [X]
        rw [hA, Nat.cast_zero, mul_zero, add_zero]
        exact (min_le_left εmax crec).trans (by simpa using hm)
      exact hbound.trans (hfinish hx)
  · have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hA)
    have hx : epsilon0 εmax crec ≤ X := by
      have hm := mul_le_mul_of_nonneg_left hAreal hcrec.le
      have hj : 0 ≤ εmax*(J₀ : ℝ) := mul_nonneg hεmax.le (Nat.cast_nonneg _)
      exact (min_le_right εmax crec).trans (by dsimp [X]; nlinarith only [hm, hj])
    exact hbound.trans (hfinish hx)

end SFLean.Surgery
