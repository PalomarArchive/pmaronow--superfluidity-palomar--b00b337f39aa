module

public import SFLean.W.AMM27.Basic

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.AMM27
open SFLean.Full.Contrib SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab SFLean.Full.Defs.Paths

theorem neighborhood_count_le (g : Geometry) (A B : Finset Site) (n J : ℕ)
    (hcover : ∀ x ∈ neighborhood g A n, ∃ v ∈ B, inCell g v x) (X : Start J) :
    (∑ i : Fin J, (neighborhood g A n).indicator (fun _ => (1 : ℝ)) (X i)) ≤
      ∑ v ∈ B, (count g v X : ℝ) := by
  calc
    _ ≤ ∑ i : Fin J, ∑ v ∈ B, if inCell g v (X i) then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      have hn (v : Site) : (0 : ℝ) ≤ if inCell g v (X i) then 1 else 0 := by
        split_ifs <;> norm_num
      by_cases hx : X i ∈ neighborhood g A n
      · rw [indicator_of_mem hx]
        obtain ⟨v, hv, hi⟩ := hcover _ hx
        simpa only [ite_eq_left hi] using Finset.single_le_sum (fun w _ => hn w) hv
      · rw [indicator_of_notMem hx]
        exact Finset.sum_nonneg fun v _ => hn v
    _ = _ := by simp_rw [count_eq_sum]; rw [Finset.sum_comm]

theorem FieldExpectationStatement_holds : SFLean.Full.Contrib.AMM.FieldExpectationStatement := by
  intro hcover henv a ha C hthermal hfield J hJ u hu
  rcases ha.2.2 with ⟨_hk, hq, _ha, _hs, _hf, hA, hl, _hlam, _hZ⟩
  have hC0 : 0 ≤ C / 100000000 :=
    fieldDensity_coefficient_nonneg a.q ha.2.1.1 ha.2.1.2.1 _ hthermal.2.1 hthermal.1
  have hC : 0 ≤ C := by linarith
  have hD : 0 ≤ density (SUPT.native a.q) := (SUPT.density_pos a.q ha.2.1.2.1).le
  have hd : 0 < delta (SUPT.native a.q) :=
    SFLean.Full.W.F2SAN005.valid_delta_pos a.pathJob ha.2.2
  have hη (n : Fin (a.nstar + 1)) : 0 ≤ eta a.k (SUPT.native a.q) a.E a.lam n :=
    SFLean.Full.W.F2SAN005.geometry_weight_nonneg a.pathJob ha.2.2 n
  have hcoef (n : Fin (a.nstar + 1)) :
      0 ≤ 100 / delta (SUPT.native a.q) * eta a.k (SUPT.native a.q) a.E a.lam n :=
    mul_nonneg (div_nonneg (by norm_num) hd.le) (hη n)
  let j (n : Fin (a.nstar + 1)) : KernelJob :=
    ⟨SUPT.native a.q, sites a.q a.A, a.E, a.lam, n, 0, 0⟩
  have hc (n : Fin (a.nstar + 1)) := hcover (j n) hq.1 hl hA
  choose B hB hcard hcovered _hvolume using hc
  have hcardR (n : Fin (a.nstar + 1)) :
      ((B n).card : ℝ) ≤ 1000000 * ((n : ℝ) + 1)^3 * a.A.card := by
    have hb := hcard n
    dsimp only [j] at hb
    rw [SFLean.Full.W.AMM.sites_card] at hb
    exact_mod_cast hb
  let μ := fieldEquilibrium (SUPT.native a.q) J (fun x => u * field a x)
  let F (X : Start J) : ℝ := ∑ i : Fin J, field a (X i)
  let G (n : Fin (a.nstar + 1)) (X : Start J) : ℝ :=
    (100 / delta (SUPT.native a.q) * eta a.k (SUPT.native a.q) a.E a.lam n) *
      ∑ v ∈ B n, (count (SUPT.native a.q).geometry v X : ℝ)
  have hbound (n : Fin (a.nstar + 1)) := cellTotal_integrable_bound (SUPT.native a.q)
    (C / 100000000) hthermal.2.1 J hJ _ (boundedField_scale _ _ hfield u hu)
    (B n) (hB n) hC0 hD
  have hGi (n : Fin (a.nstar + 1)) : Integrable (G n) μ :=
    (hbound n).1.const_mul _
  have hGsum : Integrable (fun X => ∑ n, G n X) μ := integrable_finsetSum _ (fun n _ => hGi n)
  have hFn (X : Start J) : 0 ≤ F X :=
    Finset.sum_nonneg fun i _ => (henv a ha (X i)).1
  have hFG (X : Start J) : F X ≤ ∑ n, G n X := by
    calc
      _ ≤ ∑ i : Fin J, (100 / delta (SUPT.native a.q)) *
          ∑ n : Fin (a.nstar + 1), eta a.k (SUPT.native a.q) a.E a.lam n *
            (neighborhood (SUPT.native a.q).geometry (sites a.q a.A) n).indicator
              (fun _ => 1) (X i) :=
        Finset.sum_le_sum fun i _ => (henv a ha (X i)).2
      _ = ∑ n : Fin (a.nstar + 1),
          (100 / delta (SUPT.native a.q) * eta a.k (SUPT.native a.q) a.E a.lam n) *
            ∑ i : Fin J, (neighborhood (SUPT.native a.q).geometry (sites a.q a.A) n).indicator
              (fun _ => 1) (X i) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro n _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n _
        exact mul_le_mul_of_nonneg_left
          (neighborhood_count_le _ _ (B n) n J (hcovered n) X) (hcoef n)
  have hFm : Measurable F := Finset.measurable_sum _ fun i _ =>
    hfield.1.comp (measurable_pi_apply i)
  have hFi : Integrable F μ := hGsum.mono_nonneg hFm.aestronglyMeasurable
    (Filter.Eventually.of_forall hFn) (Filter.Eventually.of_forall hFG)
  refine ⟨hFi, ?_⟩
  calc
    (∫ X, F X ∂μ) ≤ ∫ X, ∑ n, G n X ∂μ := integral_mono hFi hGsum hFG
    _ = ∑ n : Fin (a.nstar + 1), (100 / delta (SUPT.native a.q) *
        eta a.k (SUPT.native a.q) a.E a.lam n) *
          (∫ X, ∑ v ∈ B n, (count (SUPT.native a.q).geometry v X : ℝ) ∂μ) := by
      rw [integral_finsetSum _ (fun n _ => hGi n)]
      apply Finset.sum_congr rfl
      intro n _
      exact integral_const_mul _ _
    _ ≤ ∑ n : Fin (a.nstar + 1), (100 / delta (SUPT.native a.q) *
        eta a.k (SUPT.native a.q) a.E a.lam n) *
          ((C / 100000000) * density (SUPT.native a.q) * (B n).card) := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left (hbound n).2 (hcoef n)
    _ ≤ ∑ n : Fin (a.nstar + 1), (100 / delta (SUPT.native a.q) *
        eta a.k (SUPT.native a.q) a.E a.lam n) *
          ((C / 100000000) * density (SUPT.native a.q) *
            (1000000 * ((n : ℝ) + 1)^3 * a.A.card)) := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcardR n) (by positivity)) (hcoef n)
    _ = (C / delta (SUPT.native a.q)) * SUPT.density a.q * a.A.card *
        finiteEta a.k (SUPT.native a.q) a.E a.lam a.nstar := by
      rw [finiteEta, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [SUPT.native_density]
      ring

end SFLean.Full.W.AMM27
