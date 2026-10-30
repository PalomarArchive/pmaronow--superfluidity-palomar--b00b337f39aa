module

public import SFLean.Full.Contrib.FKP.InnerResolvent
public import SFLean.W.CC01.CFK.BufferedEnergyLift
public import SFLean.W.FKP.EndpointDefect
public import SFLean.W.FKP.PathExhaustion

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.FKP

open SFLean.Full.Contrib.FKP SFLean.Full.Contrib.CC01.CFK
open SFLean.Full.W.CC01.CFK
attribute [local instance] formComplete

theorem projectInput_norm_le (N : ℕ) (V : Set R3) (b : ℝ) (f : ContainerL2 N) :
    ‖projectInput N V b f‖ ≤ ‖f‖ :=
  (containerSpace N V b).norm_orthogonalProjectionOnto_apply_le f

/-- The universal killed-resolvent estimate supplies the free increment bound. -/
theorem laplace_increment_bound (hcmp : ContainerFreeIncrementComparisonStatement)
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (f : containerSpace N U a) (n : ℕ) :
    let L := OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f
    freeIncrementEnergy N (generatorTime n) (L : ContainerL2 N) ≤
      ENNReal.ofReal (2 * (4 * Real.exp 1 * ‖f‖ ^ 2) * generatorTime n) := by
  dsimp only
  let L := OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f
  apply (hcmp N U a hU hb (generatorTime n) (generatorTime_pos n) L).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 4 * ((2 * Real.exp 1) * generatorTime n * ‖f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (laplace_defect_bound N hN U a hU hb ha hne f (generatorTime n)
          (generatorTime_pos n).le (generatorTime_le_one n)) (by norm_num)
    _ = _ := by ring

/-- Only the whole-space graph characterization is used here. -/
theorem laplace_free_graph
    (hfree : FreeGaussianGraphLiftStatement) (hcmp : ContainerFreeIncrementComparisonStatement)
    (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (f : containerSpace N U a) :
    let L := OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f
    ∃ u : ContainerJet N, u ∈ containerFormDomain N Set.univ (-1) ∧
      scalar u = (L : ContainerL2 N) ∧
      ‖u‖ ^ 2 ≤ (1 + 4 * Real.exp 1) * ‖f‖ ^ 2 := by
  dsimp only
  let L := OAI.HardSphere.semigroupLaplace (transition N U a hU hb) f
  have hs := (OPW010.carrier_subset_physical N U a hU L.property).2
  obtain ⟨u, hu, he, hn⟩ := hfree N (L : ContainerL2 N) hs
    (4 * Real.exp 1 * ‖f‖ ^ 2) (by positivity)
    (laplace_increment_bound hcmp N hN U a hU hb ha hne f)
  refine ⟨u, hu, he, ?_⟩
  have hbL : ‖L‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (laplace_norm_le N hN U a hU hb ha hne f)
  calc
    _ ≤ ‖L‖ ^ 2 + 4 * Real.exp 1 * ‖f‖ ^ 2 := hn
    _ ≤ ‖f‖ ^ 2 + 4 * Real.exp 1 * ‖f‖ ^ 2 := by linarith
    _ = _ := by ring

/-- Closed interior support transfers the free lift into the outer container domain. -/
theorem interior_laplace_lift
    (hfree : FreeGaussianGraphLiftStatement) (hcmp : ContainerFreeIncrementComparisonStatement)
    (N : ℕ) (hN : 0 < N) (U V : Set R3) (a b : ℝ)
    (hU : IsOpen U) (hbU : Bornology.IsBounded U)
    (hV : IsOpen V) (hbV : Bornology.IsBounded V) (hb : 0 < b)
    (hne : (containerAllowed N V b).Nonempty)
    (hsub : closure (containerAllowed N V b) ⊆ containerAllowed N U a)
    (f : containerSpace N V b) :
    let L := OAI.HardSphere.semigroupLaplace (transition N V b hV hbV) f
    ∃ u : formSubmodule N U a,
      (formEmbedding N U a u : ContainerL2 N) = (L : ContainerL2 N) ∧
      ‖u‖ ^ 2 ≤ (1 + 4 * Real.exp 1) * ‖f‖ ^ 2 := by
  dsimp only
  let L := OAI.HardSphere.semigroupLaplace (transition N V b hV hbV) f
  obtain ⟨u, hu, he, hn⟩ := laplace_free_graph hfree hcmp N hN V b hV hbV hb hne f
  have hz := (OPW010.carrier_subset_physical N V b hV L.property).1
  have huD : u ∈ containerFormDomain N U a := by
    apply containerDomain_of_closed_support hU hbU isClosed_closure hsub hu
    rw [he]
    filter_upwards [hz] with X hX
    exact fun hn => hX (fun hx => hn (subset_closure hx))
  let v : formSubmodule N U a := ⟨u, by
    change u ∈ (formSubmodule N U a : Set (ContainerJet N))
    rw [formSubmodule_eq]
    exact huD⟩
  exact ⟨v, he, hn⟩

/-- The four residuals give the existing all-input Laplace lift. -/
theorem laplaceLift_of_free_and_inner
    (hfree : FreeGaussianGraphLiftStatement) (hcmp : ContainerFreeIncrementComparisonStatement)
    (hexh : ContainerInnerExhaustionStatement)
    (hconv : ContainerInnerLaplaceConvergenceStatement) : ContainerLaplaceLiftStatement := by
  intro N hN U a hU hb ha hne f
  obtain ⟨V, b, hE⟩ := hexh N hN U a hU hb ha hne
  let fₙ (n : ℕ) := projectInput N (V n) (b n) (f : ContainerL2 N)
  have hlift (n : ℕ) := interior_laplace_lift hfree hcmp N hN U (V n) a (b n) hU hb
    (hE.1 n).1 (hE.1 n).2.1 (hE.1 n).2.2.1 (hE.1 n).2.2.2.1
      (hE.1 n).2.2.2.2 (fₙ n)
  choose u hu hn using hlift
  let C : ℝ := (1 + 4 * Real.exp 1) * ‖f‖ ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (n : ℕ) : ‖u n‖ ≤ Real.sqrt C := by
    apply (Real.le_sqrt (norm_nonneg _) hC).mpr
    apply (hn n).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (projectInput_norm_le N (V n) (b n) (f : ContainerL2 N))
  let J : formSubmodule N U a →L[ℂ] ContainerL2 N :=
    (containerSpace N U a).subtypeL.comp (formEmbedding N U a)
  have hlim : Tendsto (fun n => J (u n)) atTop
      (𝓝 (OAI.HardSphere.semigroupLaplace (E := containerSpace N U a)
        (transition N U a hU hb) f : ContainerL2 N)) := by
    have he (n : ℕ) : J (u n) =
        innerLaplace N (V n) (b n) (hE.1 n).1 (hE.1 n).2.1 (f : ContainerL2 N) := hu n
    simp_rw [he]
    exact hconv N hN U a hU hb ha hne V b hE f
  obtain ⟨u, _, hu⟩ := OAI.HardSphere.exists_bounded_lift_of_tendsto J u hbound hlim
  exact ⟨u, Subtype.ext hu⟩

theorem laplaceResolvent_of_free_and_inner
    (hfree : FreeGaussianGraphLiftStatement) (hcmp : ContainerFreeIncrementComparisonStatement)
    (hexh : ContainerInnerExhaustionStatement)
    (hconv : ContainerInnerLaplaceConvergenceStatement) : ContainerLaplaceResolventStatement :=
  laplaceResolvent_of_weak (laplaceWeak_of_lift_and_weakGenerator
    (laplaceLift_of_free_and_inner hfree hcmp hexh hconv) smoothWeakGenerator_holds)

/-- Conditional closing theorem; each analytic and geometric obligation remains explicit. -/
theorem containerHeatKernel_of_free_and_inner
    (hfree : FreeGaussianGraphLiftStatement) (hcmp : ContainerFreeIncrementComparisonStatement)
    (hexh : ContainerInnerExhaustionStatement)
    (hconv : ContainerInnerLaplaceConvergenceStatement) :
    SFLean.Full.Fix2.OP.ContainerHeatKernelStatementV2 :=
  containerHeatKernel_of_leaves zeroContinuity_holds
    (laplaceResolvent_of_free_and_inner hfree hcmp hexh hconv)

end SFLean.Full.W.FKP
