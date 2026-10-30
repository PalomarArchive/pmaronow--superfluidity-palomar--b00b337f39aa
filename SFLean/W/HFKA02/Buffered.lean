module

public import SFLean.Full.Contrib.HFKA02.Nodes
public import SFLean.W.HFKA02.Multiplier

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA02

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA SFLean.Full.Contrib.HFKA02
open SFLean.Full.Operators SFLean.Full.W.HFKA

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem bufferTime_le_one (n : ℕ) : bufferTime n ≤ 1 := by
  unfold bufferTime
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem laplace_defect {G : Set (Euclidean ι)}
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (hP : KernelSemigroup ι G P)
    (f : Space ι G) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let L := OAI.HardSphere.semigroupLaplace P f
    ‖L‖ ^ 2 - (inner ℂ L (P t L)).re ≤ (2 * Real.exp 1) * t * ‖f‖ ^ 2 := by
  dsimp only
  let L := OAI.HardSphere.semigroupLaplace P f
  have hnorm := hP.2.2.2.2.2
  have hcont := hP.2.2.2.1
  have hi := re_inner_le_norm (𝕜 := ℂ) L (L - P t L)
  change (inner ℂ L (L - P t L)).re ≤ _ at hi
  have hs : (inner ℂ L L).re = ‖L‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) L).symm
  rw [inner_sub_right, Complex.sub_re, hs] at hi
  exact hi.trans ((mul_le_mul
    (OAI.HardSphere.semigroupLaplace_norm_le P hcont hnorm f)
    (OAI.HardSphere.semigroupLaplace_norm_sub_le P hP.2.2.1 hcont hnorm f ht ht1)
    (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))

theorem laplace_free_graph (hcmp : FreeIncrementComparisonStatement)
    {G : Set (Euclidean ι)} (hG : IsOpen G) (hb : Bornology.IsBounded G)
    (hfree : FreeGaussianGraphStatement ι)
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (hP : KernelSemigroup ι G P)
    (f : Space ι G) :
    ∃ u ∈ euclideanFormDomain ι Set.univ,
      scalar u = (OAI.HardSphere.semigroupLaplace (E := Space ι G) P f : EuclideanL2 ι) ∧
      ‖u‖ ^ 2 ≤ (1 + 4 * Real.exp 1) * ‖f‖ ^ 2 := by
  let L := OAI.HardSphere.semigroupLaplace P f
  have hinc (n : ℕ) : freeIncrementEnergy ι (bufferTime n) (L : EuclideanL2 ι) ≤
      ENNReal.ofReal (2 * (4 * Real.exp 1 * ‖f‖ ^ 2) * bufferTime n) := by
    apply (hcmp ι G hG hb P hP (bufferTime n) (bufferTime_pos n) L).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 4 * ((2 * Real.exp 1) * bufferTime n * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (laplace_defect P hP f (bufferTime n) (bufferTime_pos n).le
            (bufferTime_le_one n)) (by norm_num)
      _ = _ := by ring
  obtain ⟨u, hu, he, hn⟩ := hfree (L : EuclideanL2 ι)
    (4 * Real.exp 1 * ‖f‖ ^ 2) (by positivity) hinc
  refine ⟨u, hu, he, ?_⟩
  have hLn : ‖L‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (OAI.HardSphere.semigroupLaplace_norm_le P hP.2.2.2.1 hP.2.2.2.2.2 f)
  calc
    ‖u‖ ^ 2 ≤ ‖L‖ ^ 2 + 4 * Real.exp 1 * ‖f‖ ^ 2 := hn
    _ ≤ ‖f‖ ^ 2 + 4 * Real.exp 1 * ‖f‖ ^ 2 := by linarith
    _ = _ := by ring

theorem interior_laplace_lift (hcmp : FreeIncrementComparisonStatement)
    {G H : Set (Euclidean ι)} (hG : IsOpen G)
    (hH : IsOpen H) (hbH : Bornology.IsBounded H)
    (hHG : closure H ⊆ G) (hfree : FreeGaussianGraphStatement ι)
    (P : ℝ → Space ι H →L[ℂ] Space ι H) (hP : KernelSemigroup ι H P)
    (f : Space ι H) :
    ∃ u ∈ euclideanFormDomain ι G,
      scalar u = (OAI.HardSphere.semigroupLaplace (E := Space ι H) P f : EuclideanL2 ι) ∧
      ‖u‖ ^ 2 ≤ (1 + 4 * Real.exp 1) * ‖f‖ ^ 2 := by
  obtain ⟨u, hu, he, hn⟩ := laplace_free_graph hcmp hH hbH hfree P hP f
  refine ⟨u, ?_, he, hn⟩
  apply domain_of_compact_support hG hbH.isCompact_closure hHG hu
  rw [he]
  filter_upwards [space_supported hH (OAI.HardSphere.semigroupLaplace P f)] with x hx
  exact fun hn => hx (fun hh => hn (subset_closure hh))

attribute [local instance] formComplete

theorem laplace_lift (hex : KernelSemigroupExistenceStatement)
    (hcmp : FreeIncrementComparisonStatement) (hconv : InnerLaplaceConvergenceStatement)
    {G : Set (Euclidean ι)} (hG : IsOpen G) (hb : Bornology.IsBounded G)
    (hfree : FreeGaussianGraphStatement ι)
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (hP : KernelSemigroup ι G P) (f : Space ι G) :
    ∃ u : formSubmodule G, formEmbedding G u = OAI.HardSphere.semigroupLaplace P f := by
  choose Pₙ hPₙ using fun n => hex ι (innerDomain G n)
    (innerDomain_open G n) (innerDomain_bounded G n)
  let fₙ (n : ℕ) := projectInput (innerDomain G n) (f : EuclideanL2 ι)
  have hlift (n : ℕ) := interior_laplace_lift hcmp hG (innerDomain_open G n)
    (innerDomain_bounded G n) (innerDomain_closure_subset G n) hfree (Pₙ n) (hPₙ n) (fₙ n)
  choose u hu he hn using hlift
  let C : ℝ := (1 + 4 * Real.exp 1) * ‖f‖ ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (n : ℕ) : ‖u n‖ ^ 2 ≤ C := by
    apply (hn n).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (projectInput_norm_le (innerDomain G n) (f : EuclideanL2 ι))
  have hlim : Tendsto (fun n => scalar (u n)) atTop
      (𝓝 (OAI.HardSphere.semigroupLaplace (E := Space ι G) P f : EuclideanL2 ι)) := by
    simp_rw [he]
    exact hconv ι G hG hb P hP Pₙ hPₙ f
  obtain ⟨v, hv, he, _⟩ := lift_of_scalar_tendsto _ u hu C hC hbound hlim
  exact ⟨⟨v, hv⟩, Subtype.ext he⟩

end SFLean.Full.W.HFKA02
