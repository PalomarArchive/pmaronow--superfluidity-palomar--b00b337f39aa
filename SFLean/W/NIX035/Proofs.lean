module

public import SFLean.Full.Normal.WeakFoundationNodes
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
namespace SFLean.Full.W.NIX035
open SFLean.Full.Normal SFLean.Full.Operators

theorem CoordinateMemLpAssemblyStatement_holds : SFLean.Full.Normal.CoordinateMemLpAssemblyStatement := by
  intro hvolume hslice n L f K hf
  have : Fact (0 < L.val) := ⟨L.property⟩
  have : IsFiniteMeasure (singleLaw L) := ⟨by rw [hvolume L]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (torusLaw n L) := by
    change IsFiniteMeasure (Measure.pi (fun _ : Fin n => singleLaw L))
    infer_instance
  refine ⟨ContinuousMap.memLp (μ := torusLaw n L) ℂ ⟨f, hf.continuous⟩, ?_⟩
  intro p
  obtain ⟨hm, hb⟩ := hslice n L f K hf p
  exact MemLp.of_bound hm.aestronglyMeasurable K (hb.mono fun _ h => h.2)

theorem deriv_eq_on_nonisolated_right {f g : ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hfg : f t = g t)
    (hn : 𝓝[{s | f s = g s} ∩ Ioi t] t ≠ ⊥) : deriv f t = deriv g t := by
  let S : Set ℝ := {s | f s = g s}
  have : NeBot (𝓝[S ∩ Ioi t] t) := ⟨hn⟩
  have hu : UniqueDiffWithinAt ℝ S t := by
    rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin]
    apply Filter.neBot_of_le (nhdsWithin_mono t ?_ : 𝓝[S ∩ Ioi t] t ≤ 𝓝[S \ {t}] t)
    rintro s ⟨hs, hst⟩
    exact ⟨hs, ne_of_gt hst⟩
  exact hu.eq_deriv S hf.hasDerivAt.hasDerivWithinAt
    (hg.hasDerivAt.hasDerivWithinAt.congr (fun _ hs => hs) hfg)

theorem ScalarLevelSetStatement_holds : SFLean.Full.Normal.ScalarLevelSetStatement := by
  intro f g K C hf hg
  have : (realLebesgue).IsAddHaarMeasure := by
    unfold realLebesgue
    infer_instance
  have hc : {t ∈ {s | f s = g s} | 𝓝[{s | f s = g s} ∩ Ioi t] t = ⊥}.Countable :=
    countable_setOfPred_isolated_right_within
  filter_upwards [hf.ae_differentiableAt (μ := realLebesgue),
    hg.ae_differentiableAt (μ := realLebesgue), hc.ae_notMem realLebesgue] with t hft hgt ht
  intro hfg
  exact deriv_eq_on_nonisolated_right hft hgt hfg (fun hn => ht ⟨hfg, hn⟩)

theorem hasDerivAt_min_of_tie {f g : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivAt f d t) (hg : HasDerivAt g d t) (he : f t = g t) :
    HasDerivAt (fun s => min (f s) (g s)) d t := by
  have hleft : HasDerivWithinAt (fun s => min (f s) (g s)) d {s | f s ≤ g s} t :=
    hf.hasDerivWithinAt.congr (fun _ hs => min_eq_left hs) (min_eq_left he.le)
  have hright : HasDerivWithinAt (fun s => min (f s) (g s)) d {s | g s ≤ f s} t :=
    hg.hasDerivWithinAt.congr (fun _ hs => min_eq_right hs) (min_eq_right he.ge)
  have hall : {s | f s ≤ g s} ∪ {s | g s ≤ f s} = univ := by
    ext s
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  have h := hleft.union hright
  rwa [hall, hasDerivWithinAt_univ] at h

theorem hasDerivAt_min_left {f g : ℝ → ℝ} {a b t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) (hle : f t ≤ g t)
    (he : f t = g t → a = b) : HasDerivAt (fun s => min (f s) (g s)) a t := by
  rcases hle.lt_or_eq with hlt | heq
  · apply hf.congr_of_eventuallyEq
    exact (hf.continuousAt.eventually_lt hg.continuousAt hlt).mono fun _ hs => min_eq_left hs.le
  · exact hasDerivAt_min_of_tie hf (by simpa only [he heq] using hg) heq

theorem hasDerivAt_min_right {f g : ℝ → ℝ} {a b t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) (hle : g t ≤ f t)
    (he : f t = g t → a = b) : HasDerivAt (fun s => min (f s) (g s)) b t := by
  simpa only [min_comm] using
    hasDerivAt_min_left hg hf hle (fun heq => (he heq.symm).symm)

theorem finset_minimum_derivative {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t)
    (ht : ∀ i ∈ s, ∀ j ∈ s, f i t = f j t → deriv (f i) t = deriv (f j) t) :
    ∃ i ∈ s, f i t = s.inf' hs (fun i => f i t) ∧
      HasDerivAt (fun u => s.inf' hs (fun i => f i u)) (deriv (f i) t) t := by
  classical
  revert hf ht
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    intro hf ht
    refine ⟨i, by simp, by simp, ?_⟩
    simpa only [Finset.inf'_singleton] using (hf i (by simp)).hasDerivAt
  | cons a s ha hs ih =>
    intro hf ht
    obtain ⟨i, hi, hmin, hdi⟩ := ih
      (fun j hj => hf j (Finset.mem_cons_of_mem hj))
      (fun j hj k hk => ht j (Finset.mem_cons_of_mem hj) k (Finset.mem_cons_of_mem hk))
    have hda := (hf a (Finset.mem_cons_self a s)).hasDerivAt
    have htie : f a t = s.inf' hs (fun j => f j t) →
        deriv (f a) t = deriv (f i) t := by
      intro heq
      exact ht a (Finset.mem_cons_self a s) i (Finset.mem_cons_of_mem hi) (heq.trans hmin.symm)
    by_cases hle : f a t ≤ s.inf' hs (fun j => f j t)
    · refine ⟨a, Finset.mem_cons_self a s, ?_, ?_⟩
      · simp only [Finset.inf'_cons hs, min_eq_left hle]
      · simpa only [Finset.inf'_cons hs] using hasDerivAt_min_left hda hdi hle htie
    · have hge := le_of_lt (lt_of_not_ge hle)
      refine ⟨i, Finset.mem_cons_of_mem hi, ?_, ?_⟩
      · simpa only [Finset.inf'_cons hs, min_eq_right hge] using hmin
      · simpa only [Finset.inf'_cons hs] using hasDerivAt_min_right hda hdi hge htie

theorem LocalMinimumDerivativeStatement_holds : SFLean.Full.Normal.LocalMinimumDerivativeStatement := by
  intro m f t hf ht
  obtain ⟨i, _, hi, hd⟩ := finset_minimum_derivative Finset.univ Finset.univ_nonempty f t
    (fun j _ => hf j) (fun j _ k _ => ht j k)
  refine ⟨i, ?_, ?_⟩
  · simpa only [Finset.inf'_univ_eq_ciInf, iInf] using hi
  · simpa only [Finset.inf'_univ_eq_ciInf, iInf] using hd

end SFLean.Full.W.NIX035
