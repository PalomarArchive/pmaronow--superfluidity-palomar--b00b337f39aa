module

public import SFLean.W.THW008.ScalarSlices

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW008
open SFLean.Full.Thermal.Energy

abbrev SliceHilbert (g : Geometry) (i : ℕ) :=
  PiLp 2 (fun _ : Option (Direction i) => Scalar g i)

def sourceComponent (g : Geometry) (i k : ℕ) (u : Jet g (i+k))
    (a : Option (Direction i)) : Scalar g (i+k) :=
  match a with
  | none => u.1
  | some p => u.2 (Fin.castAdd k p.1,p.2)

def hilbertSlice (g : Geometry) (i k : ℕ) (u : Jet g (i+k)) (Y : Config k) : SliceHilbert g i :=
  WithLp.toLp 2 (fun a => scalarSlice g i k (sourceComponent g i k u a) Y)

def jetSlice (g : Geometry) (i k : ℕ) (u : Jet g (i+k)) (Y : Config k) : Jet g i :=
  ((hilbertSlice g i k u Y) none, fun p => (hilbertSlice g i k u Y) (some p))

theorem hilbertSlice_memLp (g : Geometry) (i k : ℕ) (u : Jet g (i+k)) :
    MemLp (hilbertSlice g i k u) 2 (configLaw g k) := by
  exact MemLp.of_eval_piLp (fun a => scalarSlice_memLp g i k (sourceComponent g i k u a))

theorem jetSlice_aestronglyMeasurable (g : Geometry) (i k : ℕ) (u : Jet g (i+k)) :
    AEStronglyMeasurable (jetSlice g i k u) (configLaw g k) := by
  have h : MemLp (jetSlice g i k u) 2 (configLaw g k) :=
    MemLp.of_fst_snd ⟨scalarSlice_memLp g i k u.1,
      MemLp.of_eval (fun p => scalarSlice_memLp g i k (u.2 (Fin.castAdd k p.1,p.2)))⟩
  exact h.aestronglyMeasurable

theorem jetSlice_integrable_kinetic (g : Geometry) (i k : ℕ) (u : Jet g (i+k)) :
    Integrable (fun Y => kinetic (jetSlice g i k u Y)) (configLaw g k) := by
  exact integrable_finsetSum _ (fun p _ =>
    scalarSlice_integrable_norm_sq g i k (u.2 (Fin.castAdd k p.1,p.2)))

theorem jetSlice_integral_kinetic (g : Geometry) (i k : ℕ) (u : Jet g (i+k)) :
    (∫ Y, kinetic (jetSlice g i k u Y) ∂configLaw g k) =
      ∑ p : Direction i, ‖u.2 (Fin.castAdd k p.1,p.2)‖^2 := by
  change (∫ Y, ∑ p : Direction i,
    ‖scalarSlice g i k (u.2 (Fin.castAdd k p.1,p.2)) Y‖^2 ∂configLaw g k) = _
  rw [integral_finsetSum _ (fun p _ =>
    scalarSlice_integrable_norm_sq g i k (u.2 (Fin.castAdd k p.1,p.2)))]
  exact Finset.sum_congr rfl (fun p _ => scalarSlice_integral_norm_sq g i k _)

theorem l2_norm_sq_integral {A E : Type*} [MeasurableSpace A] (μ : Measure A)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : Lp E 2 μ) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re]
  · congr 1
    ext x
    simp only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]
  · exact L2.integrable_inner f f

theorem hilbertSlice_integral_norm_sq (g : Geometry) (i k : ℕ) (u : Jet g (i+k)) :
    (∫ Y, ‖hilbertSlice g i k u Y‖^2 ∂configLaw g k) =
      ∑ a : Option (Direction i), ‖sourceComponent g i k u a‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  change (∫ Y, ∑ a : Option (Direction i),
    ‖scalarSlice g i k (sourceComponent g i k u a) Y‖^2 ∂configLaw g k) = _
  rw [integral_finsetSum _ (fun a _ => scalarSlice_integrable_norm_sq g i k _)]
  exact Finset.sum_congr rfl (fun a _ => scalarSlice_integral_norm_sq g i k _)

theorem hilbertSlice_sub_ae (g : Geometry) (i k : ℕ) (u w : Jet g (i+k)) :
    ∀ᵐ Y ∂configLaw g k,
      hilbertSlice g i k (u-w) Y = hilbertSlice g i k u Y - hilbertSlice g i k w Y := by
  have hc : ∀ a, sourceComponent g i k (u-w) a =
      sourceComponent g i k u a - sourceComponent g i k w a := by
    intro a
    cases a <;> rfl
  have h := ae_all_iff.mpr (fun a => scalarSlice_sub_ae g i k
    (sourceComponent g i k u a) (sourceComponent g i k w a))
  filter_upwards [h] with Y hY
  apply PiLp.ext
  intro a
  simpa only [hilbertSlice, WithLp.ofLp_toLp, PiLp.sub_apply, hc] using hY a

def liftSlice (g : Geometry) (i k : ℕ) (u : Jet g (i+k)) :
    Lp (SliceHilbert g i) 2 (configLaw g k) :=
  (hilbertSlice_memLp g i k u).toLp (hilbertSlice g i k u)

theorem liftSlice_sub (g : Geometry) (i k : ℕ) (u w : Jet g (i+k)) :
    liftSlice g i k (u-w) = liftSlice g i k u - liftSlice g i k w := by
  apply Lp.ext
  filter_upwards [(hilbertSlice_memLp g i k (u-w)).coeFn_toLp,
    (hilbertSlice_memLp g i k u).coeFn_toLp, (hilbertSlice_memLp g i k w).coeFn_toLp,
    hilbertSlice_sub_ae g i k u w, Lp.coeFn_sub (liftSlice g i k u) (liftSlice g i k w)]
    with Y h1 h2 h3 h4 h5
  change liftSlice g i k (u-w) Y = _ at h1 ⊢
  change (liftSlice g i k u - liftSlice g i k w) Y =
    liftSlice g i k u Y - liftSlice g i k w Y at h5
  rw [h1, h5]
  exact h4.trans (congrArg₂ (· - ·) h2.symm h3.symm)

theorem liftSlice_norm_sq (g : Geometry) (i k : ℕ) (u : Jet g (i+k)) :
    ‖liftSlice g i k u‖^2 = ∑ a : Option (Direction i), ‖sourceComponent g i k u a‖^2 := by
  rw [l2_norm_sq_integral]
  calc
    _ = ∫ Y, ‖hilbertSlice g i k u Y‖^2 ∂configLaw g k :=
      integral_congr_ae ((hilbertSlice_memLp g i k u).coeFn_toLp.fun_comp (fun v => ‖v‖^2))
    _ = _ := hilbertSlice_integral_norm_sq g i k u

theorem sourceComponent_continuous (g : Geometry) (i k : ℕ) (a : Option (Direction i)) :
    Continuous (fun u : Jet g (i+k) => sourceComponent g i k u a) := by
  cases a with
  | none => exact continuous_fst
  | some p => exact (continuous_apply (Fin.castAdd k p.1,p.2)).comp continuous_snd

theorem liftSlice_tendsto (g : Geometry) (i k : ℕ) {u : ℕ → Jet g (i+k)} {w : Jet g (i+k)}
    (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun n => liftSlice g i k (u n)) atTop (𝓝 (liftSlice g i k w)) := by
  have hsub : Tendsto (fun n => u n - w) atTop (𝓝 (0 : Jet g (i+k))) := by
    simpa only [sub_self] using hu.sub (tendsto_const_nhds (x := w))
  have hsq : Tendsto (fun n => ‖liftSlice g i k (u n) - liftSlice g i k w‖^2) atTop (𝓝 0) := by
    simp only [← liftSlice_sub, liftSlice_norm_sq]
    have hz (a : Option (Direction i)) : sourceComponent g i k 0 a = 0 := by
      cases a <;> rfl
    simpa only [Function.comp_def, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun a _ =>
        (((sourceComponent_continuous g i k a).tendsto 0).comp hsub).norm.pow 2)
  have hn : Tendsto (fun n => ‖liftSlice g i k (u n) - liftSlice g i k w‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

theorem jetSlice_subsequence (g : Geometry) (i k : ℕ) {u : ℕ → Jet g (i+k)} {w : Jet g (i+k)}
    (hu : Tendsto u atTop (𝓝 w)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ Y ∂configLaw g k,
      Tendsto (fun n => jetSlice g i k (u (ns n)) Y) atTop (𝓝 (jetSlice g i k w Y)) := by
  obtain ⟨ns, hns, hY⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (liftSlice_tendsto g i k hu)).exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  have heq := ae_all_iff.mpr (fun n => (hilbertSlice_memLp g i k (u (ns n))).coeFn_toLp)
  filter_upwards [hY, heq, (hilbertSlice_memLp g i k w).coeFn_toLp] with Y hy hn hw
  change ∀ n, liftSlice g i k (u (ns n)) Y = hilbertSlice g i k (u (ns n)) Y at hn
  change liftSlice g i k w Y = hilbertSlice g i k w Y at hw
  have hh : Tendsto (fun n => hilbertSlice g i k (u (ns n)) Y) atTop
      (𝓝 (hilbertSlice g i k w Y)) := by
    simpa only [hn, hw] using hy
  have hc : Continuous (fun v : SliceHilbert g i => (v none, fun p => v (some p))) :=
    (PiLp.continuous_apply 2 (fun _ : Option (Direction i) => Scalar g i) none).prodMk
      (continuous_pi fun p => PiLp.continuous_apply 2 (fun _ : Option (Direction i) => Scalar g i) (some p))
  exact (hc.tendsto _).comp hh

end SFLean.Full.W.THW008
