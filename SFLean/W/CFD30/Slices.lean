module

public import SFLean.W.CFD30.Kernel

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD30

open SFLean.Full.Thermal.Energy SFLean.Full.W.DEDUP16 SFLean.Full.W.THW008

theorem coordinateSlice_memLp {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (u : Scalar g J) : MemLp (coordinateSlice F u) 2 (configLaw g b) :=
  (memLp_two_iff_integrable_sq_norm
    (coordinateSlice_stronglyMeasurable hF.measurable u).aestronglyMeasurable).mpr
      (coordinateSlice_integrable_norm_sq hF u)

theorem coordinateSlice_sub_ae {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (u v : Scalar g J) :
    ∀ᵐ Z ∂configLaw g b,
      coordinateSlice F (u-v) Z = coordinateSlice F u Z - coordinateSlice F v Z := by
  let := configLaw_sigmaFinite g a
  let := configLaw_sigmaFinite g b
  have hs := hF.quasiMeasurePreserving.ae (Lp.coeFn_sub u v)
  have hs' := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := configLaw g b)
      (ν := configLaw g a)).quasiMeasurePreserving.ae hs)
  filter_upwards [coordinateSlice_coe hF (u-v), coordinateSlice_coe hF u,
    coordinateSlice_coe hF v, hs'] with Z hz hu hv hsZ
  apply Lp.ext
  filter_upwards [hz, hu, hv, hsZ,
    Lp.coeFn_sub (coordinateSlice F u Z) (coordinateSlice F v Z)]
    with X hX huX hvX hsX hsub
  exact hX.trans (hsX.trans ((congrArg₂ (· - ·) huX.symm hvX.symm).trans hsub.symm))

def coordinateComponent {g : Geometry} {J a : ℕ} (ι : Fin a → Fin J)
    (u : Jet g J) (q : Option (Direction a)) : Scalar g J :=
  match q with
  | none => u.1
  | some p => u.2 (ι p.1,p.2)

def coordinateHilbertSlice {g : Geometry} {J a b : ℕ}
    (F : Config a × Config b → Config J) (ι : Fin a → Fin J)
    (u : Jet g J) (Z : Config b) : SliceHilbert g a :=
  WithLp.toLp 2 (fun q => coordinateSlice F (coordinateComponent ι u q) Z)

theorem coordinateHilbertSlice_memLp {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) (u : Jet g J) :
    MemLp (coordinateHilbertSlice F ι u) 2 (configLaw g b) :=
  MemLp.of_eval_piLp (fun q => coordinateSlice_memLp hF (coordinateComponent ι u q))

theorem coordinateHilbertSlice_sub_ae {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) (u v : Jet g J) :
    ∀ᵐ Z ∂configLaw g b, coordinateHilbertSlice F ι (u-v) Z =
      coordinateHilbertSlice F ι u Z - coordinateHilbertSlice F ι v Z := by
  have he (q) : coordinateComponent ι (u-v) q =
      coordinateComponent ι u q - coordinateComponent ι v q := by
    cases q <;> rfl
  filter_upwards [ae_all_iff.mpr (fun q => coordinateSlice_sub_ae hF
    (coordinateComponent ι u q) (coordinateComponent ι v q))] with Z hZ
  apply PiLp.ext
  intro q
  simpa only [coordinateHilbertSlice, WithLp.ofLp_toLp, PiLp.sub_apply, he] using hZ q

def coordinateLiftSlice {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) (u : Jet g J) : Lp (SliceHilbert g a) 2 (configLaw g b) :=
  (coordinateHilbertSlice_memLp hF ι u).toLp (coordinateHilbertSlice F ι u)

theorem coordinateLiftSlice_sub {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) (u v : Jet g J) :
    coordinateLiftSlice hF ι (u-v) = coordinateLiftSlice hF ι u -
      coordinateLiftSlice hF ι v := by
  apply Lp.ext
  filter_upwards [(coordinateHilbertSlice_memLp hF ι (u-v)).coeFn_toLp,
    (coordinateHilbertSlice_memLp hF ι u).coeFn_toLp,
    (coordinateHilbertSlice_memLp hF ι v).coeFn_toLp,
    coordinateHilbertSlice_sub_ae hF ι u v,
    Lp.coeFn_sub (coordinateLiftSlice hF ι u) (coordinateLiftSlice hF ι v)]
    with Z h1 h2 h3 h4 h5
  change coordinateLiftSlice hF ι (u-v) Z = _ at h1 ⊢
  change (coordinateLiftSlice hF ι u - coordinateLiftSlice hF ι v) Z =
    coordinateLiftSlice hF ι u Z - coordinateLiftSlice hF ι v Z at h5
  rw [h1, h5]
  exact h4.trans (congrArg₂ (· - ·) h2.symm h3.symm)

theorem coordinateLiftSlice_norm_sq {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) (u : Jet g J) :
    ‖coordinateLiftSlice hF ι u‖ ^ 2 =
      ∑ q : Option (Direction a), ‖coordinateComponent ι u q‖ ^ 2 := by
  rw [l2_norm_sq_integral]
  calc
    _ = ∫ Z, ‖coordinateHilbertSlice F ι u Z‖ ^ 2 ∂configLaw g b :=
      integral_congr_ae ((coordinateHilbertSlice_memLp hF ι u).coeFn_toLp.fun_comp
        (fun v => ‖v‖ ^ 2))
    _ = _ := by
      simp only [PiLp.norm_sq_eq_of_L2]
      change (∫ Z, ∑ q : Option (Direction a),
        ‖coordinateSlice F (coordinateComponent ι u q) Z‖ ^ 2 ∂configLaw g b) = _
      rw [integral_finsetSum _ (fun q _ => coordinateSlice_integrable_norm_sq hF _)]
      exact Finset.sum_congr rfl (fun q _ => coordinateSlice_integral_norm_sq hF _)

theorem coordinateComponent_continuous {g : Geometry} {J a : ℕ}
    (ι : Fin a → Fin J) (q : Option (Direction a)) :
    Continuous (fun u : Jet g J => coordinateComponent ι u q) := by
  cases q with
  | none => exact continuous_fst
  | some p => exact (continuous_apply (ι p.1,p.2)).comp continuous_snd

theorem coordinateLiftSlice_tendsto {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) {u : ℕ → Jet g J} {v : Jet g J}
    (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => coordinateLiftSlice hF ι (u n)) atTop
      (𝓝 (coordinateLiftSlice hF ι v)) := by
  have hsub : Tendsto (fun n => u n - v) atTop (𝓝 (0 : Jet g J)) := by
    simpa only [sub_self] using hu.sub (tendsto_const_nhds (x := v))
  have hsq : Tendsto (fun n => ‖coordinateLiftSlice hF ι (u n) -
      coordinateLiftSlice hF ι v‖ ^ 2) atTop (𝓝 0) := by
    simp only [← coordinateLiftSlice_sub, coordinateLiftSlice_norm_sq]
    have hz (q : Option (Direction a)) : coordinateComponent ι (0 : Jet g J) q = 0 := by
      cases q <;> rfl
    simpa only [Function.comp_def, hz, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun q _ =>
        (((coordinateComponent_continuous ι q).tendsto 0).comp hsub).norm.pow 2)
  have hn : Tendsto (fun n => ‖coordinateLiftSlice hF ι (u n) -
      coordinateLiftSlice hF ι v‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

theorem coordinateJetSlice_subsequence {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) {u : ℕ → Jet g J} {v : Jet g J}
    (hu : Tendsto u atTop (𝓝 v)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ Z ∂configLaw g b,
      Tendsto (fun n => coordinateJetSlice F ι (u (ns n)) Z) atTop
        (𝓝 (coordinateJetSlice F ι v Z)) := by
  obtain ⟨ns, hns, hZ⟩ := (tendstoInMeasure_of_tendsto_Lp
    (coordinateLiftSlice_tendsto hF ι hu)).exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hZ, ae_all_iff.mpr (fun n =>
    (coordinateHilbertSlice_memLp hF ι (u (ns n))).coeFn_toLp),
    (coordinateHilbertSlice_memLp hF ι v).coeFn_toLp] with Z hz hn hv
  change ∀ n, coordinateLiftSlice hF ι (u (ns n)) Z =
    coordinateHilbertSlice F ι (u (ns n)) Z at hn
  change coordinateLiftSlice hF ι v Z = coordinateHilbertSlice F ι v Z at hv
  have hh : Tendsto (fun n => coordinateHilbertSlice F ι (u (ns n)) Z) atTop
      (𝓝 (coordinateHilbertSlice F ι v Z)) := by
    simpa only [hn, hv] using hz
  have hc : Continuous (fun w : SliceHilbert g a => (w none, fun p => w (some p))) :=
    (PiLp.continuous_apply 2 (fun _ : Option (Direction a) => Scalar g a) none).prodMk
      (continuous_pi fun p =>
        PiLp.continuous_apply 2 (fun _ : Option (Direction a) => Scalar g a) (some p))
  exact (hc.tendsto _).comp hh

theorem coordinateJetSlice_closed_extension {g : Geometry} {J a b : ℕ}
    {r : ℝ} {O : Set Point} {boson : Bool}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) (A : Jet g J →L[ℂ] Jet g J)
    {D : Set (Jet g a)} (hD : IsClosed D)
    (hcore : ∀ u ∈ smoothCore g r J O boson,
      ∀ᵐ Z ∂configLaw g b, coordinateJetSlice F ι (A u) Z ∈ D)
    {u : Jet g J} (hu : u ∈ formDomain g r J O boson) :
    ∀ᵐ Z ∂configLaw g b, coordinateJetSlice F ι (A u) Z ∈ D := by
  obtain ⟨v, hv, hvu⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨ns, _, hconv⟩ := coordinateJetSlice_subsequence hF ι
    ((A.continuous.tendsto u).comp hvu)
  filter_upwards [hconv, ae_all_iff.mpr (fun n => hcore _ (hv (ns n)))] with Z hZ hmem
  exact hD.mem_of_tendsto hZ (Eventually.of_forall hmem)

end SFLean.Full.W.CFD30
