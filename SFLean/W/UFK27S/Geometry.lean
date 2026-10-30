module

public import SFLean.Full.Contrib.UFK.ZeroIdentification
public import SFLean.W.HFKA.Geometry
public import SFLean.W.HFKA06.KernelIntegrability

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK27S

open Contrib.BHYP Contrib.HFKA Operators

variable {ι : Type} [Fintype ι] {L : Length}

def periodicInner (G : Set (Periodic ι L)) (n : ℕ) : Set (Periodic ι L) :=
  (Metric.cthickening (bufferTime n) Gᶜ)ᶜ

theorem periodicInner_open (G : Set (Periodic ι L)) (n : ℕ) :
    IsOpen (periodicInner G n) := Metric.isClosed_cthickening.isOpen_compl

theorem periodicInner_closure_subset (G : Set (Periodic ι L)) (n : ℕ) :
    closure (periodicInner G n) ⊆ G := by
  have hc : closure (periodicInner G n) ⊆
      (Metric.thickening (bufferTime n) Gᶜ)ᶜ :=
    closure_minimal
      (compl_subset_compl.mpr (Metric.thickening_subset_cthickening _ _))
      Metric.isOpen_thickening.isClosed_compl
  intro x hx
  by_contra hn
  exact hc hx (Metric.self_subset_thickening (HFKA.bufferTime_pos n) Gᶜ hn)

theorem periodicInner_subset (G : Set (Periodic ι L)) (n : ℕ) :
    periodicInner G n ⊆ G := subset_closure.trans (periodicInner_closure_subset G n)

theorem periodicInner_compact (G : Set (Periodic ι L)) (n : ℕ) :
    IsCompact (closure (periodicInner G n)) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  exact isClosed_closure.isCompact

theorem periodicInner_mono (G : Set (Periodic ι L)) : Monotone (periodicInner G) := by
  intro n m hnm
  exact compl_subset_compl.mpr (Metric.cthickening_mono (HFKA.bufferTime_antitone hnm) Gᶜ)

theorem periodicInner_eventually {G : Set (Periodic ι L)} (hG : IsOpen G)
    {x : Periodic ι L} (hx : x ∈ G) : ∀ᶠ n in atTop, x ∈ periodicInner G n := by
  have hn : x ∉ closure Gᶜ := by
    rw [hG.isClosed_compl.closure_eq]
    exact fun hn => hn hx
  exact HFKA.bufferTime_tendsto.eventually
    (Metric.eventually_notMem_cthickening_of_infEDist_pos hn)

theorem periodicInner_compact_eventually {G : Set (Periodic ι L)} (hG : IsOpen G)
    {K : Set (Periodic ι L)} (hK : IsCompact K) (hKG : K ⊆ G) :
    ∀ᶠ n in atTop, K ⊆ periodicInner G n := by
  have hcover : K ⊆ ⋃ n, periodicInner G n := by
    intro x hx
    obtain ⟨n, hn⟩ := (periodicInner_eventually hG (hKG hx)).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (periodicInner G)
    (periodicInner_open G) hcover
    (fun n m => ⟨max n m, periodicInner_mono G (le_max_left _ _),
      periodicInner_mono G (le_max_right _ _)⟩)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.trans (periodicInner_mono G hm)

theorem pathWeight_inner_eventually {G : Set (Periodic ι L)} (hG : IsOpen G)
    (t : Defs.Paths.Duration) (p : C(Defs.Paths.Time, Periodic ι L)) :
    ∀ᶠ n in atTop, pathWeight (periodicInner G n) (fun _ => 0) t p =
      pathWeight G (fun _ => 0) t p := by
  by_cases hp : ∀ s, p s ∈ G
  · have hK : range p ⊆ G := range_subset_iff.mpr hp
    filter_upwards [periodicInner_compact_eventually hG (isCompact_range p.continuous) hK]
      with n hn
    rw [HFKA.pathWeight_zero, HFKA.pathWeight_zero, ite_eq_left hp,
      ite_eq_left (fun s => hn (mem_range_self s))]
  · apply Eventually.of_forall
    intro n
    have hn : ¬ ∀ s, p s ∈ periodicInner G n :=
      fun h => hp (fun s => periodicInner_subset G n (h s))
    rw [HFKA.pathWeight_zero, HFKA.pathWeight_zero, ite_eq_right hp, ite_eq_right hn]

def supportedSubmodule {X : Type} [MeasurableSpace X] (μ : Measure X) (G : Set X) :
    Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f | ∀ᵐ x ∂μ, x ∉ G → f x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx using fun _ => hx
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x hx hy hz
    intro h
    simp only [hz, Pi.add_apply, hx h, hy h, add_zero]
  smul_mem' := by
    intro c f hf
    filter_upwards [hf, Lp.coeFn_smul c f] with x hx hy
    intro h
    simp only [hy, Pi.smul_apply, hx h, smul_zero]

theorem supportedSubmodule_closed {X : Type} [MeasurableSpace X] (μ : Measure X)
    {G : Set X} (hG : MeasurableSet G) :
    IsClosed (supportedSubmodule μ G : Set (Lp ℂ 2 μ)) := by
  let R : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 (μ.restrict Gᶜ) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by simpa using Measure.restrict_le_self)
  have hR (f : Lp ℂ 2 μ) : R f = 0 ↔ ∀ᵐ x ∂μ, x ∉ G → f x = 0 := by
    have hc := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (show μ.restrict Gᶜ ≤ 1 • μ by simpa using Measure.restrict_le_self) f
    change R f = 0 ↔ ∀ᵐ x ∂μ, x ∈ Gᶜ → f x = 0
    rw [← ae_restrict_iff' hG.compl]
    constructor
    · intro h
      have hz := Lp.coeFn_zero ℂ 2 (μ.restrict Gᶜ)
      rw [← h] at hz
      exact hc.symm.trans hz
    · intro h
      exact Lp.ext (hc.trans (Filter.EventuallyEq.trans h (Lp.coeFn_zero ℂ 2 _).symm))
  have he : (supportedSubmodule μ G : Set (Lp ℂ 2 μ)) = {f | R f = 0} := by
    ext f
    exact (hR f).symm
  rw [he]
  exact isClosed_eq R.continuous continuous_const

variable [DecidableEq ι]

theorem periodic_scalar_supported {G : Set (Periodic ι L)} (hG : IsOpen G)
    {u : FormJet (PeriodicL2 ι L) ι} (hu : u ∈ periodicFormDomain ι L G) :
    ∀ᵐ x ∂periodicLaw ι L, x ∉ G → scalar u x = 0 := by
  have hc : Continuous (scalar : FormJet (PeriodicL2 ι L) ι → PeriodicL2 ι L) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) none).continuous
  apply closure_minimal ?_
    ((supportedSubmodule_closed (periodicLaw ι L) hG.measurableSet).preimage hc) hu
  rintro _ ⟨f, _, _, hs, hf, _, rfl⟩
  filter_upwards [hf.coeFn_toLp] with x hx
  intro h
  change hf.toLp f x = 0
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport (fun hx => h (hs hx))

theorem periodic_space_supported {G : Set (Periodic ι L)} (hG : IsOpen G)
    (f : physicalSpace (periodicFormDomain ι L G)) :
    ∀ᵐ x ∂periodicLaw ι L, x ∉ G → (f : PeriodicL2 ι L) x = 0 := by
  have hle : physicalSpace (periodicFormDomain ι L G) ≤
      supportedSubmodule (periodicLaw ι L) G := by
    apply Submodule.topologicalClosure_minimal _ _
      (supportedSubmodule_closed (periodicLaw ι L) hG.measurableSet)
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact periodic_scalar_supported hG hu
  exact hle f.property

end SFLean.Full.W.UFK27S
