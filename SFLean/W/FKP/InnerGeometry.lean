module

public import SFLean.Full.Contrib.FKP.InnerResolvent

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped Topology

namespace SFLean.Full.W.FKP

open SFLean.Full.Contrib.FKP SFLean.Full.W.CC01.CFK

def wallInterior (U : Set R3) (n : ℕ) : Set R3 :=
  (Metric.cthickening (generatorTime n) Uᶜ)ᶜ

theorem generatorTime_antitone : Antitone generatorTime := by
  intro n m hnm
  unfold generatorTime
  gcongr

theorem wallInterior_open (U : Set R3) (n : ℕ) : IsOpen (wallInterior U n) :=
  Metric.isClosed_cthickening.isOpen_compl

theorem wallInterior_subset (U : Set R3) (n : ℕ) : wallInterior U n ⊆ U := by
  intro x hx
  by_contra hn
  exact hx (Metric.self_subset_cthickening Uᶜ hn)

theorem wallInterior_closure_subset (U : Set R3) (n : ℕ) :
    closure (wallInterior U n) ⊆ U := by
  have hc : closure (wallInterior U n) ⊆ (Metric.thickening (generatorTime n) Uᶜ)ᶜ :=
    closure_minimal (compl_subset_compl.mpr (Metric.thickening_subset_cthickening _ _))
      Metric.isOpen_thickening.isClosed_compl
  intro x hx
  by_contra hn
  exact hc hx (Metric.self_subset_thickening (generatorTime_pos n) Uᶜ hn)

theorem wallInterior_mono (U : Set R3) : Monotone (wallInterior U) := by
  intro n m hnm
  exact compl_subset_compl.mpr (Metric.cthickening_mono (generatorTime_antitone hnm) Uᶜ)

theorem wallInterior_eventually {U : Set R3} (hU : IsOpen U) {x : R3} (hx : x ∈ U) :
    ∀ᶠ n in atTop, x ∈ wallInterior U n := by
  have hn : x ∉ closure Uᶜ := by
    rw [hU.isClosed_compl.closure_eq]
    exact fun hn => hn hx
  exact generatorTime_tendsto.eventually
    (Metric.eventually_notMem_cthickening_of_infEDist_pos hn)

def innerConfiguration (N : ℕ) (U : Set R3) (a : ℝ) (n : ℕ) : Set (Ambient N) :=
  containerAllowed N (wallInterior U n) (a + generatorTime n)

theorem innerConfiguration_mono (N : ℕ) (U : Set R3) (a : ℝ) :
    Monotone (innerConfiguration N U a) := by
  intro n m hnm X hX
  refine ⟨fun i => wallInterior_mono U hnm (hX.1 i), ?_⟩
  intro i j hij
  have hs : a + generatorTime m ≤ a + generatorTime n := by
    linarith [generatorTime_antitone hnm]
  exact hs.trans_lt (hX.2 i j hij)

theorem innerConfiguration_closure_subset (N : ℕ) (U : Set R3) (a : ℝ) (n : ℕ) :
    closure (innerConfiguration N U a n) ⊆ containerAllowed N U a := by
  intro X hX
  constructor
  · intro i
    have hc : Continuous (fun Y : Ambient N => position Y i) := by unfold position; fun_prop
    have H : closure (innerConfiguration N U a n) ⊆
        (fun Y : Ambient N => position Y i) ⁻¹' closure (wallInterior U n) :=
      closure_minimal (fun Y hY => subset_closure (hY.1 i)) (isClosed_closure.preimage hc)
    exact wallInterior_closure_subset U n (H hX)
  · intro i j hij
    have hc : Continuous (fun Y : Ambient N => dist (position Y i) (position Y j)) := by
      unfold position
      fun_prop
    have H : closure (innerConfiguration N U a n) ⊆
        {Y : Ambient N | a + generatorTime n ≤ dist (position Y i) (position Y j)} :=
      closure_minimal (fun Y hY => (hY.2 i j hij).le) (isClosed_le continuous_const hc)
    exact (lt_add_of_pos_right a (generatorTime_pos n)).trans_le (H hX)

theorem innerConfiguration_eventually {N : ℕ} {U : Set R3} {a : ℝ} (hU : IsOpen U)
    {X : Ambient N} (hX : X ∈ containerAllowed N U a) :
    ∀ᶠ n in atTop, X ∈ innerConfiguration N U a n := by
  have hw : ∀ᶠ n in atTop, ∀ i, position X i ∈ wallInterior U n :=
    eventually_all.mpr (fun i => wallInterior_eventually hU (hX.1 i))
  have hd : ∀ᶠ n in atTop, ∀ i j, i ≠ j →
      a + generatorTime n < dist (position X i) (position X j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i ≠ j
    · have hh := generatorTime_tendsto.eventually (gt_mem_nhds (sub_pos.mpr (hX.2 i j hij)))
      filter_upwards [hh] with n hn
      intro _
      linarith
    · exact Eventually.of_forall (fun _ hn => (hij hn).elim)
  filter_upwards [hw, hd] with n hn hm
  exact ⟨hn, hm⟩

theorem innerConfiguration_compact_eventually {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : IsOpen U) {K : Set (Ambient N)} (hK : IsCompact K)
    (hKG : K ⊆ containerAllowed N U a) :
    ∀ᶠ n in atTop, K ⊆ innerConfiguration N U a n := by
  have hcover : K ⊆ ⋃ n, innerConfiguration N U a n := by
    intro X hX
    obtain ⟨n, hn⟩ := (innerConfiguration_eventually hU (hKG hX)).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (innerConfiguration N U a)
    (fun n => F2OP008.containerAllowed_isOpen N _ _ (wallInterior_open U n)) hcover
    (fun n m => ⟨max n m, innerConfiguration_mono N U a (le_max_left _ _),
      innerConfiguration_mono N U a (le_max_right _ _)⟩)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.trans (innerConfiguration_mono N U a hm)

/-- A tail makes every inner configuration set nonempty. No boundary regularity is used. -/
theorem ContainerInnerExhaustionStatement_holds : ContainerInnerExhaustionStatement := by
  intro N _ U a hU hb ha hne
  obtain ⟨X, hX⟩ := hne
  obtain ⟨k, hk⟩ := eventually_atTop.mp (innerConfiguration_eventually hU hX)
  let V := fun n => wallInterior U (n + k)
  let b := fun n => a + generatorTime (n + k)
  refine ⟨V, b, ?_, ?_, ?_⟩
  · intro n
    exact ⟨wallInterior_open U (n + k), hb.subset (wallInterior_subset U (n + k)),
      add_pos ha (generatorTime_pos (n + k)), ⟨X, hk (n + k) (by omega)⟩,
      innerConfiguration_closure_subset N U a (n + k)⟩
  · intro n m hnm
    exact innerConfiguration_mono N U a (Nat.add_le_add_right hnm k)
  · intro K hK hKG
    obtain ⟨m, hm⟩ := eventually_atTop.mp (innerConfiguration_compact_eventually hU hK hKG)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hm (n + k) (by omega)

end SFLean.Full.W.FKP
