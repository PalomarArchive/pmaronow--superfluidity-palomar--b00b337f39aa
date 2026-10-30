module

public import SFLean.Full.Contrib.HFKA.Nodes
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.HFKA

open SFLean.Full.Contrib.HFKA SFLean.Full.Contrib.BHYP

theorem bufferTime_pos (n : ℕ) : 0 < bufferTime n := by
  unfold bufferTime
  positivity

theorem bufferTime_antitone : Antitone bufferTime := by
  intro n m hnm
  unfold bufferTime
  gcongr

theorem bufferTime_tendsto : Tendsto bufferTime atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem innerDomain_open {ι : Type} [Fintype ι] (G : Set (Euclidean ι)) (n : ℕ) :
    IsOpen (innerDomain G n) :=
  Metric.isOpen_ball.inter Metric.isClosed_cthickening.isOpen_compl

theorem innerDomain_bounded {ι : Type} [Fintype ι] (G : Set (Euclidean ι)) (n : ℕ) :
    Bornology.IsBounded (innerDomain G n) :=
  Metric.isBounded_ball.subset inter_subset_left

theorem innerDomain_closure_subset {ι : Type} [Fintype ι]
    (G : Set (Euclidean ι)) (n : ℕ) : closure (innerDomain G n) ⊆ G := by
  have hc : closure (innerDomain G n) ⊆ (Metric.thickening (bufferTime n) Gᶜ)ᶜ :=
    closure_minimal
      (inter_subset_right.trans
        (compl_subset_compl.mpr (Metric.thickening_subset_cthickening _ _)))
      Metric.isOpen_thickening.isClosed_compl
  intro x hx
  by_contra hn
  exact hc hx (Metric.self_subset_thickening (bufferTime_pos n) Gᶜ hn)

theorem innerDomain_mono {ι : Type} [Fintype ι] (G : Set (Euclidean ι)) :
    Monotone (innerDomain G) := by
  intro n m hnm x hx
  exact ⟨Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hnm 1) hx.1,
    (compl_subset_compl.mpr (Metric.cthickening_mono (bufferTime_antitone hnm) Gᶜ)) hx.2⟩

theorem innerDomain_eventually {ι : Type} [Fintype ι] {G : Set (Euclidean ι)}
    (hG : IsOpen G) {x : Euclidean ι} (hx : x ∈ G) :
    ∀ᶠ n in atTop, x ∈ innerDomain G n := by
  have hn : x ∉ closure Gᶜ := by
    rw [hG.isClosed_compl.closure_eq]
    exact fun hn => hn hx
  have hwall := bufferTime_tendsto.eventually
    (Metric.eventually_notMem_cthickening_of_infEDist_pos hn)
  have hball : ∀ᶠ n : ℕ in atTop, dist x 0 < (n : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (dist x 0 - 1)) |>.mono (fun n hn => by linarith)
  filter_upwards [hwall, hball] with n hw hb
  exact ⟨hb, hw⟩

theorem innerDomain_compact_eventually {ι : Type} [Fintype ι]
    {G : Set (Euclidean ι)} (hG : IsOpen G) {K : Set (Euclidean ι)}
    (hK : IsCompact K) (hKG : K ⊆ G) : ∀ᶠ n in atTop, K ⊆ innerDomain G n := by
  have hcover : K ⊆ ⋃ n, innerDomain G n := by
    intro x hx
    obtain ⟨n, hn⟩ := (innerDomain_eventually hG (hKG hx)).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (innerDomain G)
    (innerDomain_open G) hcover
    (fun n m => ⟨max n m, innerDomain_mono G (le_max_left _ _),
      innerDomain_mono G (le_max_right _ _)⟩)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.trans (innerDomain_mono G hm)

theorem EuclideanInnerGeometryStatement_holds : EuclideanInnerGeometryStatement := by
  intro ι _ _ G hG
  exact ⟨fun n => ⟨innerDomain_open G n, innerDomain_bounded G n,
    (innerDomain_bounded G n).isCompact_closure, innerDomain_closure_subset G n⟩,
    innerDomain_mono G, fun K hK hKG => innerDomain_compact_eventually hG hK hKG⟩

theorem diagonalScale_continuous {ι : Type} [Fintype ι] (κ : ι → ℝ) :
    Continuous (diagonalScale κ) := by
  unfold diagonalScale
  fun_prop

theorem scaledDomain_open {ι : Type} [Fintype ι] (κ : ι → ℝ)
    {G : Set (Euclidean ι)} (hG : IsOpen G) : IsOpen (scaledDomain κ G) :=
  hG.preimage (diagonalScale_continuous κ)

theorem diagonalScale_bridge (ι : Type) [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Defs.Paths.Duration)
    (x y : Euclidean ι) (noise : ι → Defs.Paths.Noise) (s : Defs.Paths.Time) :
    bridgePoint ι κ t (diagonalScale κ x) (diagonalScale κ y) noise s =
      diagonalScale κ (bridgePoint ι (fun _ => 1) t x y noise s) := by
  ext i
  have hs : Real.sqrt (2*κ i*t.val) = Real.sqrt (κ i) * Real.sqrt (2*t.val) := by
    rw [show 2*κ i*t.val = κ i*(2*t.val) by ring, Real.sqrt_mul (hκ i).le]
  dsimp [bridgePoint, diagonalScale]
  rw [hs]
  simp only [mul_one]
  ring

theorem periodicCover_open (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : Operators.Length) {G : Set (Periodic ι L)} (hG : IsOpen G) :
    IsOpen (periodicCover ι L G) := by
  apply hG.preimage
  unfold periodicProject
  fun_prop

end SFLean.Full.W.HFKA
