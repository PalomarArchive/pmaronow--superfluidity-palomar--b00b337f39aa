module

public import SFLean.Full.Contrib.CC01.Model.Row.PhysicalGibbs
public import SFLean.Proofs.Surgery.B6
public import SFLean.Proofs.Surgery.B1
public import SFLean.Proofs.Surgery.B2Split
public import SFLean.Proofs.Surgery.A3
public import SFLean.Proofs.Surgery.A1Index
public import SFLean.Proofs.Surgery.A1
public import SFLean.Proofs.Surgery.B5

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI SFLean.Full.NCRI.Local SFLean.Surgery

theorem qAct_constant {I J P : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [MeasurableSpace P]
    (F : Fiber I J P) (hF : FiberLaws F) (S : Finset I) (π : Equiv.Perm I)
    (rt : (I ≃ J) → ℝ≥0∞) (σ : I ≃ J) (ω : I → P) (b : ℝ≥0∞) :
    F.qAct S π rt (fun _ _ => b) σ ω = b * F.qAct S π rt (fun _ _ => 1) σ ω := by
  have hm : lmarginal (fun i => F.K i (ract σ π i)) S (fun z => F.Φ S z * b) ω =
      b * F.ZS (ract σ π) S ω := by
    change (∫⁻ y : S → P, F.Φ S (Function.updateFinset ω S y) * b
      ∂Measure.pi fun i : S => F.K i.val (ract σ π i.val)) =
      b * ∫⁻ y : S → P, F.Φ S (Function.updateFinset ω S y)
        ∂Measure.pi fun i : S => F.K i.val (ract σ π i.val)
    exact (lintegral_mul_const b
      ((B10.measurable_Φ F hF S).comp measurable_updateFinset)).trans (mul_comm _ _)
  simp only [Fiber.qAct, hm, mul_one, div_eq_mul_inv, Fiber.ZS]
  ac_rfl

theorem qAct_one_update {I J P : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [MeasurableSpace P]
    (F : Fiber I J P) (S : Finset I) (π : Equiv.Perm I)
    (rt : (I ≃ J) → ℝ≥0∞) (σ : I ≃ J) (i : I) (hi : i ∈ S) (ω : I → P) (w : P) :
    F.qAct S π rt (fun _ _ => 1) σ (Function.update ω i w) =
      F.qAct S π rt (fun _ _ => 1) σ ω := by
  simp only [Fiber.qAct, mul_one, Fiber.ZS]
  rw [lmarginal_update_of_mem _ hi]

theorem cDens_update {I J P : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [MeasurableSpace P]
    (F : Fiber I J P) (S : Finset I) (π : Equiv.Perm I)
    (rt : (I ≃ J) → ℝ≥0∞) (τ : I ≃ J) (i : I) (hi : i ∈ S) (ω : I → P) (w : P) :
    F.cDens S π rt τ (Function.update ω i w) = F.cDens S π rt τ ω := by
  unfold Fiber.cDens Fiber.ZS
  rw [lmarginal_update_of_mem _ hi, lmarginal_update_of_mem _ hi]

theorem mean_reverse_density {I J P : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [MeasurableSpace P]
    (F : Fiber I J P) (hF : FiberLaws F) (S : Finset I) (π : Equiv.Perm I)
    (hπ : ∀ i ∉ S, π i = i) (rt : (I ≃ J) → ℝ≥0∞)
    (f : (I ≃ J) → (I → P) → ℝ≥0∞) (hf : ∀ τ, Measurable (f τ)) :
    F.mean (F.qAct S π rt f) = F.mean (fun τ ω => F.cDens S π rt τ ω * f τ ω) := by
  have hc (τ : I ≃ J) : Measurable (F.cDens S π rt τ) :=
    (measurable_const.mul (B10.measurable_ZS F hF _ _)).div (B10.measurable_ZS F hF _ _)
  rw [F.mean_eq_sum (B10.measurable_Φ F hF Finset.univ) _
      (B7.measurable_qact F hF S π rt hf),
    F.mean_eq_sum (B10.measurable_Φ F hF Finset.univ)
      (fun τ ω => F.cDens S π rt τ ω * f τ ω) (fun τ => (hc τ).mul (hf τ))]
  congr 1
  rcases isEmpty_or_nonempty (I → P) with h | ⟨⟨ω⟩⟩
  · simp [Fiber.pathMeasure, lintegral_of_isEmpty]
  · exact reverse_density_algebra F hF (node_b1 I P)
      (node_b2_split F (node_b1 I P)) S π hπ rt f hf ω

theorem source_refresh_row_le (hLocal : Local.PackageStatement)
    (d : Context) (hd : d.ready) (E : Exposed d.parameters) (hE : attained d.parameters E)
    (a : ℕ) (u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) a)
    (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (i : ↥(Concrete.rowSet d.parameters E)) (hi : i ∈ u.selected)
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    let F := Concrete.localFiber d.parameters E
    let rt := fun τ => u.R (SFLean.Full.Routes.areaRouteMap d.H (Concrete.corner d)) τ Γ
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
        F.mean (fun τ ω => F.qAct u.selected u.perm rt (fun _ _ => 1) τ ω *
          fiberRowTest d E i f τ ω) ≤
      F.mean (fun τ ω => F.qAct u.selected u.perm rt (fun _ _ => 1) τ ω *
        fiberRowBridgeTest d E i f τ ω) := by
  dsimp only
  apply physical_gibbs_mean_row_le hLocal d hd E hE i
  · intro τ
    exact B7.measurable_qact _ (Concrete.localFiber_laws d.parameters E) _ _ _
      (fun _ => measurable_const) τ
  · intro τ ω w
    exact qAct_one_update _ _ _ _ τ i hi ω w
  · intro τ ω hnon
    have hr : u.R (SFLean.Full.Routes.areaRouteMap d.H (Concrete.corner d)) τ Γ ≠ 0 := by
      intro hz
      apply hnon
      simp only [Fiber.qAct, hz, zero_mul]
    exact a3_crossed_of_accessible (b5_accessible_of_rate_pos _ _ _ u τ Γ (pos_iff_ne_zero.mpr hr) i hi)
  · exact hf

theorem target_refresh_row_le (hLocal : Local.PackageStatement)
    (d : Context) (hd : d.ready) (E : Exposed d.parameters) (hE : attained d.parameters E)
    (a : ℕ) (u : LabeledRoute (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) a)
    (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (i : ↥(Concrete.rowSet d.parameters E)) (hi : i ∈ u.selected)
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    let F := Concrete.localFiber d.parameters E
    let rt := fun τ => u.R (SFLean.Full.Routes.areaRouteMap d.H (Concrete.corner d)) τ Γ
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
        F.mean (F.qAct u.selected u.perm rt (fiberRowTest d E i f)) ≤
      F.mean (F.qAct u.selected u.perm rt (fiberRowBridgeTest d E i f)) := by
  let F := Concrete.localFiber d.parameters E
  let rt := fun τ => u.R (SFLean.Full.Routes.areaRouteMap d.H (Concrete.corner d)) τ Γ
  have hF := Concrete.localFiber_laws d.parameters E
  have hπ : ∀ j ∉ u.selected, u.perm j = j := by
    intro j hj
    exact u.2.perm_apply_of_notMem (by simpa only [LabeledRoute.selected, Labeling.selected,
      List.mem_toFinset] using hj)
  have htest : ∀ τ, Measurable (fiberRowTest d E i f τ) := fun τ =>
    hf.comp (measurable_const.prodMk (measurable_pi_apply i))
  have hbridge : ∀ τ, Measurable (fiberRowBridgeTest d E i f τ) := fun _ => measurable_const
  dsimp only
  rw [mean_reverse_density F hF u.selected u.perm hπ rt _ htest,
    mean_reverse_density F hF u.selected u.perm hπ rt _ hbridge]
  apply physical_gibbs_mean_row_le hLocal d hd E hE i
  · intro τ
    exact (measurable_const.mul (B10.measurable_ZS F hF _ _)).div (B10.measurable_ZS F hF _ _)
  · intro τ ω w
    exact cDens_update F _ _ _ τ i hi ω w
  · intro τ ω hnon
    have hr : rt (ract τ u.perm⁻¹) ≠ 0 := by
      intro hz
      apply hnon
      change rt (ract τ u.perm⁻¹) * _ / _ = 0
      simp only [hz, div_eq_mul_inv, zero_mul]
    have hApi := (node_a1 (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E)).1
    have hIndex := node_a1_index (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E)
      (node_a1 _ _)
    have hA := b5_accessible_of_rate_pos _ _ _ u (ract τ u.perm⁻¹) Γ (pos_iff_ne_zero.mpr hr)
    have hx := (a3_forward_sectors hApi hIndex u (ract τ u.perm⁻¹) hA i hi).2
    have he : ract (ract τ u.perm⁻¹) u.perm = τ := by
      ext j
      simp [ract]
    rwa [he] at hx
  · exact hf

end SFLean.Full.Contrib.CC01.Model.Row
