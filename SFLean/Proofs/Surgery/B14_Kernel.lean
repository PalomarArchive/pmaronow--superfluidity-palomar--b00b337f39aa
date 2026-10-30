module

public import SFLean.Proofs.Surgery.B14_Common
public import SFLean.Proofs.Surgery.B14_Rates
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public section

/-! Surgery kernels obtained by weighting finite coordinate-refresh kernels. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B14
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

def refresh (F : Fiber I J P) (S : Finset I) (τ : I ≃ J) :
    ProbabilityTheory.Kernel (State I J P) (State I J P) :=
  (ProbabilityTheory.Kernel.id.prod
    (ProbabilityTheory.Kernel.const (State I J P) (Measure.pi fun i : S => F.K i (τ i)))).map
    (fun z => ⟨τ, updateFinset z.1.paths S z.2⟩)

lemma measurable_refresh (S : Finset I) (τ : I ≃ J) :
    Measurable (fun z : State I J P × (S → P) =>
      (⟨τ, updateFinset z.1.paths S z.2⟩ : State I J P)) := by
  apply measurable_mk
  exact measurable_updateFinset'.comp
    ((measurable_paths.comp measurable_fst).prodMk measurable_snd)

lemma finite_refresh (F : Fiber I J P) (hF : FiberLaws F) (S : Finset I) (τ : I ≃ J) :
    ProbabilityTheory.IsFiniteKernel (refresh F S τ) := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  unfold refresh
  infer_instance

lemma lintegral_refresh (F : Fiber I J P) (hF : FiberLaws F) (S : Finset I) (τ : I ≃ J)
    {f : State I J P → ℝ≥0∞} (hf : Measurable f) (x : State I J P) :
    (∫⁻ y, f y ∂refresh F S τ x) =
      lmarginal (fun i => F.K i (τ i)) S (fun ω => f ⟨τ,ω⟩) x.paths := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  have hm : Measurable (fun z : State I J P × (S → P) =>
      f ⟨τ, updateFinset z.1.paths S z.2⟩) := hf.comp (measurable_refresh S τ)
  rw [refresh, ProbabilityTheory.Kernel.lintegral_map _ (measurable_refresh S τ) _ hf,
    ProbabilityTheory.Kernel.lintegral_id_prod hm]
  rfl

def weightedRefresh (F : Fiber I J P) (hF : FiberLaws F) (S : Finset I)
    (π : Equiv.Perm I) (rt : (I ≃ J) → ℝ≥0∞) (σ : I ≃ J) :
    ProbabilityTheory.Kernel (State I J P) (State I J P) :=
  letI := finite_refresh F hF S (ract σ π)
  ProbabilityTheory.Kernel.withDensity (refresh F S (ract σ π))
    (fun x y => (if x.matching = σ then rt σ else 0) *
      (F.ZS (ract σ π) S x.paths)⁻¹ * F.Φ S y.paths)

lemma measurable_weight (F : Fiber I J P) (hF : FiberLaws F) (S : Finset I)
    (π : Equiv.Perm I) (rt : (I ≃ J) → ℝ≥0∞) (σ : I ≃ J) :
    Measurable (Function.uncurry (fun x y : State I J P =>
      (if x.matching = σ then rt σ else 0) *
        (F.ZS (ract σ π) S x.paths)⁻¹ * F.Φ S y.paths)) := by
  exact ((measurable_state (f := fun τ _ => if τ = σ then rt σ else 0)
    (fun _ => measurable_const)).comp measurable_fst |>.mul
      (((measurable_zs F hF _ _).comp measurable_paths).comp measurable_fst).inv).mul
        (((measurable_phi F hF S).comp measurable_paths).comp measurable_snd)

lemma lintegral_weightedRefresh (F : Fiber I J P) (hF : FiberLaws F) (S : Finset I)
    (π : Equiv.Perm I) (rt : (I ≃ J) → ℝ≥0∞) (σ : I ≃ J)
    {f : State I J P → ℝ≥0∞} (hf : Measurable f) (x : State I J P) :
    (∫⁻ y, f y ∂weightedRefresh F hF S π rt σ x) =
      if x.matching = σ then F.qAct S π rt (fun τ ω => f ⟨τ,ω⟩) σ x.paths else 0 := by
  letI := finite_refresh F hF S (ract σ π)
  rw [weightedRefresh, ProbabilityTheory.Kernel.lintegral_withDensity _
    (measurable_weight F hF S π rt σ) _ hf,
    lintegral_refresh F hF S (ract σ π)]
  · simp only [lmarginal]
    have hg : Measurable (fun z : S → P => F.Φ S (updateFinset x.paths S z) *
        f ⟨ract σ π, updateFinset x.paths S z⟩) :=
      ((measurable_phi F hF S).comp measurable_updateFinset).mul
        (hf.comp (measurable_mk _ measurable_updateFinset))
    have heq := lintegral_const_mul (μ := Measure.pi fun i : S => F.K i (ract σ π i))
      ((if x.matching = σ then rt σ else 0) * (F.ZS (ract σ π) S x.paths)⁻¹) hg
    rw [show (∫⁻ z : S → P,
        ((if x.matching = σ then rt σ else 0) * (F.ZS (ract σ π) S x.paths)⁻¹ *
          F.Φ S (updateFinset x.paths S z)) * f ⟨ract σ π, updateFinset x.paths S z⟩
        ∂Measure.pi fun i : S => F.K i (ract σ π i)) =
        ((if x.matching = σ then rt σ else 0) * (F.ZS (ract σ π) S x.paths)⁻¹) *
          ∫⁻ z : S → P, F.Φ S (updateFinset x.paths S z) *
            f ⟨ract σ π, updateFinset x.paths S z⟩
          ∂Measure.pi fun i : S => F.K i (ract σ π i) from
      by simpa only [mul_assoc] using heq]
    by_cases hx : x.matching = σ <;>
      simp [hx, Fiber.qAct, lmarginal, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  · exact (measurable_const.mul ((measurable_phi F hF S).comp measurable_paths)).mul hf

def actionKernel (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (hF : FiberLaws F) (RM : RouteMap G Skel) (a : Grp) (Γ : Skel) :
    ProbabilityTheory.Kernel (State I J P) (State I J P) :=
  ∑ u : LabeledRoute G D a, ∑ σ : I ≃ J,
    weightedRefresh F hF u.selected u.perm (fun τ => u.R RM τ Γ) σ

lemma lintegral_actionKernel (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (hF : FiberLaws F) (RM : RouteMap G Skel) (a : Grp) (Γ : Skel)
    {f : State I J P → ℝ≥0∞} (hf : Measurable f) (x : State I J P) :
    (∫⁻ y, f y ∂actionKernel G D F hF RM a Γ x) =
      ∑ u : LabeledRoute G D a, F.qAct u.selected u.perm (fun τ => u.R RM τ Γ)
        (fun τ ω => f ⟨τ,ω⟩) x.matching x.paths := by
  simp only [actionKernel, _root_.sum_apply, lintegral_finsetSum_measure]
  apply sum_congr rfl
  intro u _
  simp_rw [lintegral_weightedRefresh F hF u.selected u.perm (fun τ => u.R RM τ Γ) _ hf x]
  simp

lemma qAct_one_le (F : Fiber I J P) (S : Finset I) (π : Equiv.Perm I)
    (rt : (I ≃ J) → ℝ≥0∞) (σ : I ≃ J) (ω : I → P) :
    F.qAct S π rt (fun _ _ => 1) σ ω ≤ rt σ := by
  change rt σ * (lmarginal (fun i => F.K i (ract σ π i)) S
    (fun z => F.Φ S z * 1) ω / F.ZS (ract σ π) S ω) ≤ rt σ
  simp only [mul_one]
  change rt σ * (F.ZS (ract σ π) S ω / F.ZS (ract σ π) S ω) ≤ rt σ
  calc
    _ = (F.ZS (ract σ π) S ω / F.ZS (ract σ π) S ω) * rt σ := mul_comm _ _
    _ ≤ 1 * rt σ := _root_.mul_le_mul_left ENNReal.div_self_le_one _
    _ = rt σ := one_mul _

lemma mass_actionKernel_le_one (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (hF : FiberLaws F) (RM : RouteMap G Skel)
    (hrow : RowLaws D) (h5a : H5a D RM) (a : Grp) (Γ : Skel) (x : State I J P) :
    actionKernel G D F hF RM a Γ x Set.univ ≤ 1 := by
  have heq := lintegral_actionKernel G D F hF RM a Γ (f := fun _ => 1) measurable_const x
  simp only [lintegral_one] at heq
  rw [heq]
  exact (sum_le_sum fun u _ => qAct_one_le F u.selected u.perm _ _ _).trans
    (sum_rates_le_one RM hrow h5a a x.matching Γ)

lemma markov_completion {X : Type*} [MeasurableSpace X]
    (q : ProbabilityTheory.Kernel X X) (hq : ∀ x, q x Set.univ ≤ 1) :
    ProbabilityTheory.IsMarkovKernel
      (q + ProbabilityTheory.Kernel.withDensity ProbabilityTheory.Kernel.id
        (fun x _ => 1 - q x Set.univ)) := by
  have hm : Measurable (Function.uncurry (fun x _ : X => 1 - q x Set.univ)) :=
    measurable_const.sub ((q.measurable_coe MeasurableSet.univ).comp measurable_fst)
  constructor
  intro x
  constructor
  rw [add_apply, Measure.add_apply,
    ProbabilityTheory.Kernel.withDensity_apply' _ hm x Set.univ]
  simp only [Measure.restrict_univ, lintegral_const, ProbabilityTheory.Kernel.id_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ x), mul_one]
  exact add_tsub_cancel_of_le (hq x)

theorem kernel_realization (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData) : KernelRealizationStatement G D F RM p := by
  intro hGood a Γ
  let q := actionKernel G D F hGood.1.2.2.1 RM a Γ
  have hq : ∀ x, q x Set.univ ≤ 1 :=
    mass_actionKernel_le_one G D F hGood.1.2.2.1 RM hGood.1.2.1 hGood.2.2.2 a Γ
  refine ⟨q, q + ProbabilityTheory.Kernel.withDensity ProbabilityTheory.Kernel.id
    (fun x _ => 1 - q x Set.univ), hq, markov_completion q hq, rfl, ?_⟩
  intro f hf x
  exact lintegral_actionKernel G D F hGood.1.2.2.1 RM a Γ hf x

end SFLean.Surgery.B14
