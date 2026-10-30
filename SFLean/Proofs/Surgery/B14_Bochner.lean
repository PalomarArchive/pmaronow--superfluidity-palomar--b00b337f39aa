module

public import SFLean.Proofs.Surgery.B14_Common
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The four finite nonnegative products represent the signed Bochner product. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B14
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

lemma product_conversion {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hff : ∀ᵐ x ∂μ, f x ≠ ⊤) (hgf : ∀ᵐ x ∂μ, g x ≠ ⊤)
    (hfl : MemLp (fun x => (f x).toReal) 2 μ)
    (hgl : MemLp (fun x => (g x).toReal) 2 μ) :
    (∫⁻ x, f x * g x ∂μ) ≠ ⊤ ∧
    Integrable (fun x => (f x).toReal * (g x).toReal) μ ∧
    (∫ x, (f x).toReal * (g x).toReal ∂μ) = (∫⁻ x, f x * g x ∂μ).toReal := by
  have hi := hfl.integrable_mul hgl
  have hmul : ∀ᵐ x ∂μ, f x * g x ≠ ⊤ := by
    filter_upwards [hff, hgf] with x hx hy
    exact ENNReal.mul_ne_top hx hy
  refine ⟨?_, hi, ?_⟩
  · have hn := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hn
    have heq : (∫⁻ x, ‖(f x).toReal * (g x).toReal‖ₑ ∂μ) = ∫⁻ x, f x * g x ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hmul] with x hx
      rw [← ENNReal.toReal_mul, Real.enorm_toReal hx]
    exact (heq ▸ hn).ne
  · simpa only [Pi.mul_apply, ENNReal.toReal_mul] using
      integral_toReal (hf.mul hg).aemeasurable (hmul.mono fun _ h => h.lt_top)

lemma rate_ne_top {G : CellGeom Cell} {D : RowData I J Cell Grp}
    (RM : RouteMap G Skel) {a : Grp} (u : LabeledRoute G D a) (τ : I ≃ J) (Γ : Skel) :
    u.R RM τ Γ ≠ ⊤ := by
  unfold LabeledRoute.R selRate
  split <;> simp

theorem signed_bochner (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData)
    (hRev : LemSurgeryReverseStatement G D F RM p)
    (hL2 : DensityL2Statement G D F RM p) : SignedBochnerStatement G D F RM p := by
  intro hGood hComp hBall a b u v Γ Γ'
  have hu := hL2 hGood hComp hBall a u Γ
  have hv := hL2 hGood hComp hBall b v Γ'
  have hcu := (hRev.2.1 hGood a u Γ).1
  have hcv := (hRev.2.1 hGood b v Γ').1
  have hru : Measurable (fun x : State I J P => u.R RM x.matching Γ) :=
    measurable_state (f := fun τ _ => u.R RM τ Γ) (fun _ => measurable_const)
  have hrv : Measurable (fun x : State I J P => v.R RM x.matching Γ') :=
    measurable_state (f := fun τ _ => v.R RM τ Γ') (fun _ => measurable_const)
  have huf : ∀ᵐ x ∂F.μE, u.R RM x.matching Γ ≠ ⊤ :=
    Filter.Eventually.of_forall fun x => rate_ne_top RM u x.matching Γ
  have hvf : ∀ᵐ x ∂F.μE, v.R RM x.matching Γ' ≠ ⊤ :=
    Filter.Eventually.of_forall fun x => rate_ne_top RM v x.matching Γ'
  have hul := matching_memLp F hGood.1.2.2 (fun τ => (u.R RM τ Γ).toReal)
  have hvl := matching_memLp F hGood.1.2.2 (fun τ => (v.R RM τ Γ').toReal)
  have hii := product_conversion hcu hcv hu.1 hv.1 hu.2.1 hv.2.1
  have hio := product_conversion hcu hrv hu.1 hvf hu.2.1 hvl
  have hoi := product_conversion hru hcv huf hv.1 hul hv.2.1
  have hoo := product_conversion hru hrv huf hvf hul hvl
  have hs1 : Integrable (fun x : State I J P =>
      (incoming D F RM u Γ x.matching x.paths).toReal *
          (incoming D F RM v Γ' x.matching x.paths).toReal -
        (incoming D F RM u Γ x.matching x.paths).toReal * (v.R RM x.matching Γ').toReal) F.μE :=
    hii.2.1.sub hio.2.1
  have hs2 : Integrable (fun x : State I J P =>
      (incoming D F RM u Γ x.matching x.paths).toReal *
          (incoming D F RM v Γ' x.matching x.paths).toReal -
        (incoming D F RM u Γ x.matching x.paths).toReal * (v.R RM x.matching Γ').toReal -
        (u.R RM x.matching Γ).toReal * (incoming D F RM v Γ' x.matching x.paths).toReal) F.μE :=
    hs1.sub hoi.2.1
  refine ⟨⟨hii.1, hio.1, hoi.1, hoo.1⟩, ?_, ?_⟩
  · exact (hu.2.1.sub hul).integrable_mul (hv.2.1.sub hvl)
  · have hexp : (fun x : State I J P =>
        ((incoming D F RM u Γ x.matching x.paths).toReal - (u.R RM x.matching Γ).toReal) *
        ((incoming D F RM v Γ' x.matching x.paths).toReal - (v.R RM x.matching Γ').toReal)) =
        (fun x => (incoming D F RM u Γ x.matching x.paths).toReal *
            (incoming D F RM v Γ' x.matching x.paths).toReal -
          (incoming D F RM u Γ x.matching x.paths).toReal * (v.R RM x.matching Γ').toReal -
          (u.R RM x.matching Γ).toReal * (incoming D F RM v Γ' x.matching x.paths).toReal +
          (u.R RM x.matching Γ).toReal * (v.R RM x.matching Γ').toReal) := by
      funext x; ring
    rw [hexp, integral_add hs2 hoo.2.1,
      integral_sub hs1 hoi.2.1, integral_sub hii.2.1 hio.2.1,
      hii.2.2, hio.2.2, hoi.2.2, hoo.2.2]
    rfl

end SFLean.Surgery.B14
