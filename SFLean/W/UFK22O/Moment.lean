module

public import SFLean.W.UFK22O.MarkedKernel
public import SFLean.W.UFK07S.KernelAction
public import SFLean.W.UFK22S.KernelSandwich
public import SFLean.W.UFK22S.TimeLaw
public import SFLean.W.UFK20.PeriodicFieldSymmetry
public import SFLean.W.UFK09.PeriodicKernelReversal

@[expose] public section

/-! The first path moment of the zero-field periodic bridge kernel, and its identification
with the normalized insertion average of the zero evolution on both legs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK22O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

/-- The time-integrated marked kernel, i.e. the linear path moment. -/
def momentKernel (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)
    (κ : ι → ℝ) (G : Set (Periodic ι L)) (V : Periodic ι L → ℝ) (t : Duration)
    (x y : Periodic ι L) : ℝ :=
  t.val * ∫ u, markedKernel ι L κ G V t u x y ∂Fix2.OP.timeLaw

theorem timeLaw_probability : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨HFKA.timeLaw_mass⟩

theorem measurable_momentKernel (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (t : Duration) :
    Measurable (fun z : Periodic ι L × Periodic ι L => momentKernel ι L κ G V t z.1 z.2) := by
  let := timeLaw_probability
  have h := (measurable_markedKernel κ G hG V hV t).stronglyMeasurable.integral_prod_left'
    (μ := Fix2.OP.timeLaw)
  exact measurable_const.mul h.measurable

theorem momentKernel_abs_le (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, |V z| ≤ M) (t : Duration) (x y : Periodic ι L) :
    |momentKernel ι L κ G V t x y| ≤
      t.val * (M * (periodicMass ι L κ G (fun _ => 0) t x y).toReal) := by
  let := timeLaw_probability
  unfold momentKernel
  rw [abs_mul, abs_of_pos t.property]
  apply mul_le_mul_of_nonneg_left _ t.property.le
  have h := norm_integral_le_of_norm_le_const (μ := Fix2.OP.timeLaw)
    (f := fun u => markedKernel ι L κ G V t u x y)
    (C := M * (periodicMass ι L κ G (fun _ => 0) t x y).toReal)
    (Eventually.of_forall fun u => by
      simpa only [Real.norm_eq_abs] using markedKernel_abs_le κ hκ G hG V hV M hM hb t u x y)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

theorem timeLaw_integral_symm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Time → E) :
    ∫ u, φ (unitInterval.symm u) ∂Fix2.OP.timeLaw = ∫ s, φ s ∂Fix2.OP.timeLaw := by
  rw [UFK20.opTimeLaw_eq_volume]
  have hme := unitInterval.symmMeasurableEquiv.measurableEmbedding
  rw [unitInterval.coe_symmMeasurableEquiv] at hme
  exact unitInterval.measurePreserving_symm.integral_comp hme φ

theorem zero_kernel_row (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (P₀ : ℝ → UFK07S.Space ι L G →L[ℂ] UFK07S.Space ι L G)
    (hp₀ : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P₀)
    (a : Duration) (g : UFK07S.Space ι L G) :
    ((P₀ a.val g : UFK07S.Space ι L G) : PeriodicL2 ι L) =ᵐ[periodicLaw ι L]
      fun w => ∫ y, periodicKernel ι L κ G (fun _ => 0) a w y * (g : PeriodicL2 ι L) y
        ∂periodicLaw ι L :=
  UFK07S.represented_kernel_action κ hκ G hG P₀ hp₀ a.val a.property g

theorem zero_kernel_col (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (P₀ : ℝ → UFK07S.Space ι L G →L[ℂ] UFK07S.Space ι L G)
    (hp₀ : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P₀)
    (he₀ : Contrib.HFKA05.HeatEvolutionStatement P₀ 0)
    (a : Duration) (f : UFK07S.Space ι L G) :
    (fun w => star ((((P₀ a.val).adjoint f : UFK07S.Space ι L G) : PeriodicL2 ι L) w))
      =ᵐ[periodicLaw ι L] fun w => ∫ x, star ((f : PeriodicL2 ι L) x) *
        periodicKernel ι L κ G (fun _ => 0) a x w ∂periodicLaw ι L := by
  have hsa : (P₀ a.val).adjoint = P₀ a.val := (he₀.2.2.2.1 a.val a.property.le).adjoint_eq
  rw [hsa]
  filter_upwards [UFK07S.represented_kernel_action κ hκ G hG P₀ hp₀ a.val a.property f]
    with w hw
  rw [hw]
  simp only [UFK07S.kernelAction]
  change (starRingEnd ℂ) (∫ y, periodicKernel ι L κ G (fun _ => 0) ⟨a.val, a.property⟩ w y *
    (f : PeriodicL2 ι L) y ∂periodicLaw ι L) = _
  rw [← integral_conj]
  congr 1
  funext x
  rw [UFK09.periodicZeroKernel_hermitian ι L κ hκ G hG a x w]
  simp only [map_mul, starRingEnd_apply, star_star]
  ring

theorem marked_pairing_cut (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, |V z| ≤ M) (P₀ : ℝ → UFK07S.Space ι L G →L[ℂ] UFK07S.Space ι L G)
    (hp₀ : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P₀)
    (he₀ : Contrib.HFKA05.HeatEvolutionStatement P₀ 0)
    (f g : UFK07S.Space ι L G) (a b : Duration) :
    ∫ z, kernelPair (periodicLaw ι L) (fun x y =>
        (markedKernel ι L κ G V (addDuration a b) (PATH018.cutTime a b) x y : ℂ))
      (g : PeriodicL2 ι L) (f : PeriodicL2 ι L) z ∂((periodicLaw ι L).prod (periodicLaw ι L)) =
      inner ℂ f (P₀ a.val (HFKA05.compressedPotential (periodicLaw ι L) V hV M hb
        (periodicFormDomain ι L G) (P₀ b.val g))) := by
  let : IsFiniteMeasure (periodicLaw ι L) := HFKA06.periodicLaw_finite ι L
  have hcut : (fun x y =>
      (markedKernel ι L κ G V (addDuration a b) (PATH018.cutTime a b) x y : ℂ)) =
      fun x y => ∫ w, periodicKernel ι L κ G (fun _ => 0) a x w * (V w : ℂ) *
        periodicKernel ι L κ G (fun _ => 0) b w y ∂periodicLaw ι L := by
    funext x y
    exact markedKernel_cut κ hκ G hG V hV M hM hb a b x y
  rw [hcut]
  obtain ⟨C₀, hC₀, hb₀⟩ := HFKA06.periodicKernel_zero_uniform_bound ι L κ hκ a
  obtain ⟨C, hC, hbK⟩ := HFKA06.periodicKernel_zero_uniform_bound ι L κ hκ b
  exact UFK22S.kernel_sandwich_pairing (periodicLaw ι L) (periodicFormDomain ι L G)
    (periodicKernel ι L κ G (fun _ => 0) a) (periodicKernel ι L κ G (fun _ => 0) b)
    (HFKA06.measurable_periodicKernel_zero ι L κ hκ G hG a)
    (HFKA06.measurable_periodicKernel_zero ι L κ hκ G hG b) C₀ C hC₀ hC
    (hb₀ G hG) (hbK G hG) V hV M hM hb (P₀ a.val) (P₀ b.val) g f
    (zero_kernel_row κ hκ G hG P₀ hp₀ b g) (zero_kernel_col κ hκ G hG P₀ hp₀ he₀ a f)

end SFLean.Full.W.UFK22O
