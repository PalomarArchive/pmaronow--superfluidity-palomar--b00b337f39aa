module

public import SFLean.W.UFK11S.Representation
public import SFLean.W.UFK11S.KernelBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK11S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open SFLean.Full.Contrib.UFK

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fieldKernelPair_integrable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) (f g : EuclideanL2 ι)
    (hi0 : Integrable (kernelPair (euclideanLaw ι)
      (euclideanKernel ι κ G (fun _ => 0) t) f g)
      ((euclideanLaw ι).prod (euclideanLaw ι))) :
    Integrable (kernelPair (euclideanLaw ι) (euclideanKernel ι κ G V t) f g)
      ((euclideanLaw ι).prod (euclideanLaw ι)) := by
  refine (hi0.norm.const_mul (Real.exp (M*t.val))).mono' ?_ ?_
  · exact ((Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul
      (fieldKernel_measurable κ G hG V hV M hbound t)).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd) |>.aestronglyMeasurable
  · apply Eventually.of_forall
    intro z
    simp only [kernelPair, norm_mul, norm_star]
    calc
      _ ≤ ‖g z.1‖ * (Real.exp (M*t.val) *
          ‖euclideanKernel ι κ G (fun _ => 0) t z.1 z.2‖) * ‖f z.2‖ := by
        gcongr
        exact fieldKernel_norm_le_zero κ hκ G hG V hV M hbound t z.1 z.2
      _ = _ := by ring

theorem fieldKernel_operator (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Euclidean ι)) (hG : IsOpen G) (hzero : euclideanZeroEnergy ι κ G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) :
    ∃ T : Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
        Operators.physicalSpace (euclideanFormDomain ι G),
      ∀ f g : Operators.physicalSpace (euclideanFormDomain ι G),
        Integrable (kernelPair (euclideanLaw ι) (euclideanKernel ι κ G V t) f g)
          ((euclideanLaw ι).prod (euclideanLaw ι)) ∧
        inner ℂ g (T f) = ∫ z, kernelPair (euclideanLaw ι)
          (euclideanKernel ι κ G V t) f g z ∂((euclideanLaw ι).prod (euclideanLaw ι)) := by
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  obtain ⟨P₀, hpair₀, _⟩ := hzero
  have hi (f g : Operators.physicalSpace (euclideanFormDomain ι G)) :=
    fieldKernelPair_integrable κ hκ G hG V hV M hbound t f g
      (hpair₀ t.val t.property f g).1
  obtain ⟨C, hC, hb⟩ := fieldKernel_uniform_bound κ hκ G hG V hV M hbound t
  obtain ⟨T, hT⟩ := exists_kernel_operator (Operators.physicalSpace (euclideanFormDomain ι G))
    (euclideanKernel ι κ G V t) C hC hb hi
  exact ⟨T, fun f g => ⟨hi f g, hT f g⟩⟩

theorem EuclideanFieldPairingStatement_holds :
    SFLean.Full.Contrib.UFK.EuclideanFieldPairingStatement := by
  classical
  intro ι _ _ κ hκ G hG hzero V hV M _ hbound
  choose T hT using fieldKernel_operator κ hκ G hG hzero V hV M hbound
  let H := Operators.physicalSpace (euclideanFormDomain ι G)
  let P : ℝ → H →L[ℂ] H := fun s => if hs : 0 < s then T ⟨s, hs⟩ else 1
  refine ⟨P, ?_, ?_⟩
  · intro t ht f g
    simpa only [P, dite_eq_left ht] using hT ⟨t, ht⟩ f g
  · intro t ht
    simp only [P, dite_eq_right (not_lt.mpr ht)]

end SFLean.Full.W.UFK11S
