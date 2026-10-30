module

public import SFLean.Full.Torus.DilationNodes
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.W.LTX005
open SFLean.Full.Operators SFLean.Full.Torus

def scalarPullback (h : L2DilationStatement) (N : ℕ) (L s : Length)
    (f : TorusL2 N (scaledSide L s)) : TorusL2 N L :=
  (h N L s f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).1.toLp
    (scaleFunction N L s f)

theorem scalarPullback_coe (h : L2DilationStatement) (N : ℕ) (L s : Length)
    (f : TorusL2 N (scaledSide L s)) :
    scalarPullback h N L s f =ᵐ[torusLaw N L] scaleFunction N L s f :=
  MemLp.coeFn_toLp _

theorem scalarPullback_isometry (h : L2DilationStatement) (N : ℕ) (L s : Length) :
    Isometry (scalarPullback h N L s) := by
  intro f g
  unfold scalarPullback
  rw [Lp.edist_toLp_toLp, Lp.edist_def]
  have he := (h N L s (⇑f - ⇑g)
    ((Lp.stronglyMeasurable f).measurable.sub (Lp.stronglyMeasurable g).measurable)
    ((Lp.memLp f).sub (Lp.memLp g))).2
  convert he using 1
  congr 1
  ext X
  simp only [Pi.sub_apply, scaleFunction]
  ring

def jetWeight (N : ℕ) (s : Length) (p : Option (Direction N)) : ℂ :=
  p.elim 1 (fun _ => (s.val : ℂ)⁻¹)

theorem jetWeight_ne_zero (N : ℕ) (s : Length) (p : Option (Direction N)) :
    jetWeight N s p ≠ 0 := by
  cases p with
  | none => exact one_ne_zero
  | some p =>
    simp only [jetWeight, Option.elim_some, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
    exact ne_of_gt s.property

def jetPullback (h : L2DilationStatement) (N : ℕ) (L s : Length)
    (u : TorusJet N (scaledSide L s)) : TorusJet N L :=
  WithLp.toLp 2 (fun p => jetWeight N s p • scalarPullback h N L s (u.ofLp p))

theorem jetPullback_isClosedEmbedding (h : L2DilationStatement) (N : ℕ) (L s : Length) :
    Topology.IsClosedEmbedding (jetPullback h N L s) := by
  let F (p : Option (Direction N)) (f : TorusL2 N (scaledSide L s)) : TorusL2 N L :=
    jetWeight N s p • scalarPullback h N L s f
  have hF (p : Option (Direction N)) : Topology.IsClosedEmbedding (F p) :=
    (Homeomorph.smulOfNeZero (jetWeight N s p) (jetWeight_ne_zero N s p)).isClosedEmbedding.comp
      (scalarPullback_isometry h N L s).isClosedEmbedding
  exact (PiLp.homeomorph 2 (fun _ : Option (Direction N) => TorusL2 N L)).symm.isClosedEmbedding.comp
    ((Topology.IsClosedEmbedding.piMap hF).comp
      (PiLp.homeomorph 2
        (fun _ : Option (Direction N) => TorusL2 N (scaledSide L s))).isClosedEmbedding)

theorem jetPullback_scaling (h : L2DilationStatement) (N : ℕ) (L s : Length)
    (u : TorusJet N (scaledSide L s)) : JetScaling N L s u (jetPullback h N L s u) := by
  constructor
  · filter_upwards [scalarPullback_coe h N L s (scalar u)] with X he
    simpa only [scalar, jetPullback, WithLp.ofLp_toLp, jetWeight, Option.elim_none,
      one_smul, scaleFunction] using he
  · intro j
    change ∀ᵐ X ∂torusLaw N L,
      (((s.val : ℂ)⁻¹) • scalarPullback h N L s (gradient u j)) X = _
    filter_upwards [Lp.coeFn_smul ((s.val : ℂ)⁻¹)
      (scalarPullback h N L s (gradient u j)), scalarPullback_coe h N L s (gradient u j)]
      with X hc he
    rw [hc]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [he]
    simp only [scaleFunction]
    ring

theorem jetScaling_eq_pullback (h : L2DilationStatement) (N : ℕ) (L s : Length)
    (u : TorusJet N (scaledSide L s)) (v : TorusJet N L)
    (hv : JetScaling N L s u v) : v = jetPullback h N L s u := by
  have hp := jetPullback_scaling h N L s u
  apply WithLp.ofLp_injective 2
  funext p
  apply Lp.ext
  cases p with
  | none =>
    filter_upwards [hv.1, hp.1] with X hX hX'
    exact hX.trans hX'.symm
  | some p =>
    filter_upwards [hv.2 p, hp.2 p] with X hX hX'
    exact hX.trans hX'.symm

theorem jetPullback_smooth_image (h : L2DilationStatement) (hs : SmoothDilationStatement)
    (N : ℕ) (L s : Length) (a : ℝ) (ha : 0 < a) :
    jetPullback h N L s '' torusSmoothJets N (scaledSide L s) (a / s.val) =
      torusSmoothJets N L a := by
  obtain ⟨hforward, hbackward⟩ := hs h N L s a ha
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, he⟩ := hforward u hu
    rwa [jetScaling_eq_pullback h N L s u v he] at hv
  · intro v hv
    obtain ⟨u, hu, he⟩ := hbackward v hv
    exact ⟨u, hu, (jetScaling_eq_pullback h N L s u v he).symm⟩

theorem jetPullback_domain_image (h : L2DilationStatement) (hs : SmoothDilationStatement)
    (N : ℕ) (L s : Length) (a : ℝ) (ha : 0 < a) :
    jetPullback h N L s '' torusFormDomain N (scaledSide L s) (a / s.val) =
      torusFormDomain N L a := by
  have hc := jetPullback_isClosedEmbedding h N L s
  change jetPullback h N L s '' closure (torusSmoothJets N (scaledSide L s) (a / s.val)) =
    closure (torusSmoothJets N L a)
  rw [← hc.isClosedMap.closure_image_eq_of_continuous hc.continuous,
    jetPullback_smooth_image h hs N L s a ha]

theorem ClosureDilationStatement_holds : SFLean.Full.Torus.ClosureDilationStatement := by
  intro h hs N L s a ha
  have he := jetPullback_domain_image h hs N L s a ha
  constructor
  · intro u hu
    refine ⟨jetPullback h N L s u, ?_, jetPullback_scaling h N L s u⟩
    rw [← he]
    exact ⟨u, hu, rfl⟩
  · intro v hv
    rw [← he] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, hu, jetPullback_scaling h N L s u⟩

end SFLean.Full.W.LTX005
