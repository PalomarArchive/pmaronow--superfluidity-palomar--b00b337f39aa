module

public import SFLean.W.MGX079.Cell
public import SFLean.W.MGX079.Laws
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX079
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem image_closure_of_inverse {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [T2Space B] (f : A → B) (g : B → A)
    (hf : Continuous f) (hg : Continuous g) (s : Set A)
    (hgf : ∀ x ∈ s, g (f x) = x) : f '' closure s = closure (f '' s) := by
  have hgs : ∀ y ∈ f '' s, g y ∈ s := by
    rintro y ⟨x, hx, rfl⟩
    rwa [hgf x hx]
  have hfg : ∀ y ∈ closure (f '' s), f (g y) = y := by
    apply closure_minimal ?_ (isClosed_eq (hf.comp hg) continuous_id)
    rintro y ⟨x, hx, rfl⟩
    change f (g (f x)) = f x
    rw [hgf x hx]
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact map_mem_closure hf hx (fun _ h => ⟨_, h, rfl⟩)
  · intro y hy
    refine ⟨g y, ?_, hfg y hy⟩
    exact map_mem_closure hg hy hgs

def reverseJet (p : Problem) (F : Hilbert p →L[ℂ] Operators.ContainerL2 p.N)
    (u : Jet p) : Operators.ContainerJet p.N :=
  Operators.makeJet (F (Operators.scalar u)) (fun d => F (Operators.gradient u d))

theorem continuous_jetTransport (p : Problem)
    (E : Operators.ContainerL2 p.N →L[ℂ] Hilbert p) : Continuous (jetTransport p E) := by
  unfold jetTransport Operators.makeJet Operators.scalar Operators.gradient
  apply (PiLp.continuous_toLp 2 (fun _ : Option (Paths.Direction p.N) => Hilbert p)).comp
  apply continuous_pi
  intro d
  cases d <;> exact E.continuous.comp (PiLp.continuous_apply 2 _ _)

theorem continuous_reverseJet (p : Problem)
    (F : Hilbert p →L[ℂ] Operators.ContainerL2 p.N) : Continuous (reverseJet p F) := by
  unfold reverseJet Operators.makeJet Operators.scalar Operators.gradient
  apply (PiLp.continuous_toLp 2
    (fun _ : Option (Paths.Direction p.N) => Operators.ContainerL2 p.N)).comp
  apply continuous_pi
  intro d
  cases d <;> exact F.continuous.comp (PiLp.continuous_apply 2 _ _)

theorem smooth_scalar_supported (N : ℕ) (G : Set (Operators.Ambient N))
    (u : Operators.ContainerJet N) (hu : u ∈ euclideanSmoothJets N G) :
    Supported (Operators.ambientLaw N) G (Operators.scalar u) := by
  obtain ⟨f, -, -, hs, hf, hg, rfl⟩ := hu
  filter_upwards [hf.coeFn_toLp] with X hX
  intro hn
  rw [show Operators.scalar (Operators.makeJet (hf.toLp f)
    (fun d => (hg d).toLp (Operators.ambientDerivative N f d))) X = hf.toLp f X from rfl,
    hX]
  exact image_eq_zero_of_notMem_tsupport (fun h => hn (hs h))

theorem smooth_gradient_supported (N : ℕ) (G : Set (Operators.Ambient N))
    (u : Operators.ContainerJet N) (hu : u ∈ euclideanSmoothJets N G)
    (d : Paths.Direction N) :
    Supported (Operators.ambientLaw N) G (Operators.gradient u d) := by
  obtain ⟨f, -, -, hs, hf, hg, rfl⟩ := hu
  filter_upwards [(hg d).coeFn_toLp] with X hX
  intro hn
  change (hg d).toLp (Operators.ambientDerivative N f d) X = 0
  rw [hX, Operators.ambientDerivative,
    fderiv_of_notMem_tsupport ℝ (fun h => hn (hs h))]
  rfl

theorem reverse_transport_test (p : Problem)
    (E : Operators.ContainerL2 p.N →L[ℂ] Hilbert p)
    (F : Hilbert p →L[ℂ] Operators.ContainerL2 p.N) (hEF : ChartMaps p E F)
    (u : Operators.ContainerJet p.N)
    (hu : u ∈ euclideanSmoothJets p.N (euclideanDomain p)) :
    reverseJet p F (jetTransport p E u) = u := by
  apply WithLp.ofLp_injective 2
  funext d
  cases d with
  | none => exact (hEF.1 _ (smooth_scalar_supported p.N _ u hu)).2
  | some d => exact (hEF.1 _ (smooth_gradient_supported p.N _ u hu d)).2

theorem R04ClosureTransportStatement_holds :
    SFLean.Full.Magnetic.R04ClosureTransportStatement := by
  intro htest p hp E F hEF
  have ht := htest R01CellStatement_holds R02NamedLawsStatement_holds p hp E F hEF
  change jetTransport p E '' closure (euclideanSmoothJets p.N (euclideanDomain p)) =
    closure (smoothJets p)
  rw [image_closure_of_inverse (jetTransport p E) (reverseJet p F)
    (continuous_jetTransport p E) (continuous_reverseJet p F)
    (euclideanSmoothJets p.N (euclideanDomain p)) (reverse_transport_test p E F hEF), ht]

end SFLean.Full.W.MGX079
