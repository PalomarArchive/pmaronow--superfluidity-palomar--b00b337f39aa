module

public import SFLean.Full.Fix2.MAG.ContainerNodes
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-! A continuous inverse on smooth jets transports their closures locally. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Fix2.MAG
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem image_closure_of_inverse_on {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (T : X → Y) (S : Y → X) (A : Set X)
    (hT : Continuous T) (hS : Continuous S)
    (hleft : ∀ x ∈ A, S (T x) = x) :
    T '' closure A = closure (T '' A) := by
  apply Subset.antisymm (image_closure_subset_closure_image hT)
  intro y hy
  have hSA : S '' (T '' A) ⊆ A := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa only [hleft x hx] using hx
  have hSy : S y ∈ closure A :=
    closure_mono hSA ((image_closure_subset_closure_image hS) ⟨y, hy, rfl⟩)
  have hright : Set.EqOn (T ∘ S) id (T '' A) := by
    rintro _ ⟨x, hx, rfl⟩
    change T (S (T x)) = T x
    rw [hleft x hx]
  exact ⟨S y, hSy, hright.closure (hT.comp hS) continuous_id hy⟩

def mapJet {H K ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (E : H →L[ℂ] K) (u : Operators.FormJet H ι) : Operators.FormJet K ι :=
  Operators.makeJet (E (Operators.scalar u)) (fun d => E (Operators.gradient u d))

theorem continuous_mapJet {H K ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (E : H →L[ℂ] K) : Continuous (mapJet (ι := ι) E) := by
  unfold mapJet Operators.makeJet Operators.scalar Operators.gradient
  apply (PiLp.continuous_toLp 2 (fun _ : Option ι => K)).comp
  apply continuous_pi
  intro d
  cases d <;> dsimp only [Option.elim] <;> fun_prop

theorem smoothJet_supported {N : ℕ} {U : Set R3} {a : ℝ}
    (u : Operators.ContainerJet N) (hu : u ∈ Operators.containerSmoothJets N U a) :
    Supported (Operators.ambientLaw N) (Operators.containerAllowed N U a) (Operators.scalar u) ∧
    ∀ d, Supported (Operators.ambientLaw N) (Operators.containerAllowed N U a)
      (Operators.gradient u d) := by
  obtain ⟨f, _, _, hsupp, _, hf, hg, rfl⟩ := hu
  constructor
  · filter_upwards [hf.coeFn_toLp] with X hX
    intro hout
    change hf.toLp f X = 0
    rw [hX]
    exact image_eq_zero_of_notMem_tsupport (fun h => hout (hsupp h))
  · intro d
    filter_upwards [(hg d).coeFn_toLp] with X hX
    intro hout
    change (hg d).toLp (Operators.ambientDerivative N f d) X = 0
    rw [hX]
    unfold Operators.ambientDerivative
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hout (hsupp h))]
    rfl

theorem containerClosureV2 : N19ContainerClosureStatementV2 := by
  intro g hg M offset center field mode b R p hp he E F hEF htest
  have hinv : ∀ u ∈ Operators.containerSmoothJets g.N (container g) g.exclusion,
      mapJet F (mapJet E u) = u := by
    intro u hu
    obtain ⟨hs, hd⟩ := smoothJet_supported u hu
    apply PiLp.ext
    intro d
    cases d with
    | none => exact (hEF.1 (Operators.scalar u) hs).2
    | some d => exact (hEF.1 (Operators.gradient u d) (hd d)).2
  have hc := image_closure_of_inverse_on (mapJet E) (mapJet F)
    (Operators.containerSmoothJets g.N (container g) g.exclusion)
    (continuous_mapJet E) (continuous_mapJet F) hinv
  change mapJet E '' closure (Operators.containerSmoothJets g.N (container g) g.exclusion) =
    closure (symSmoothJets p)
  rw [hc]
  change closure (containerJetTransport g p rfl E ''
    Operators.containerSmoothJets g.N (container g) g.exclusion) = _
  rw [htest]

end SFLean.Full.Fix2.MAG
