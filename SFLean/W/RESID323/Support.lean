module

public import SFLean.W.RESID323.Tensor
public import SFLean.W.RESID323.SupportedProduct
public import SFLean.W.THW018.ContainerDensity
public import SFLean.W.DEDUP02.Comparison

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID323
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219
open SFLean.Full.Contrib.RESID323

theorem free_allowed_iff (U : Set Point) (j : ℕ) (X : Config j) :
    X ∈ allowed (.container U) (-1) j univ ↔ ∀ i, X i ∈ U := by
  constructor
  · exact fun h i => (h.1 i).1
  · intro h
    refine ⟨fun i => ⟨h i, mem_univ _⟩, ?_⟩
    intro i k _
    dsimp [distance]
    linarith [Real.sqrt_nonneg (∑ c : Fin 3, (X i c - X k c) ^ 2)]

theorem free_allowed_split (U : Set Point) (n k : ℕ) (X : Config (n + k)) :
    X ∈ allowed (.container U) (-1) (n + k) univ ↔
      (THW079.splitConfig n k X).1 ∈ allowed (.container U) (-1) n univ ∧
      (THW079.splitConfig n k X).2 ∈ allowed (.container U) (-1) k univ := by
  simp only [free_allowed_iff]
  constructor
  · intro h
    exact ⟨fun i => h (Fin.castAdd k i), fun i => h (Fin.natAdd n i)⟩
  · rintro ⟨h, h'⟩ i
    induction i using Fin.addCases with
    | left i => exact h i
    | right i => exact h' i

theorem oneParticle_carrier_eq (U : Set Point) :
    scalarCarrier (.container U) (-1) 1 false =
      scalarCarrier (.container U) (-1) 1 true := by
  unfold scalarCarrier
  simp only [DEDUP02.oneParticle_formDomain_eq]

theorem closedSpan_separates {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : I → H) (f : H)
    (hf : f ∈ closure (Submodule.span ℂ (range e) : Set H))
    (horth : ∀ i, inner ℂ (e i) f = 0) : f = 0 := by
  have hs : Submodule.span ℂ (range e) ≤ (innerSL ℂ f).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact inner_eq_zero_symm.mpr (horth i)
  have hh := (Submodule.span ℂ (range e)).topologicalClosure_minimal hs
    (innerSL ℂ f).isClosed_ker hf
  exact inner_self_eq_zero.mp hh

theorem tensorConfig_supported (U : Set Point) (n k : ℕ)
    (u : Scalar (.container U) n) (v : Scalar (.container U) k)
    (hu : ∀ᵐ X ∂configLaw (.container U) n,
      X ∉ allowed (.container U) (-1) n univ → u X = 0)
    (hv : ∀ᵐ X ∂configLaw (.container U) k,
      X ∉ allowed (.container U) (-1) k univ → v X = 0) :
    ∀ᵐ X ∂configLaw (.container U) (n + k),
      X ∉ allowed (.container U) (-1) (n + k) univ →
        THW079.tensorConfig (.container U) n k v u X = 0 := by
  let := THW079.configLaw_sigmaFinite (.container U) n
  let := THW079.configLaw_sigmaFinite (.container U) k
  have hleft := (THW079.splitConfig_preserving (.container U) n k).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae hu)
  have hright := (THW079.splitConfig_preserving (.container U) n k).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae hv)
  filter_upwards [THW079.coe_tensorConfig (.container U) n k v u, hleft, hright]
    with X hX hL hR
  intro hnot
  rw [hX]
  change u (THW079.splitConfig n k X).1 * v (THW079.splitConfig n k X).2 = 0
  by_cases hA : (THW079.splitConfig n k X).1 ∈ allowed (.container U) (-1) n univ
  · have hB : (THW079.splitConfig n k X).2 ∉ allowed (.container U) (-1) k univ :=
      fun hB => hnot ((free_allowed_split U n k X).mpr ⟨hA, hB⟩)
    rw [hR hB, mul_zero]
  · rw [hL hA, zero_mul]

theorem productScalar_supported (U : Set Point)
    (e : ℕ → Scalar (.container U) 1)
    (he : ∀ k, ∀ᵐ X ∂configLaw (.container U) 1,
      X ∉ allowed (.container U) (-1) 1 univ → e k X = 0)
    (n : ℕ) (m : ProductIndex (n + 1)) :
    ∀ᵐ X ∂configLaw (.container U) (n + 1),
      X ∉ allowed (.container U) (-1) (n + 1) univ → productScalar e n m X = 0 := by
  induction n with
  | zero => exact he (m 0)
  | succ n ih =>
    exact tensorConfig_supported U (n + 1) 1 _ _ (ih (Fin.init m))
      (he (m (Fin.last (n + 1))))

end SFLean.Full.W.RESID323
