module

public import SFLean.W.THX001.FormBounds
public import SFLean.W.THW007.Core
public import SFLean.W.OPW064.SpectralBounds

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THX001

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

lemma scalar_jetEquiv {g : Geometry} {j : ℕ} (u : HilbertJet g j) :
    SFLean.Full.Operators.scalar u = (jetEquiv g j u).1 := rfl

lemma scalar_liftJet {g : Geometry} {r : ℝ} {j : ℕ} (u : Jet g j)
    (hu : u ∈ formDomain g r j univ true) :
    SFLean.Full.Operators.scalar (liftJet u hu : HilbertJet g j) = u.1 := by
  rw [scalar_jetEquiv, jetEquiv_liftJet]

lemma hilbert_formPairLaws {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) :
    SFLean.Full.Operators.FormPairLaws (hilbertForm g r j : Set (HilbertJet g j))
      (fun v u => formPair W (jetEquiv g j v) (jetEquiv g j u))
      (fun u => fieldEnergy W (jetEquiv g j u)) := by
  refine ⟨fun u _ => SFLean.Full.W.THW005.formPair_self W _,
    fun u _ v _ => formPair_star W _ _, ?_, ?_⟩
  · intro u _ v _ w _
    dsimp only
    rw [map_add]
    exact SFLean.Full.W.THW005.formPair_add_right hW _ _ _
  · intro c u _ v _
    dsimp only
    rw [map_smul]
    exact SFLean.Full.W.THW005.formPair_smul_right W c _ _

lemma energy_lower_on_tail {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) {a : ℕ → ℝ} {v : ℕ → Jet g j}
    (hv : Orthonormal ℂ (fun i => (v i).1))
    (hc : closure (Submodule.span ℂ (range (fun i => (v i).1)) : Set (Scalar g j)) =
      scalarCarrier g r j true)
    (ha : Monotone a) (he : ∀ i, weakEigenvector g r j W (a i) (v i))
    (k : ℕ) (u : Jet g j) (hu : u ∈ formDomain g r j univ true)
    (ht : ∀ i < k, inner ℂ (v i).1 u.1 = 0) :
    a k * ‖u.1‖ ^ 2 ≤ fieldEnergy W u := by
  let w : ℕ → hilbertForm g r j := fun i => liftJet (v i) (he i).1
  have hs (i : ℕ) : SFLean.Full.Operators.scalar (w i : HilbertJet g j) = (v i).1 :=
    scalar_liftJet _ _
  have hon : Orthonormal ℂ (fun i => SFLean.Full.Operators.scalar (w i : HilbertJet g j)) := by
    simpa only [hs] using hv
  have hcomplete : ∀ z : hilbertForm g r j,
      SFLean.Full.Operators.scalar (z : HilbertJet g j) ∈
        (Submodule.span ℂ (range (fun i =>
          SFLean.Full.Operators.scalar (w i : HilbertJet g j)))).topologicalClosure := by
    intro z
    simp only [hs, scalar_jetEquiv]
    change (jetEquiv g j z).1 ∈
      closure (Submodule.span ℂ (range (fun i => (v i).1)) : Set (Scalar g j))
    rw [hc]
    exact subset_closure ⟨jetEquiv g j z, z.property, rfl⟩
  have heq : ∀ i (z : hilbertForm g r j),
      formPair W (jetEquiv g j z) (jetEquiv g j (w i)) =
        (a i : ℂ) * inner ℂ (SFLean.Full.Operators.scalar (z : HilbertJet g j))
          (SFLean.Full.Operators.scalar (w i : HilbertJet g j)) := by
    intro i z
    rw [hs, scalar_jetEquiv]
    change formPair W (jetEquiv g j z)
      (jetEquiv g j (liftJet (v i) (he i).1 : HilbertJet g j)) = _
    rw [jetEquiv_liftJet]
    exact (he i).2 _ z.property
  obtain ⟨M, _, hM⟩ := hW.2
  have h := SFLean.Full.W.OPW064.eigenfamily_lower_on_tail
    (hilbertForm g r j) (hilbert_formPairLaws hW) w a hon hcomplete ha heq
    ((j : ℝ) * M)
    (fun z => shifted_energy_nonneg hW (fun x => (hM x).2) (jetEquiv g j z))
    k (liftJet u hu) (by simpa only [hs, scalar_liftJet] using ht)
  simpa only [scalar_liftJet, jetEquiv_liftJet] using h

lemma exists_unit_tail {g : Geometry} {r : ℝ} {j : ℕ}
    (E : Submodule ℂ (Jet g j)) [FiniteDimensional ℂ E]
    (hE : (E : Set (Jet g j)) ⊆ formDomain g r j univ true)
    (k : ℕ) (hdim : Module.finrank ℂ E = k + 1) (v : ℕ → Jet g j) :
    ∃ u ∈ E, ‖u.1‖ = 1 ∧ ∀ i < k, inner ℂ (v i).1 u.1 = 0 := by
  let f : E →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i =>
    (innerSL ℂ (v i).1).toLinearMap.comp
      ((LinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j)).comp E.subtype)
  have hker : f.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [hdim])
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hscalar : (u : Jet g j).1 ≠ 0 := by
    intro hz
    have heq := form_scalar_injOn g r j univ true (hE u.property)
      (SFLean.Full.W.THW005.domainSubmodule g r j univ true).zero_mem hz
    exact hu0 (Subtype.ext heq)
  let t : ℂ := (‖(u : Jet g j).1‖⁻¹ : ℝ)
  refine ⟨t • (u : Jet g j), E.smul_mem t u.property, ?_, ?_⟩
  · change ‖t • (u : Jet g j).1‖ = 1
    rw [norm_smul]
    simp [t, hscalar]
  · intro i hi
    have hfi := congrFun (show f u = 0 from hu) (⟨i, hi⟩ : Fin k)
    change inner ℂ (v i).1 (u : Jet g j).1 = 0 at hfi
    change inner ℂ (v i).1 (t • (u : Jet g j).1) = 0
    rw [inner_smul_right, hfi, mul_zero]

end SFLean.Full.W.THX001
