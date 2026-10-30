module

public import SFLean.W.CFD33.Register
public import SFLean.W.AFD25.SectorMass
public import SFLean.W.THX002.Symmetry
public import SFLean.W.DEDUP18.Isometry

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped BigOperators Topology ComplexOrder

namespace SFLean.Full.W.CFD33
open Thermal.Energy Thermal.Spatial InnerProductSpace

theorem weightedRank_summable_of_mass
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (w : ℕ → ℝ) (v : ℕ → E) (hw : ∀ k, 0 ≤ w k)
    (hs : Summable (fun k => w k * ‖v k‖ ^ 2)) :
    Summable (THW009.weightedRank w v) := by
  apply Summable.of_norm
  convert hs using 1
  funext k
  simp [THW009.weightedRank, norm_smul, norm_rankOne,
    Real.norm_eq_abs, abs_of_nonneg (hw k), pow_two]

def bosonSubspace (g : Geometry) (J : ℕ) : Submodule ℂ (Scalar g J) where
  carrier := {u | ∀ π : Equiv.Perm (Fin J), THW018.reindexScalar g J π u = u}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv π
    rw [map_add, hu π, hv π]
  smul_mem' := by
    intro c u hu π
    rw [map_smul, hu π]

def colorIsometry {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) : bosonSubspace g J →ₗᵢ[ℂ] Register (J+1) (Scalar g J) where
  toLinearMap := (registerMap (THW071.colorSectorMap hm)).toLinearMap.comp
    (bosonSubspace g J).subtype
  norm_map' u := by
    have he : ‖registerMap (THW071.colorSectorMap hm) u.val‖ ^ 2 = ‖u.val‖ ^ 2 := by
      rw [registerMap_norm_sq]
      simp_rw [THW071.colorSectorMap_norm_sq]
      exact THW071.colorMultiplier_numberSectors hm u.val
        ((THW018.symmetric_iff_reindexScalar g J u.val).mpr u.property)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def colorVectors {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (σ : State g J) (n : ℕ) : Register (J+1) (Scalar g J) :=
  registerMap (THW071.colorSectorMap hm) (σ.vector n).1

theorem colorVectors_orthonormal {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    {r : ℝ} {σ : State g J} (hm : masksValid g O m) (hσ : stateValid r univ σ) :
    Orthonormal ℂ (fun n : {n // 0 < σ.weight n} => colorVectors hm σ n) := by
  have hmemb (n : {n // 0 < σ.weight n}) : (σ.vector n).1 ∈ bosonSubspace g J :=
    fun π => THX002.formDomain_scalar_reindex (hσ.2.2.1 n n.property).1 π
  exact ((THX002.state_positive_orthonormal (THW016.stateValid_spectral hσ)).codRestrict
    (bosonSubspace g J) hmemb).comp_linearIsometry (colorIsometry hm)

theorem colorOperator_ensemble {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    {r : ℝ} {σ : State g J} (hm : masksValid g O m) (hσ : stateValid r univ σ) :
    registerOperator (THW071.colorSectorMap hm) (THX002.stateOperator σ) =
      ensemble σ.weight (colorVectors hm σ) :=
  sandwich_ensemble _ _ _ (THX002.stateOperator_summable (THW016.stateValid_spectral hσ))

theorem colorOperator_density_entropy {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    {r : ℝ} {σ : State g J} {I : Type*}
    (a : HilbertBasis I ℂ (Register (J+1) (Scalar g J)))
    (hm : masksValid g O m) (hσ : stateValid r univ σ) (hS : finiteEntropy σ) :
    Entropy.Density a (registerOperator (THW071.colorSectorMap hm) (THX002.stateOperator σ)) ∧
    Entropy.FiniteEntropy a
      (registerOperator (THW071.colorSectorMap hm) (THX002.stateOperator σ)) ∧
    Entropy.entropy a
      (registerOperator (THW071.colorSectorMap hm) (THX002.stateOperator σ)) = entropy σ := by
  rw [colorOperator_ensemble hm hσ]
  have hv := colorVectors_orthonormal hm hσ
  have hn (n : ℕ) (hn : 0 < σ.weight n) : ‖colorVectors hm σ n‖ = 1 :=
    hv.norm_eq_one ⟨n, hn⟩
  have ho (n q : ℕ) (hn : 0 < σ.weight n) (hq : 0 < σ.weight q) (hne : n ≠ q) :
      inner ℂ (colorVectors hm σ n) (colorVectors hm σ q) = 0 :=
    @hv.2 ⟨n, hn⟩ ⟨q, hq⟩ (fun h => hne (congrArg Subtype.val h))
  have he := ensemble_entropy_hasSum a σ.weight (colorVectors hm σ) hσ.1 hσ.2.1 hn ho
    (THW016.hasSum_entropy (THW016.stateValid_spectral hσ) hS)
  exact ⟨ensemble_density a _ _ hσ.1 hσ.2.1 hn, he.summable, he.tsum_eq⟩

theorem colorRegister_weight {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    {r : ℝ} {σ : State g J} {I : Type*}
    (a : HilbertBasis I ℂ (Register (J+1) (Scalar g J)))
    (hm : masksValid g O m) (hσ : stateValid r univ σ) (j : Fin (J+1)) :
    Entropy.sectorWeight a registerProjection
      (registerOperator (THW071.colorSectorMap hm) (THX002.stateOperator σ)) j =
        THW072.sectorWeight σ m j := by
  let P : Register (J+1) (Scalar g J) →L[ℂ] Register (J+1) (Scalar g J) :=
    registerProjection j
  have he (n : ℕ) : P (colorVectors hm σ n) =
      PiLp.single 2 j (THW071.colorSectorMap hm j (σ.vector n).1) :=
    registerProjection_apply j _
  have hmass : HasSum (fun n => σ.weight n * ‖P (colorVectors hm σ n)‖ ^ 2)
      (THW072.sectorWeight σ m j) := by
    simpa only [he, PiLp.norm_single] using AFD25.sectorVector_mass σ hσ hm j
  have hr := weightedRank_summable_of_mass _ _ hσ.1 hmass.summable
  have hr₀ : Summable (THW009.weightedRank σ.weight (colorVectors hm σ)) :=
    THW009.weightedRank_summable _ _ hσ.1 hσ.2.1.summable
      (fun n hn => (colorVectors_orthonormal hm hσ).norm_eq_one ⟨n, hn⟩)
  have hs := ensemble_trace_mass a _ _ hσ.1 hr hmass
  have hself : P.adjoint = P := (registerProjection_orthogonal.1 j).1
  change Entropy.trace a (P * _ * P) = _
  rw [colorOperator_ensemble hm hσ]
  change Entropy.trace a (P ∘L ensemble σ.weight (colorVectors hm σ) ∘L P) = _
  have hc := sandwich_ensemble P _ _ hr₀
  rw [hself] at hc
  rw [hc]
  exact hs.tsum_eq

/-- The normalized native block inherits density and finite entropy from the register. -/
theorem colorConditional_facts {p : Parameters} {J : ℕ} {O : Set Point} {m : Masks}
    {σ : State p.geometry J} {l : LocalizationData p.geometry J}
    {I B : Type*} (a : HilbertBasis I ℂ (Register (J+1) (Scalar p.geometry J)))
    (b : HilbertBasis B ℂ (Scalar p.geometry J))
    (hm : masksValid p.geometry O m) (hσ : stateValid (radius p) univ σ)
    (hS : finiteEntropy σ) (hl : localizationRelation σ m l)
    (j : Fin (J+1)) (hj : 0 < l.weight j) :
    let Q := conditionalOperator (THW071.colorSectorMap hm) (THX002.stateOperator σ) l.weight j
    Entropy.Density b Q ∧ Entropy.FiniteEntropy b Q ∧
      Entropy.entropy a (Entropy.sectorState a registerProjection
        (registerOperator (THW071.colorSectorMap hm) (THX002.stateOperator σ)) j) =
          Entropy.entropy b Q := by
  have hinput := colorOperator_density_entropy a hm hσ hS
  have hw (i) : Entropy.sectorWeight a registerProjection
      (registerOperator (THW071.colorSectorMap hm) (THX002.stateOperator σ)) i = l.weight i :=
    (colorRegister_weight a hm hσ i).trans (hl.1 i).symm
  obtain ⟨_, hc, _⟩ := AFD29.sectorEntropyBound a (J+1) registerProjection
    (Nat.succ_pos J) registerProjection_orthogonal _ hinput.1 hinput.2.1
  have hd := hc j (by rw [hw j]; exact hj)
  rw [register_conditional a _ _ _ hw] at hd ⊢
  have hD := DEDUP18.isometryDensity_reflect b a (registerInclusion j) _ hd.1
  obtain ⟨hF, he⟩ := AFD29.isometryEntropy_reflect b a (registerInclusion j) _ hD hd.2
  exact ⟨hD, hF, he⟩

end SFLean.Full.W.CFD33
