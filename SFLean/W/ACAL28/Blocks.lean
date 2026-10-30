module

public import SFLean.W.ACAL28.Locality
public import Mathlib.GroupTheory.Perm.Finite

@[expose] public section

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL28
open Thermal.Energy Thermal.Spatial THW079

def blockHom (n k : ℕ) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin k) →* Equiv.Perm (Fin (n+k)) :=
  (finSumFinEquiv.permCongrHom.toMonoidHom).comp
    (Equiv.Perm.sumCongrHom (Fin n) (Fin k))

theorem blockHom_castAdd (n k : ℕ)
    (a : Equiv.Perm (Fin n)) (b : Equiv.Perm (Fin k)) (i : Fin n) :
    blockHom n k (a,b) (Fin.castAdd k i) = Fin.castAdd k (a i) := by
  simp [blockHom, Equiv.permCongr_apply]

theorem blockHom_natAdd (n k : ℕ)
    (a : Equiv.Perm (Fin n)) (b : Equiv.Perm (Fin k)) (i : Fin k) :
    blockHom n k (a,b) (Fin.natAdd n i) = Fin.natAdd n (b i) := by
  simp [blockHom, Equiv.permCongr_apply]

theorem blockHom_injective (n k : ℕ) : Function.Injective (blockHom n k) :=
  finSumFinEquiv.permCongrHom.injective.comp Equiv.Perm.sumCongrHom_injective

theorem blockHom_card (n k : ℕ) :
    Fintype.card (blockHom n k).range = Nat.factorial n * Nat.factorial k := by
  rw [Fintype.card_congr (MonoidHom.ofInjective (blockHom_injective n k)).toEquiv.symm]
  simp [Fintype.card_perm]

theorem notMem_block_crosses (n k : ℕ) (π : Equiv.Perm (Fin (n+k)))
    (hπ : π ∉ (blockHom n k).range) :
    ∃ i : Fin n, ∃ t : Fin k, π (Fin.castAdd k i) = Fin.natAdd n t := by
  by_contra hcross
  push Not at hcross
  let σ := finSumFinEquiv.symm.permCongr π
  have hmap : MapsTo σ (range (Sum.inl : Fin n → Fin n ⊕ Fin k))
      (range (Sum.inl : Fin n → Fin n ⊕ Fin k)) := by
    rintro _ ⟨i, rfl⟩
    rcases he : σ (Sum.inl i) with a | t
    · exact ⟨a, rfl⟩
    · exfalso
      apply hcross i t
      have hh := congrArg (finSumFinEquiv : Fin n ⊕ Fin k ≃ Fin (n+k)) he
      simpa [σ, Equiv.permCongr_apply] using hh
  obtain ⟨ab, hab⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmap
  apply hπ
  refine ⟨ab, ?_⟩
  change finSumFinEquiv.permCongr _ = π
  calc
    _ = finSumFinEquiv.permCongr σ := congrArg finSumFinEquiv.permCongr hab
    _ = π := finSumFinEquiv.permCongr.apply_symm_apply π

theorem splitConfig_left_qmp (g : Geometry) (n k : ℕ) :
    QuasiMeasurePreserving (fun X : Config (n+k) => fun i => X (Fin.castAdd k i))
      (configLaw g (n+k)) (configLaw g n) := by
  let _ := configLaw_sigmaFinite g n
  let _ := configLaw_sigmaFinite g k
  exact quasiMeasurePreserving_fst.comp (splitConfig_preserving g n k).quasiMeasurePreserving

theorem splitConfig_right_qmp (g : Geometry) (n k : ℕ) :
    QuasiMeasurePreserving (fun X : Config (n+k) => fun i => X (Fin.natAdd n i))
      (configLaw g (n+k)) (configLaw g k) := by
  let _ := configLaw_sigmaFinite g n
  let _ := configLaw_sigmaFinite g k
  exact quasiMeasurePreserving_snd.comp (splitConfig_preserving g n k).quasiMeasurePreserving

theorem tensor_permute_block (g : Geometry) (n k : ℕ)
    (a : Equiv.Perm (Fin n)) (b : Equiv.Perm (Fin k))
    (f : Scalar g n) (h : Scalar g k) :
    permutationCLM g (blockHom n k (a,b)) (tensorConfig g n k h f) =
      tensorConfig g n k (permutationCLM g b h) (permutationCLM g a f) := by
  apply Lp.ext
  filter_upwards [coe_permutationCLM g (blockHom n k (a,b)) (tensorConfig g n k h f),
    (permuteConfig_preserving g (blockHom n k (a,b))).quasiMeasurePreserving.ae_eq_comp
      (coe_tensorConfig g n k h f),
    coe_tensorConfig g n k (permutationCLM g b h) (permutationCLM g a f),
    (splitConfig_left_qmp g n k).ae_eq_comp (coe_permutationCLM g a f),
    (splitConfig_right_qmp g n k).ae_eq_comp (coe_permutationCLM g b h)]
    with X h1 h2 h3 h4 h5
  dsimp only [Function.comp_def] at h2 h4 h5
  rw [h1, h2, h3, h4, h5]
  simp only [permuteConfig, blockHom_castAdd, blockHom_natAdd]
  rfl

theorem tensor_block_invariant (g : Geometry) (r : ℝ) (n k : ℕ)
    (u : Jet g n) (v : Jet g k)
    (hu : u ∈ formDomain g r n univ true) (hv : v ∈ formDomain g r k univ true)
    (π : Equiv.Perm (Fin (n+k))) (hπ : π ∈ (blockHom n k).range) :
    permutationCLM g π (tensorConfig g n k v.1 u.1) = tensorConfig g n k v.1 u.1 := by
  obtain ⟨⟨a,b⟩, rfl⟩ := hπ
  rw [tensor_permute_block,
    scalar_permutation_invariant g r n univ u hu a,
    scalar_permutation_invariant g r k univ v hv b]

def blockRegion (n k : ℕ) (S T : Set Point) : Set (Config (n+k)) :=
  {X | (∀ i, X (Fin.castAdd k i) ∈ S) ∧ ∀ i, X (Fin.natAdd n i) ∈ T}

theorem blockRegion_closed (n k : ℕ) {S T : Set Point}
    (hS : IsClosed S) (hT : IsClosed T) : IsClosed (blockRegion n k S T) := by
  have heq : blockRegion n k S T =
      (⋂ i : Fin n, {X : Config (n+k) | X (Fin.castAdd k i) ∈ S}) ∩
        ⋂ i : Fin k, {X : Config (n+k) | X (Fin.natAdd n i) ∈ T} := by
    ext X
    simp [blockRegion]
  rw [heq]
  exact (isClosed_iInter fun i => hS.preimage (continuous_apply _)).inter
    (isClosed_iInter fun i => hT.preimage (continuous_apply _))

theorem tensor_supported (g : Geometry) (n k : ℕ) (S T : Set Point)
    (f : Scalar g n) (h : Scalar g k)
    (hf : ∀ᵐ X ∂configLaw g n, f X ≠ 0 → ∀ i, X i ∈ S)
    (hh : ∀ᵐ X ∂configLaw g k, h X ≠ 0 → ∀ i, X i ∈ T) :
    scalarSupported (blockRegion n k S T) (tensorConfig g n k h f) := by
  filter_upwards [coe_tensorConfig g n k h f,
    (splitConfig_left_qmp g n k).tendsto_ae.eventually hf,
    (splitConfig_right_qmp g n k).tendsto_ae.eventually hh] with X hX h1 h2 hne
  rw [hX] at hne
  exact ⟨h1 (mul_ne_zero_iff.mp hne).1, h2 (mul_ne_zero_iff.mp hne).2⟩

theorem permutation_supported (g : Geometry) {j : ℕ}
    (π : Equiv.Perm (Fin j)) {S : Set (Config j)} {f : Scalar g j}
    (hf : scalarSupported S f) :
    scalarSupported ((permuteConfig π) ⁻¹' S) (permutationCLM g π f) := by
  filter_upwards [coe_permutationCLM g π f,
    (permuteConfig_preserving g π).quasiMeasurePreserving.tendsto_ae.eventually hf]
    with X hX hs hne
  exact hs (hX ▸ hne)

theorem blockRegion_disjoint (n k : ℕ) {S T : Set Point} (hST : Disjoint S T)
    (π : Equiv.Perm (Fin (n+k))) (hπ : π ∉ (blockHom n k).range) :
    Disjoint (blockRegion n k S T) ((permuteConfig π) ⁻¹' blockRegion n k S T) := by
  obtain ⟨i, t, hit⟩ := notMem_block_crosses n k π hπ
  apply Set.disjoint_left.mpr
  intro X hX hY
  have hs := hY.1 i
  change X (π (Fin.castAdd k i)) ∈ S at hs
  rw [hit] at hs
  exact Set.disjoint_left.mp hST hs (hX.2 t)

end SFLean.Full.W.ACAL28
