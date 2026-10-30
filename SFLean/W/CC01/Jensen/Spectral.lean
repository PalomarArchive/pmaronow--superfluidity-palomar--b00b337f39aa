module

public import SFLean.W.CC01.Jensen.Scalar
public import SFLean.W.NIX016.HeatExpansion
public import SFLean.Full.Operators.Fix.Reuse.OPW064.SpectralBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators Topology
open SFLean.Full.Operators

namespace SFLean.Full.W.CC01.Jensen

section General

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

omit [CompleteSpace H] in
theorem finite_spectral_energy (Q : Submodule ℂ (FormJet H ι))
    (q : FormJet H ι → ℝ) (b : FormJet H ι → FormJet H ι → ℂ)
    (hb : FormPairLaws (Q : Set _) b q) (hq : ∀ v ∈ Q, 0 ≤ q v)
    (e : ℕ → FormJet H ι) (he : IsMinmaxEigenfamily (Q : Set _) q b e)
    (u : Q) (n : ℕ) :
    (∑ i ∈ Finset.range n, (minmax scalar (Q : Set _) q i).toReal *
      ‖inner ℂ (scalar (e i)) (scalar (u : FormJet H ι))‖ ^ 2) ≤ q u := by
  let ef : Fin n → Q := fun i => ⟨e i, he.2.1 i⟩
  have ho : Orthonormal ℂ (fun i => scalar (ef i : FormJet H ι)) :=
    he.2.2.1.comp Fin.val Fin.val_injective
  have hw : ∀ i (v : Q), b v (ef i) =
      ((minmax scalar (Q : Set _) q i).toReal : ℂ) *
        inner ℂ (scalar (v : FormJet H ι)) (scalar (ef i : FormJet H ι)) :=
    fun i v => he.2.2.2.2.2 i v v.property
  have hr := SFLean.Full.Operators.Fix.Reuse.OPW064.projection_remainder Q hb ef
    (fun i => (minmax scalar (Q : Set _) q i).toReal) ho hw u
  have hn := hq (u - ∑ i, inner ℂ (scalar (ef i : FormJet H ι))
    (scalar (u : FormJet H ι)) • ef i) (u - ∑ i, inner ℂ (scalar (ef i : FormJet H ι))
    (scalar (u : FormJet H ι)) • ef i).property
  rw [hr] at hn
  have hs := Fin.sum_univ_eq_sum_range (fun i =>
    (minmax scalar (Q : Set _) q i).toReal *
      ‖inner ℂ (scalar (e i)) (scalar (u : FormJet H ι))‖ ^ 2) n
  dsimp only [ef] at hn
  rw [← hs]
  linarith

theorem spectral_jensen (D : Set (FormJet H ι))
    (q : FormJet H ι → ℝ) (b : FormJet H ι → FormJet H ι → ℂ)
    (hlinear : ∃ Q : Submodule ℂ (FormJet H ι), (Q : Set _) = D)
    (hb : FormPairLaws D b q) (hq : ∀ v ∈ D, 0 ≤ q v)
    (heigen : ∃ e, IsMinmaxEigenfamily D q b e)
    (β : ℝ) (hβ : 0 ≤ β) (hfinite : heatSum scalar D q β ≠ ⊤)
    (u : FormJet H ι) (hu : u ∈ D) (hunit : ‖scalar u‖ = 1) :
    Real.exp (-β * q u) ≤ (inner ℂ (scalar u) (heatOperator D q b β (scalar u))).re := by
  obtain ⟨Q, rfl⟩ := hlinear
  let e := spectralJets (Q : Set _) q b
  have he : IsMinmaxEigenfamily (Q : Set _) q b e :=
    spectralJets_spec _ _ _ heigen
  have hphysical : scalar u ∈ physicalSpace (Q : Set _) :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  have hmass := SFLean.Full.Operators.Fix.Reuse.OPW064.parseval_on_closure
    (fun i => scalar (e i)) he.2.2.1 (scalar u) (he.2.2.2.1.symm ▸ hphysical)
  have hheat := SFLean.Full.W.NIX016.heatDiagonal_hasSum (Q : Set _) q b
    heigen β hfinite (scalar u)
  have hswap (i : ℕ) : ‖inner ℂ (scalar u) (scalar (e i))‖ =
      ‖inner ℂ (scalar (e i)) (scalar u)‖ := norm_inner_symm _ _
  apply scalar_jensen (fun i => ‖inner ℂ (scalar (e i)) (scalar u)‖ ^ 2)
    (fun i => (minmax scalar (Q : Set _) q i).toReal) β (q u) _ hβ
    (fun i => sq_nonneg _)
  · simpa only [hunit, one_pow] using hmass
  · simpa only [show spectralJets (Q : Set _) q b = e from rfl, hswap] using hheat
  · exact finite_spectral_energy Q q b hb hq e he ⟨u, hu⟩

end General

end SFLean.Full.W.CC01.Jensen
