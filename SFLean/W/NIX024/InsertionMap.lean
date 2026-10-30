module

public import SFLean.W.NIX024.WeakGradient
public import OAI.Analysis.HardSphere.PathBounds.ConfigurationTailLp

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.NIX024

open SFLean.Full.Operators SFLean.Full.Normal

def changeLawEquiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (h : μ = ν) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  subst ν
  exact LinearIsometryEquiv.refl ℂ _

theorem coe_changeLawEquiv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : μ = ν) (u : Lp ℂ 2 μ) :
    changeLawEquiv μ ν h u =ᵐ[ν] (u : α → ℂ) := by
  subst ν
  exact Filter.EventuallyEq.rfl

def scalarLawEquiv (n : ℕ) (L : Length) :
    TorusL2 n L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 n L :=
  changeLawEquiv _ _ (torusLaw_eq n L)

theorem coe_scalarLawEquiv {n : ℕ} {L : Length} (u : TorusL2 n L) :
    scalarLawEquiv n L u =ᵐ[torusLaw n L] (u : Configuration n L → ℂ) := by
  exact Filter.Eventually.filter_mono
    (le_of_eq (congrArg MeasureTheory.ae (torusLaw_eq n L)))
    (coe_changeLawEquiv (torusLaw_eq n L) u)

theorem coe_scalarLawEquiv_symm {n : ℕ} {L : Length}
    (u : OAI.HardSphere.ScalarL2 n L) :
    (scalarLawEquiv n L).symm u =ᵐ[torusLaw n L]
      (u : Configuration n L → ℂ) := by
  exact ((coe_scalarLawEquiv ((scalarLawEquiv n L).symm u)).symm).trans
    (Filter.Eventually.of_forall fun X =>
      congrArg (fun v : OAI.HardSphere.ScalarL2 n L => v X)
        ((scalarLawEquiv n L).apply_symm_apply u))

def tailPullCLM (n : ℕ) (L : Length) : TorusL2 n L →L[ℂ] TorusL2 (n + 1) L :=
  (scalarLawEquiv (n + 1) L).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((OAI.HardSphere.configurationTailCLM n L).comp
      (scalarLawEquiv n L).toContinuousLinearEquiv.toContinuousLinearMap)

theorem tail_quasiPreserving (n : ℕ) (L : Length) :
    Measure.QuasiMeasurePreserving
      (tailConfiguration : Configuration (n + 1) L → Configuration n L)
      (torusLaw (n + 1) L) (torusLaw n L) := by
  rw [torusLaw_eq, torusLaw_eq]
  exact OAI.HardSphere.configurationTail_quasiPreserving n L

theorem coe_tailPullCLM {n : ℕ} {L : Length} (u : TorusL2 n L) :
    tailPullCLM n L u =ᵐ[torusLaw (n + 1) L]
      fun Z => u (tailConfiguration Z) := by
  have htail := Filter.Eventually.filter_mono
    (le_of_eq (congrArg MeasureTheory.ae (torusLaw_eq (n + 1) L)))
    (OAI.HardSphere.coe_configurationTailCLM (scalarLawEquiv n L u))
  filter_upwards [coe_scalarLawEquiv_symm
    (OAI.HardSphere.configurationTailCLM n L (scalarLawEquiv n L u)), htail,
    (tail_quasiPreserving n L).ae_eq_comp (coe_scalarLawEquiv u)] with Z h1 h2 h3
  exact h1.trans (h2.trans h3)

def insertionScalar {n : ℕ} {L : Length}
    (Φ : Configuration (n + 1) L → ℂ) (hΦ : MemLp Φ ∞ (torusLaw (n + 1) L)) :
    TorusL2 n L →L[ℂ] TorusL2 (n + 1) L :=
  (OAI.L2Multiplier.clm Φ hΦ).comp (tailPullCLM n L)

theorem coe_insertionScalar {n : ℕ} {L : Length}
    (Φ : Configuration (n + 1) L → ℂ) (hΦ : MemLp Φ ∞ (torusLaw (n + 1) L))
    (u : TorusL2 n L) :
    insertionScalar Φ hΦ u =ᵐ[torusLaw (n + 1) L]
      fun Z => u (tailConfiguration Z) * Φ Z := by
  filter_upwards [OAI.L2Multiplier.coe_clm Φ hΦ (tailPullCLM n L u),
    coe_tailPullCLM u] with Z hZ ht
  exact hZ.trans (by rw [ht, mul_comm])

def parentDerivative (n : ℕ) (L : Length) (p : Direction (n + 1)) :
    TorusJet n L →L[ℂ] TorusL2 n L :=
  Fin.cases 0 (fun i => PiLp.proj 2 (fun _ : Option (Direction n) => TorusL2 n L)
    (some (i, p.2))) p.1

def insertionMap {n : ℕ} {L : Length}
    (Φ : Configuration (n + 1) L → ℂ) (hΦ : MemLp Φ ∞ (torusLaw (n + 1) L))
    (D : Direction (n + 1) → Configuration (n + 1) L → ℂ)
    (hD : ∀ p, MemLp (D p) ∞ (torusLaw (n + 1) L)) :
    TorusJet n L →L[ℂ] TorusJet (n + 1) L :=
  (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Option (Direction (n + 1)) => TorusL2 (n + 1) L)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p => p.elim
      ((insertionScalar Φ hΦ).comp
        (PiLp.proj 2 (fun _ : Option (Direction n) => TorusL2 n L) none))
      (fun p => (insertionScalar Φ hΦ).comp (parentDerivative n L p) +
        (insertionScalar (D p) (hD p)).comp
          (PiLp.proj 2 (fun _ : Option (Direction n) => TorusL2 n L) none)))

theorem scalar_insertionMap {n : ℕ} {L : Length}
    (Φ : Configuration (n + 1) L → ℂ) (hΦ : MemLp Φ ∞ (torusLaw (n + 1) L))
    (D : Direction (n + 1) → Configuration (n + 1) L → ℂ)
    (hD : ∀ p, MemLp (D p) ∞ (torusLaw (n + 1) L)) (u : TorusJet n L) :
    scalar (insertionMap Φ hΦ D hD u) = insertionScalar Φ hΦ (scalar u) := rfl

theorem gradient_insertionMap_zero {n : ℕ} {L : Length}
    (Φ : Configuration (n + 1) L → ℂ) (hΦ : MemLp Φ ∞ (torusLaw (n + 1) L))
    (D : Direction (n + 1) → Configuration (n + 1) L → ℂ)
    (hD : ∀ p, MemLp (D p) ∞ (torusLaw (n + 1) L))
    (u : TorusJet n L) (c : Fin 3) :
    gradient (insertionMap Φ hΦ D hD u) (0, c) =
      insertionScalar (D (0, c)) (hD (0, c)) (scalar u) := by
  change insertionScalar Φ hΦ 0 + _ = _
  rw [map_zero, zero_add]
  rfl

theorem gradient_insertionMap_succ {n : ℕ} {L : Length}
    (Φ : Configuration (n + 1) L → ℂ) (hΦ : MemLp Φ ∞ (torusLaw (n + 1) L))
    (D : Direction (n + 1) → Configuration (n + 1) L → ℂ)
    (hD : ∀ p, MemLp (D p) ∞ (torusLaw (n + 1) L))
    (u : TorusJet n L) (i : Fin n) (c : Fin 3) :
    gradient (insertionMap Φ hΦ D hD u) (i.succ, c) =
      insertionScalar Φ hΦ (gradient u (i, c)) +
      insertionScalar (D (i.succ, c)) (hD (i.succ, c)) (scalar u) := rfl

theorem insertionMap_eq_functionJet {n : ℕ} {L : Length}
    (Φ : Configuration (n + 1) L → ℂ) (hΦ : MemLp Φ ∞ (torusLaw (n + 1) L))
    (D : Direction (n + 1) → Configuration (n + 1) L → ℂ)
    (hD : ∀ p, MemLp (D p) ∞ (torusLaw (n + 1) L))
    (u : TorusJet n L)
    (hw : HasWeakGradient (n + 1) L
      (fun Z => scalar u (tailConfiguration Z) * Φ Z)
      (gradient (insertionMap Φ hΦ D hD u))) :
    insertionMap Φ hΦ D hD u = functionJet (n + 1) L
      (fun Z => scalar u (tailConfiguration Z) * Φ Z) := by
  rw [functionJet_eq hw]
  apply PiLp.ext
  intro p
  cases p with
  | none =>
    apply Lp.ext
    exact (coe_insertionScalar Φ hΦ (scalar u)).trans (MemLp.coeFn_toLp hw.1).symm
  | some p => rfl

end SFLean.Full.W.NIX024
