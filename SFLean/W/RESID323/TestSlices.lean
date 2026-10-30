module

public import SFLean.W.RESID323.Support
public import SFLean.W.THW008.SmoothSlices

@[expose] public section

noncomputable section
open MeasureTheory Set Topology
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID323
open SFLean.Full.Thermal.Energy

theorem compact_memLp (U : Set Point) {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp f 2 (configLaw (.container U) j) := by
  let := THW018.containerLaw_locallyFinite U j
  exact hf.continuous.memLp_of_hasCompactSupport hc

def compactJet (U : Set Point) {j : ℕ} (f : Config j → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Jet (.container U) j :=
  ((compact_memLp U hf hc).toLp f,
    fun p => (THW018.compact_smooth_derivative_memLp U j hf hc p).toLp _)

theorem compactJet_mem_core (U : Set Point) {j : ℕ} (f : Config j → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ allowed (.container U) (-1) j univ) :
    compactJet U f hf hc ∈ smoothCore (.container U) (-1) j univ false :=
  ⟨f, hf, trivial, hc, hs, by simp, _, _, rfl⟩

def appendRight (n k : ℕ) : Config k →L[ℝ] Config (n + k) :=
  ContinuousLinearMap.pi fun q => Fin.addCases
    (fun _ : Fin n => (0 : Config k →L[ℝ] Point))
    (fun a : Fin k => ContinuousLinearMap.proj a) q

theorem append_right_eq_add (n k : ℕ) (X : Config n) (Y : Config k) :
    Fin.append X Y = appendRight n k Y + Fin.append X 0 := by
  ext q c
  induction q using Fin.addCases with
  | left q => simp [appendRight]
  | right q => simp [appendRight]

theorem contDiff_append_right (n k : ℕ) (X : Config n) :
    ContDiff ℝ ∞ (fun Y : Config k => Fin.append X Y) := by
  have heq : (fun Y : Config k => Fin.append X Y) =
      (fun Y => appendRight n k Y + Fin.append X 0) := funext (append_right_eq_add n k X)
  rw [heq]
  exact (appendRight n k).contDiff.add contDiff_const

theorem isClosedEmbedding_append_right (n k : ℕ) (X : Config n) :
    IsClosedEmbedding (fun Y : Config k => Fin.append X Y) := by
  have hpair : IsClosedEmbedding (fun Y : Config k => (X,Y)) := by
    refine ⟨isEmbedding_prodMkRight X, ?_⟩
    have heq : Set.range (fun Y : Config k => (X,Y)) =
        {Z : Config n × Config k | Z.1 = X} := by
      ext Z
      simp only [mem_range, mem_ofPred_eq]
      aesop
    rw [heq]
    exact isClosed_eq continuous_fst continuous_const
  exact (Fin.appendHomeomorph (X := Point) n k).isClosedEmbedding.comp hpair

theorem derivative_append_right {n k : ℕ} {f : Config (n + k) → ℂ}
    (hf : ContDiff ℝ ∞ f) (X : Config n) (p : Direction k) :
    derivative k (fun Y => f (Fin.append X Y)) p =
      (fun Y => derivative (n + k) f (Fin.natAdd n p.1, p.2) (Fin.append X Y)) := by
  funext Y
  have hlin : HasFDerivAt (fun Y : Config k => Fin.append X Y) (appendRight n k) Y := by
    have heq : (fun Y : Config k => Fin.append X Y) =
        (fun Y => appendRight n k Y + Fin.append X 0) := funext (append_right_eq_add n k X)
    rw [heq]
    exact (appendRight n k).hasFDerivAt.add_const (Fin.append X 0)
  have h := (hf.differentiable (by simp) (Fin.append X Y)).hasFDerivAt.comp Y hlin
  have hfd : fderiv ℝ (fun Y => f (Fin.append X Y)) Y =
      (fderiv ℝ f (Fin.append X Y)).comp (appendRight n k) := h.fderiv
  rw [derivative, hfd, ContinuousLinearMap.comp_apply, derivative]
  congr 1
  ext q c
  induction q using Fin.addCases with
  | left q =>
    have hne : Fin.castAdd k q ≠ Fin.natAdd n p.1 := by
      intro hq
      have hh := congrArg Fin.val hq
      dsimp at hh
      have hp := q.isLt
      omega
    simp [appendRight, hne]
  | right q => simp [appendRight, Pi.single_apply, Fin.natAdd_inj]

def leftTestJet (U : Set Point) {n k : ℕ} (f : Config (n + k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (Y : Config k) :
    Jet (.container U) n :=
  compactJet U (fun X => f (Fin.append X Y))
    (hf.comp (THW008.contDiff_append_left n k Y))
    (hc.comp_isClosedEmbedding (THW008.isClosedEmbedding_append_left n k Y))

def rightTestJet (U : Set Point) {n k : ℕ} (f : Config (n + k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (X : Config n) :
    Jet (.container U) k :=
  compactJet U (fun Y => f (Fin.append X Y))
    (hf.comp (contDiff_append_right n k X))
    (hc.comp_isClosedEmbedding (isClosedEmbedding_append_right n k X))

theorem leftTestJet_mem (U : Set Point) {n k : ℕ} (f : Config (n + k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ allowed (.container U) (-1) (n + k) univ) (Y : Config k) :
    leftTestJet U f hf hc Y ∈ smoothCore (.container U) (-1) n univ false := by
  apply compactJet_mem_core
  intro X hX
  apply THW008.allowed_append_left
  apply hs
  exact tsupport_comp_subset_preimage f
    (Fin.continuous_append n k |>.comp (continuous_id.prodMk continuous_const)) hX

theorem rightTestJet_mem (U : Set Point) {n k : ℕ} (f : Config (n + k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ allowed (.container U) (-1) (n + k) univ) (X : Config n) :
    rightTestJet U f hf hc X ∈ smoothCore (.container U) (-1) k univ false := by
  apply compactJet_mem_core
  intro Y hY
  have hXY := hs (tsupport_comp_subset_preimage f
    (Fin.continuous_append n k |>.comp (continuous_const.prodMk continuous_id)) hY)
  simpa [THW079.splitConfig] using (free_allowed_split U n k (Fin.append X Y)).mp hXY |>.2

end SFLean.Full.W.RESID323
