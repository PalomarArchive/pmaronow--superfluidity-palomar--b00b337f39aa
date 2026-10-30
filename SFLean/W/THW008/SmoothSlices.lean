module

public import SFLean.W.THW008.ScalarSlices
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter Topology
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW008
open SFLean.Full.Thermal.Energy

def appendLeft (i k : ℕ) : Config i →L[ℝ] Config (i+k) :=
  ContinuousLinearMap.pi fun q => Fin.addCases
    (fun a : Fin i => ContinuousLinearMap.proj a)
    (fun _ : Fin k => (0 : Config i →L[ℝ] Point)) q

theorem append_eq_add (i k : ℕ) (X : Config i) (Y : Config k) :
    Fin.append X Y = appendLeft i k X + Fin.append 0 Y := by
  ext q c
  induction q using Fin.addCases with
  | left q => simp [appendLeft]
  | right q => simp [appendLeft]

theorem contDiff_append_left (i k : ℕ) (Y : Config k) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun X : Config i => Fin.append X Y) := by
  have heq : (fun X : Config i => Fin.append X Y) =
      (fun X => appendLeft i k X + Fin.append 0 Y) := funext (fun X => append_eq_add i k X Y)
  rw [heq]
  exact (appendLeft i k).contDiff.add contDiff_const

theorem derivative_append {i k : ℕ} {f : Config (i+k) → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (Y : Config k) (p : Direction i) :
    derivative i (fun X => f (Fin.append X Y)) p =
      (fun X => derivative (i+k) f (Fin.castAdd k p.1,p.2) (Fin.append X Y)) := by
  funext X
  have hlin : HasFDerivAt (fun X : Config i => Fin.append X Y) (appendLeft i k) X := by
    have heq : (fun X : Config i => Fin.append X Y) =
        (fun X => appendLeft i k X + Fin.append 0 Y) := funext (fun X => append_eq_add i k X Y)
    rw [heq]
    exact (appendLeft i k).hasFDerivAt.add_const (Fin.append 0 Y)
  have h := (hf.differentiable (by simp) (Fin.append X Y)).hasFDerivAt.comp X hlin
  have hfd : fderiv ℝ (fun X => f (Fin.append X Y)) X =
      (fderiv ℝ f (Fin.append X Y)).comp (appendLeft i k) := h.fderiv
  rw [derivative, hfd, ContinuousLinearMap.comp_apply, derivative]
  congr 1
  ext q c
  induction q using Fin.addCases with
  | left q => simp [appendLeft, Pi.single_apply, Fin.castAdd_inj]
  | right q =>
    have hne : Fin.natAdd i q ≠ Fin.castAdd k p.1 := by
      intro hq
      have hh := congrArg Fin.val hq
      dsimp at hh
      have hp := p.1.isLt
      omega
    simp [appendLeft, Pi.single_apply, hne]

theorem isClosedEmbedding_append_left (i k : ℕ) (Y : Config k) :
    IsClosedEmbedding (fun X : Config i => Fin.append X Y) := by
  have hpair : IsClosedEmbedding (fun X : Config i => (X,Y)) := by
    refine ⟨isEmbedding_prodMkLeft Y, ?_⟩
    have heq : Set.range (fun X : Config i => (X,Y)) = {Z : Config i × Config k | Z.2 = Y} := by
      ext Z
      simp only [mem_range, mem_setOf_eq, Prod.mk.injEq]
      aesop
    rw [heq]
    exact isClosed_eq continuous_snd continuous_const
  exact (Fin.appendHomeomorph (X := Point) i k).isClosedEmbedding.comp hpair

theorem periodic_append {g : Geometry} {i k : ℕ} {f : Config (i+k) → ℂ}
    (hf : periodic g (i+k) f) (Y : Config k) :
    periodic g i (fun X => f (Fin.append X Y)) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z X
    have hz := hf (Fin.append z 0) (Fin.append X Y)
    have heq : Fin.append (fun q c => X q c + L.val * (z q c : ℝ)) Y =
        (fun q c => Fin.append X Y q c + L.val * (Fin.append z 0 q c : ℝ)) := by
      ext q c
      induction q using Fin.addCases with
      | left q => simp
      | right q => simp
    exact (congrArg f heq).trans hz

theorem symmetric_append {i k : ℕ} {f : Config (i+k) → ℂ}
    (hf : symmetric (i+k) f) (Y : Config k) :
    symmetric i (fun X => f (Fin.append X Y)) := by
  intro π X
  let e : Equiv.Perm (Fin (i+k)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr π (Equiv.refl (Fin k))).trans finSumFinEquiv)
  have he := hf e (Fin.append X Y)
  have heq : Fin.append (fun q => X (π q)) Y = (fun q => Fin.append X Y (e q)) := by
    ext q c
    induction q using Fin.addCases with
    | left q => simp [e]
    | right q => simp [e]
  exact (congrArg f heq).trans he

theorem allowed_append_left {g : Geometry} {i k : ℕ} {r : ℝ}
    {X : Config i} {Y : Config k} (h : Fin.append X Y ∈ allowed g r (i+k) univ) :
    X ∈ allowed g r i univ := by
  constructor
  · intro q
    simpa using h.1 (Fin.castAdd k q)
  · intro a b hab
    simpa using h.2 (Fin.castAdd k a) (Fin.castAdd k b) (by simpa using hab)

theorem smooth_slice_jet {g : Geometry} {r : ℝ} {i k : ℕ}
    {f : Config (i+k) → ℂ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hp : periodic g (i+k) f)
    (hc : match g with | .torus _ => True | .container _ => HasCompactSupport f)
    (hs : tsupport f ⊆ allowed g r (i+k) univ)
    (hb : symmetric (i+k) f) (Y : Config k)
    (hY : MemLp (fun X => f (Fin.append X Y)) 2 (configLaw g i))
    (hd : ∀ p : Direction i, MemLp (derivative i (fun X => f (Fin.append X Y)) p)
      2 (configLaw g i)) :
    (hY.toLp (fun X => f (Fin.append X Y)),
      fun p => (hd p).toLp (derivative i (fun X => f (Fin.append X Y)) p)) ∈
        smoothCore g r i univ true := by
  refine ⟨fun X => f (Fin.append X Y), hf.comp (contDiff_append_left i k Y),
    periodic_append hp Y, ?_, ?_, fun _ => symmetric_append hb Y, hY, hd, rfl⟩
  · cases g with
    | torus L => trivial
    | container U => exact hc.comp_isClosedEmbedding (isClosedEmbedding_append_left i k Y)
  · intro X hX
    exact allowed_append_left (hs (tsupport_comp_subset_preimage f
      (Fin.continuous_append i k |>.comp (continuous_id.prodMk continuous_const)) hX))

end SFLean.Full.W.THW008
