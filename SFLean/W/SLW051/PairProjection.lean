module

public import SFLean.W.SLW051.Projection
public import SFLean.W.SLW051.CutMeasures

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.SLW051
open SFLean.Full.Slabs SFLean.Full.Defs.Paths

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

lemma fullIndex_injective (β δ : Duration) : Function.Injective (fullIndex β δ) := by
  intro j k h
  apply Fin.ext
  exact congrArg (fun i : Fin (slabCount β δ) => i.val) h

lemma pair_factorization_at (G : Gas N X) (β δ : Duration)
    [SFinite (cutLaw G β δ)] (hm : SlabKernelMeasurable G)
    (hp : ∀ s c, IsProbabilityMeasure (slabLaw G s c))
    (hd : ∀ j : Fin (fullCount β δ), slabDuration β δ (fullIndex β δ j) = δ)
    (hc : ∀ j : Fin (fullCount β δ), Measurable (fullCuts (N := N) (X := X) β δ j))
    (hdis : decomposedLaw G β δ = (cutLaw G β δ).bind (fun c =>
      (conditionalProduct G β δ c).map (fun p => (c,p)))) :
    let P := decomposedLaw G β δ
    let ν := conditionalKernel G hm δ
    (∀ j, P.map (fun w => (w.1, fullPiece β δ j w)) =
      P.map Prod.fst ⊗ₘ ν.comap (fullCuts β δ j) (hc j)) ∧
    (∀ j k, j ≠ k → P.map (fun w => ((w.1, fullPiece β δ k w), fullPiece β δ j w)) =
      P.map (fun w => (w.1, fullPiece β δ k w)) ⊗ₘ
        (ν.comap (fullCuts β δ j) (hc j)).prodMkRight (Slab N X)) ∧
    (∀ j, P.map (fun w => ((w.1, remainderPiece β δ w), fullPiece β δ j w)) =
      P.map (fun w => (w.1, remainderPiece β δ w)) ⊗ₘ
        (ν.comap (fullCuts β δ j) (hc j)).prodMkRight (Unit ⊕ Slab N X)) := by
  let κs : Fin (slabCount β δ) → Kernel (Cuts N X β δ) (Slab N X) := fun j =>
    ⟨fun c => slabLaw G (slabDuration β δ j) (adjacentCuts β δ j c),
      (hm _).comp ((measurable_pi_apply j).prodMk (measurable_pi_apply (nextIndex j)))⟩
  have : ∀ j, IsMarkovKernel (κs j) := fun j => ⟨fun c => hp _ _⟩
  let κ := OAI.HardSphere.Comparison.finiteKernelPi κs
  have hk (c : Cuts N X β δ) : κ c = conditionalProduct G β δ c := by
    exact OAI.HardSphere.Comparison.finiteKernelPi_apply κs c
  have hP : decomposedLaw G β δ = cutLaw G β δ ⊗ₘ κ := by
    rw [hdis, ← joint_bind]
    congr 1
    funext c
    rw [hk]
  let ν := conditionalKernel G hm δ
  have : IsMarkovKernel ν := ⟨hp δ⟩
  have hcoord (j : Fin (fullCount β δ)) (c : Cuts N X β δ) :
      κs (fullIndex β δ j) c = (ν.comap (fullCuts β δ j) (hc j)) c := by
    change slabLaw G (slabDuration β δ (fullIndex β δ j)) _ = slabLaw G δ _
    rw [hd j]
    rfl
  have heval (j : Fin (fullCount β δ)) (c : Cuts N X β δ) :
      (κ c).map (Function.eval (fullIndex β δ j)) =
        (ν.comap (fullCuts β δ j) (hc j)) c := by
    rw [OAI.HardSphere.Comparison.finiteKernelPi_apply]
    rw [(measurePreserving_eval (fun i => κs i c) (fullIndex β δ j)).map_eq]
    exact hcoord j c
  change (∀ j, _) ∧ (∀ j k, j ≠ k → _) ∧ (∀ j, _)
  rw [hP]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact joint_single _ κ _ _ (measurable_pi_apply _) (heval j)
  · intro j k hjk
    apply joint_pair _ κ _ (Function.eval (fullIndex β δ k))
      (Function.eval (fullIndex β δ j)) (measurable_pi_apply _) (measurable_pi_apply _)
    intro c
    rw [OAI.HardSphere.Comparison.finiteKernelPi_apply, ← hcoord j c]
    exact pi_pair _ _ _ (fun h => hjk (fullIndex_injective β δ h)) id measurable_id
  · intro j
    by_cases hr : 0 < remainder β δ
    · let k : Fin (slabCount β δ) := ⟨fullCount β δ, by simp [slabCount, hr]⟩
      have hjk : fullIndex β δ j ≠ k := by
        intro h
        have hv := congrArg Fin.val h
        have hj := j.isLt
        change j.val = fullCount β δ at hv
        omega
      simp only [remainderPiece, dite_eq_left hr]
      change (cutLaw G β δ ⊗ₘ κ).map
        (fun w => ((w.1, Sum.inr (w.2 k)), w.2 (fullIndex β δ j))) =
        (cutLaw G β δ ⊗ₘ κ).map (fun w => (w.1, Sum.inr (w.2 k))) ⊗ₘ _
      apply joint_pair _ κ _ (fun p => Sum.inr (p k))
        (Function.eval (fullIndex β δ j))
        (measurable_inr.comp (measurable_pi_apply k)) (measurable_pi_apply _)
      intro c
      rw [OAI.HardSphere.Comparison.finiteKernelPi_apply, ← hcoord j c]
      exact pi_pair _ _ _ hjk Sum.inr measurable_inr
    · simp only [remainderPiece, dite_eq_right hr]
      change (cutLaw G β δ ⊗ₘ κ).map
        (fun w => ((w.1, Sum.inl ()), w.2 (fullIndex β δ j))) =
        (cutLaw G β δ ⊗ₘ κ).map (fun w => (w.1, Sum.inl ())) ⊗ₘ _
      apply joint_pair _ κ _ (fun _ => Sum.inl ())
        (Function.eval (fullIndex β δ j)) measurable_const (measurable_pi_apply _)
      intro c
      have hi := (indepFun_const_left (μ := κ c) (Sum.inl () : Unit ⊕ Slab N X)
        (Function.eval (fullIndex β δ j))).map_prod_eq_prod_map_map
          measurable_const.aemeasurable (measurable_pi_apply _).aemeasurable
      rw [heval j c] at hi
      exact hi

theorem PairProjectionNodeStatement_holds : SFLean.Full.Slabs.PairProjectionNodeStatement := by
  intro hs hkernel hdis
  constructor
  · intro N L a hstand hm β δ hlt hc
    have := torus_cutLaw_sFinite N L a β δ
    exact pair_factorization_at _ β δ hm (hkernel.1 N L a hstand).2
      (hs β δ hlt.le).2.2.2.2.1 hc (hdis.1 N L a hstand β δ hlt.le)
  · intro N L a Ω x₀ hstand hm β δ hlt hc
    have := container_cutLaw_sFinite N L a Ω x₀ β δ
    exact pair_factorization_at _ β δ hm (hkernel.2 N L a Ω x₀ hstand).2
      (hs β δ hlt.le).2.2.2.2.1 hc (hdis.2 N L a Ω x₀ hstand β δ hlt.le)

end SFLean.Full.W.SLW051
