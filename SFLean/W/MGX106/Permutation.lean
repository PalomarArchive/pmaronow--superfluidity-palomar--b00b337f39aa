module

public import SFLean.W.MGX106.PermutationGeometry

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX106
open SFLean.Full.Defs SFLean.Full.Magnetic

def permutationPull (p : Problem) (σ : Equiv.Perm (Fin p.N)) :
    Hilbert p →ₗᵢ[ℂ] Hilbert p :=
  Lp.compMeasurePreservingₗᵢ ℂ (permuteState p σ) (permuteState_preserving p σ)

theorem permutationPull_ae (p : Problem) (σ : Equiv.Perm (Fin p.N)) (f : Hilbert p) :
    permutationPull p σ f =ᵐ[Operators.torusLaw p.N p.M]
      fun X => f (permuteState p σ X) :=
  Lp.coeFn_compMeasurePreserving f (permuteState_preserving p σ)

theorem permutationPull_inverse (p : Problem) (σ : Equiv.Perm (Fin p.N)) (f : Hilbert p) :
    permutationPull p σ (permutationPull p σ.symm f) = f := by
  apply Lp.ext
  filter_upwards [permutationPull_ae p σ (permutationPull p σ.symm f),
    (permuteState_preserving p σ).quasiMeasurePreserving.ae
      (permutationPull_ae p σ.symm f)] with X hX hX'
  rw [hX, hX']
  congr 1
  funext i
  simp [permuteState]

theorem pairing_permute (p : Problem) (hp : Valid p) (hperm : PermutationInvariant p)
    (t : ℝ) (σ : Equiv.Perm (Fin p.N)) (f g : Hilbert p) :
    pathPairing p t (permutationPull p σ f) (permutationPull p σ g) =ᵐ[freeLaw p t]
      fun x => pathPairing p t f g (permutePath p σ x) := by
  filter_upwards [multiplier_permute p hp hperm t σ,
    (freeLaw_marginal p t Paths.zeroTime).quasiMeasurePreserving.ae
      (permutationPull_ae p σ f),
    (freeLaw_marginal p t Paths.oneTime).quasiMeasurePreserving.ae
      (permutationPull_ae p σ g)] with x hx hf hg
  simp only [pathPairing, hf, hg, hx]
  rfl

theorem transition_pairing_permute (h8 : N8ConstructionStatement) (p : Problem)
    (hp : Valid p) (hperm : PermutationInvariant p) (t : ℝ) (ht : 0 ≤ t)
    (σ : Equiv.Perm (Fin p.N)) (f g : Hilbert p) :
    inner ℂ (permutationPull p σ f) (transition p t (permutationPull p σ g)) =
      inner ℂ f (transition p t g) := by
  rw [((h8 p hp t ht).1 _ _).2, ((h8 p hp t ht).1 f g).2]
  calc
    _ = ∫ x, pathPairing p t f g (permutePath p σ x) ∂freeLaw p t :=
      integral_congr_ae (pairing_permute p hp hperm t σ f g)
    _ = ∫ x, pathPairing p t f g x ∂freeLaw p t := by
      have hi := (h8 p hp t ht).1 f g |>.1
      rw [← integral_map (permutePath_preserving p t σ).measurable.aemeasurable
        (by simpa only [(permutePath_preserving p t σ).map_eq] using
          hi.aestronglyMeasurable), (permutePath_preserving p t σ).map_eq]

theorem transition_permutationPull (h8 : N8ConstructionStatement) (p : Problem)
    (hp : Valid p) (hperm : PermutationInvariant p) (t : ℝ) (ht : 0 ≤ t)
    (σ : Equiv.Perm (Fin p.N)) (f : Hilbert p) :
    permutationPull p σ (transition p t f) = transition p t (permutationPull p σ f) := by
  apply ext_inner_left ℂ
  intro g
  let g' := permutationPull p σ.symm g
  have hg : permutationPull p σ g' = g := permutationPull_inverse p σ g
  rw [← hg, (permutationPull p σ).inner_map_map,
    transition_pairing_permute h8 p hp hperm t ht σ]

theorem N11PermutationStatement_holds : SFLean.Full.Magnetic.N11PermutationStatement := by
  intro h8 p hp hperm t ht σ f g hfg
  have hg : permutationPull p σ f = g :=
    Lp.ext ((permutationPull_ae p σ f).trans hfg)
  have heq := transition_permutationPull h8 p hp hperm t ht σ f
  rw [hg] at heq
  exact (permutationPull_ae p σ (transition p t f)).symm.trans
    (heq ▸ Filter.EventuallyEq.rfl)

end SFLean.Full.W.MGX106
