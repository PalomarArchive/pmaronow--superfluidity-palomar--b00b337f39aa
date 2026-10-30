module

public import SFLean.W.WRX023.KernelTools
public import SFLean.W.WRX023.PhysicalOverlap

@[expose] public section

/-! The translated half-time kernel pairing gives the flat heat trace. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Topology

namespace SFLean.Full.W.WRX023
open SFLean.Full.Operators SFLean.Full.Defs SFLean.Full.Response

theorem KernelExpansionPairingStatement_holds :
    SFLean.Full.Response.KernelExpansionPairingStatement := by
  intro hlaw hfactor N hN L a β ha hne U B hU hB hL2 hexpand v
  let := torusLaw_finite hlaw N L
  obtain ⟨K, terms, hK, ht, hs⟩ := hexpand
  let e := fun i : Σ k, Fin (B.size k) => scalar (B.vector i.1 i.2)
  let r := fun i : Σ k, Fin (B.size k) => Real.exp (-β.val * B.energy i.1 / 2)
  let T := kernelTranslation hlaw N L v
  let τ := fun z : Configuration N L × Configuration N L =>
    (z.1, Paths.translate N L v z.2)
  have hp : MeasurePreserving τ ((torusLaw N L).prod (torusLaw N L))
      ((torusLaw N L).prod (torusLaw N L)) :=
    (MeasurePreserving.id (torusLaw N L)).prod (translation_preserving hlaw N L v)
  have hterms (i : Σ k, Fin (B.size k)) :
      (fun z => terms i z) =ᵐ[(torusLaw N L).prod (torusLaw N L)]
        fun z => (r i : ℂ) * e i z.1 * star (e i z.2) := ht i
  have htranslate (i : Σ k, Fin (B.size k)) :
      (fun z => T (terms i) z) =ᵐ[(torusLaw N L).prod (torusLaw N L)]
        fun z => (r i : ℂ) * e i z.1 * star (U (-v) (e i) z.2) := by
    have hu : (fun Y => U (-v) (e i) Y) =ᵐ[torusLaw N L]
        fun Y => e i (Paths.translate N L v Y) := by
      simpa only [neg_neg] using hU.1 (-v) (e i)
    filter_upwards [kernelTranslation_ae hlaw N L v (terms i),
      hp.quasiMeasurePreserving.ae_eq_comp (hterms i),
      (Measure.quasiMeasurePreserving_snd (μ := torusLaw N L)
        (ν := torusLaw N L)).ae_eq_comp hu] with z hz hz' hu'
    change T (terms i) z = terms i (τ z) at hz
    change terms i (τ z) = (r i : ℂ) * e i z.1 *
      star (e i (Paths.translate N L v z.2)) at hz'
    change U (-v) (e i) z.2 = e i (Paths.translate N L v z.2) at hu'
    exact hz.trans (hz'.trans (by rw [hu']))
  have hpair := expansion_pairing e r hB.2.2.2.1 (fun f => U (-v) f)
    T terms K hterms htranslate hs
  have hf : Winding.OverlapFactorization N L a β :=
    hfactor N L a β ⟨hN, ha, hne⟩
  obtain ⟨hfinite, hinner⟩ := overlap_inner hlaw N L a β hf hL2 K hK v
  refine ⟨hfinite, ?_⟩
  have hw (i : Σ k, Fin (B.size k)) : (r i : ℂ) ^ 2 =
      (Real.exp (-β.val * B.energy i.1) : ℂ) := by
    have hr : (r i) ^ 2 = Real.exp (-β.val * B.energy i.1) := by
      dsimp only [r]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    exact_mod_cast hr
  simpa only [hw, T, e, hinner] using hpair

end SFLean.Full.W.WRX023
