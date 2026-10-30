module

public import SFLean.W.RESID329.Products

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Classical MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal ContDiff

namespace SFLean.Full.W.RESID329

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071 SFLean.Full.W.AFD27

theorem pointProductJet_mem_smoothCore {g : Geometry} {r : ℝ} {O : Set Point}
    {a : Point → ℝ} {K : NNReal} (ha : LipschitzWith K a)
    (hb : ∀ x, |a x| ≤ 1) (hs : ContDiff ℝ ∞ a)
    (hp : periodicReal g 1 (fun X => a (X 0))) (hO : tsupport a ⊆ O)
    {i : ℕ} {u : Jet g i} (hu : u ∈ smoothCore g r i univ true) :
    pointProductJet ha hb u ∈ smoothCore g r i O true := by
  obtain ⟨f, hfs, hfp, hfc, hfsupp, hfb, hf, hd, rfl⟩ := hu
  let F : Config i → ℂ := fun X => (pointProduct a X : ℂ) * f X
  have hF : MemLp F 2 (configLaw g i) := (pointProduct_memLp ha.continuous hb).mul hf
  have hder (p : Direction i) : derivative i F p = fun X =>
      (pointProduct a X : ℂ) * derivative i f p X +
      (pointProductDerivative a p X : ℂ) * f X :=
    SFLean.Full.W.RESID223.inside_product_derivative (m := ⟨a, 0⟩) hs hfs p
  have hDF (p : Direction i) : MemLp (derivative i F p) 2 (configLaw g i) := by
    rw [hder]
    exact ((pointProduct_memLp ha.continuous hb).mul (hd p)).add
      ((pointProductDerivative_memLp ha hb p).mul hf)
  refine ⟨F, (Complex.ofRealCLM.contDiff.comp
    (SFLean.Full.W.RESID223.insideFactor_smooth (m := ⟨a, 0⟩) hs i)).mul hfs,
    ?_, ?_, ?_, ?_, hF, hDF, ?_⟩
  · cases g with
    | container U => trivial
    | torus L =>
      intro z X
      dsimp only [F]
      have hp' := pointProduct_periodic hp i z X
      change (pointProduct a (fun b c => X b c + L.val * (z b c : ℝ)) : ℂ) =
        (pointProduct a X : ℂ) at hp'
      rw [hp', hfp z X]
  · cases g with
    | container U => exact hfc.mul_left
    | torus L => trivial
  · intro X hX
    have hparent := hfsupp (tsupport_mul_subset_right hX)
    refine ⟨fun b => ⟨(hparent.1 b).1, ?_⟩, hparent.2⟩
    apply hO
    exact pointProduct_support a b
      ((tsupport_comp_subset (g := Complex.ofReal) rfl _)
        (tsupport_mul_subset_left hX))
  · intro _ π X
    dsimp only [F, pointProduct]
    rw [SFLean.Full.W.RESID223.insideFactor_symmetric ⟨a, 0⟩ i π X, hfb rfl π X]
  · apply Prod.ext
    · apply Lp.ext
      filter_upwards [pointProductJet_fst_coe ha hb
        (hf.toLp f, fun p => (hd p).toLp (derivative i f p)),
        hf.coeFn_toLp, hF.coeFn_toLp] with X h1 h2 h3
      rw [h1, h2, h3]
    · funext p
      apply Lp.ext
      filter_upwards [pointProductJet_snd_coe ha hb
        (hf.toLp f, fun p => (hd p).toLp (derivative i f p)) p,
        hf.coeFn_toLp, (hd p).coeFn_toLp, (hDF p).coeFn_toLp]
        with X h1 h2 h3 h4
      rw [h1, h4, hder]
      dsimp only
      rw [h2, h3]

theorem pointProduct_inside {i : ℕ} (m : Masks) :
    pointProduct (i := i) m.inside = colorFactor m Finset.univ := by
  funext X
  simp [pointProduct_eq, colorFactor]

theorem pointProductDerivative_inside {i : ℕ} (m : Masks) (p : Direction i) :
    pointProductDerivative m.inside p = colorDerivative m Finset.univ p := by
  funext X
  simp [pointProductDerivative_eq, colorDerivative, SFLean.Full.W.AFD27.choice,
    choiceDerivative]

theorem pointProductJet_inside {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {K : NNReal} (hi : LipschitzWith K m.inside)
    (hb : ∀ x, |m.inside x| ≤ 1) {i : ℕ} (u : Jet g i) :
    pointProductJet hi hb u = colorJet hm Finset.univ u := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [pointProductJet_fst_coe hi hb u,
      colorMultiplier_coe hm Finset.univ u.1] with X h1 h2
    exact h1.trans ((congrArg (fun F : Config i → ℝ => (F X : ℂ) * u.1 X)
      (pointProduct_inside m)).trans h2.symm)
  · funext p
    apply Lp.ext
    filter_upwards [pointProductJet_snd_coe hi hb u p,
      colorJet_snd_coe hm Finset.univ u p] with X h1 h2
    rw [h1, h2, pointProduct_inside, pointProductDerivative_inside]

end SFLean.Full.W.RESID329
