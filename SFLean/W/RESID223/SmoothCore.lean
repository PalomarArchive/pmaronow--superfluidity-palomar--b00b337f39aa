module

public import SFLean.W.RESID223.Factors

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Classical MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal ContDiff

namespace SFLean.Full.W.RESID223

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071 SFLean.Full.W.AFD27

theorem insideFactor_smooth {m : Masks} (hm : ContDiff ℝ ∞ m.inside) (i : ℕ) :
    ContDiff ℝ ∞ (colorFactor (J := i) m Finset.univ) := by
  have he : colorFactor (J := i) m Finset.univ =
      fun X : Config i => ∏ a, m.inside (X a) := by
    funext X
    simp [colorFactor]
  rw [he]
  exact contDiff_prod fun a _ => hm.comp (contDiff_apply ℝ Point a)

theorem insideFactor_periodic {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (i : ℕ) :
    periodicReal g i (colorFactor m Finset.univ) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z X
    simp only [colorFactor, Finset.mem_univ, ↓reduceIte]
    apply congrArg Complex.ofReal
    apply Finset.prod_congr rfl
    intro a _
    have h := hm.2.1 (fun _ => z a) (fun _ => X a)
    exact Complex.ofReal_injective h

theorem insideFactor_symmetric (m : Masks) (i : ℕ) :
    symmetricReal i (colorFactor m Finset.univ) := by
  intro π X
  simp only [colorFactor, Finset.mem_univ, ↓reduceIte]
  exact Equiv.prod_comp π (fun a => m.inside (X a))

theorem insideFactor_support {m : Masks} {i : ℕ} (a : Fin i) :
    tsupport (colorFactor m (Finset.univ : Finset (Fin i))) ⊆
      (fun X => X a) ⁻¹' tsupport m.inside := by
  apply closure_minimal ?_ ((isClosed_tsupport m.inside).preimage (continuous_apply a))
  intro X hX
  apply subset_tsupport
  have hprod : (∏ b : Fin i, m.inside (X b)) ≠ 0 := by
    simpa only [Function.mem_support, colorFactor, Finset.mem_univ, ↓reduceIte] using hX
  exact Finset.prod_ne_zero_iff.mp hprod a (Finset.mem_univ a)

theorem insideFactor_derivative {m : Masks} (hm : ContDiff ℝ ∞ m.inside)
    {i : ℕ} (p : Direction i) (X : Config i) :
    fderiv ℝ (colorFactor m Finset.univ) X (Pi.single p.1 (Pi.single p.2 1)) =
      colorDerivative m Finset.univ p X := by
  have hder (a : Fin i) : HasFDerivAt (fun Y : Config i => m.inside (Y a))
      ((fderiv ℝ m.inside (X a)).comp (ContinuousLinearMap.proj a)) X :=
    ((hm.differentiable (by simp) (X a)).hasFDerivAt).comp X (hasFDerivAt_apply a X)
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (fun a _ => hder a)
  have hF : (fun Y : Config i => ∏ a, m.inside (Y a)) =
      colorFactor m Finset.univ := by
    funext Y
    simp [colorFactor]
  rw [hF] at h
  rw [h.fderiv]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p.1]
  · simp [colorDerivative, SFLean.Full.W.AFD27.choice, choiceDerivative]
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · simp

theorem inside_product_derivative {m : Masks} (hm : ContDiff ℝ ∞ m.inside)
    {i : ℕ} {f : Config i → ℂ} (hf : ContDiff ℝ ∞ f) (p : Direction i) :
    derivative i (fun X => (colorFactor m Finset.univ X : ℂ) * f X) p =
      fun X => (colorFactor m Finset.univ X : ℂ) * derivative i f p X +
        (colorDerivative m Finset.univ p X : ℂ) * f X := by
  funext X
  have hc := Complex.ofRealCLM.hasFDerivAt.comp X
    ((insideFactor_smooth hm i).differentiable (by simp) X).hasFDerivAt
  have hd := hc.mul ((hf.differentiable (by simp) X).hasFDerivAt)
  change HasFDerivAt (fun X => (colorFactor m Finset.univ X : ℂ) * f X) _ X at hd
  unfold derivative
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, Function.comp_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    insideFactor_derivative hm]
  ring

theorem all_inside_smoothCore {g : Geometry} {r : ℝ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (hms : ContDiff ℝ ∞ m.inside) {i : ℕ}
    {u : Jet g i} (hu : u ∈ smoothCore g r i univ true) :
    colorJet hm Finset.univ u ∈ smoothCore g r i O true := by
  obtain ⟨f, hfs, hfp, hfc, hfsupp, hfb, hf, hd, rfl⟩ := hu
  let F : Config i → ℂ := fun X => (colorFactor m Finset.univ X : ℂ) * f X
  have hF : MemLp F 2 (configLaw g i) := (colorFactor_memLp hm Finset.univ).mul hf
  have hDF (p : Direction i) : MemLp (derivative i F p) 2 (configLaw g i) := by
    rw [inside_product_derivative hms hfs]
    exact ((colorFactor_memLp hm Finset.univ).mul (hd p)).add
      ((colorDerivative_memLp hm Finset.univ p).mul hf)
  refine ⟨F, (Complex.ofRealCLM.contDiff.comp (insideFactor_smooth hms i)).mul hfs,
    ?_, ?_, ?_, ?_, hF, hDF, ?_⟩
  · cases g with
    | container U => trivial
    | torus L =>
      intro z X
      dsimp only [F]
      have hp := insideFactor_periodic hm i z X
      change (colorFactor m Finset.univ (fun a c => X a c + L.val * (z a c : ℝ)) : ℂ) =
        (colorFactor m Finset.univ X : ℂ) at hp
      rw [hp, hfp z X]
  · cases g with
    | container U => exact hfc.mul_left
    | torus L => trivial
  · intro X hX
    have ha := hfsupp (tsupport_mul_subset_right hX)
    refine ⟨fun a => ⟨(ha.1 a).1, ?_⟩, ha.2⟩
    apply hm.2.2.2.2
    exact insideFactor_support a
      ((tsupport_comp_subset (g := Complex.ofReal) rfl _)
        (tsupport_mul_subset_left hX))
  · intro _ π X
    dsimp only [F]
    rw [insideFactor_symmetric m i π X, hfb rfl π X]
  · apply Prod.ext
    · apply Lp.ext
      filter_upwards [colorMultiplier_coe hm Finset.univ (hf.toLp f),
        hf.coeFn_toLp, hF.coeFn_toLp] with X h1 h2 h3
      change colorMultiplier hm Finset.univ (hf.toLp f) X = _
      rw [h1, h2, h3]
    · funext p
      apply Lp.ext
      filter_upwards [colorJet_snd_coe hm Finset.univ
        (hf.toLp f, fun p => (hd p).toLp (derivative i f p)) p,
        hf.coeFn_toLp, (hd p).coeFn_toLp, (hDF p).coeFn_toLp]
        with X h1 h2 h3 h4
      rw [h1, h4, inside_product_derivative hms hfs]
      dsimp only
      rw [h2, h3]

theorem all_inside_domain_of_smooth {g : Geometry} {r : ℝ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (hms : ContDiff ℝ ∞ m.inside) {i : ℕ}
    {u : Jet g i} (hu : u ∈ formDomain g r i univ true) :
    colorJet hm Finset.univ u ∈ formDomain g r i O true := by
  apply closure_minimal (s := smoothCore g r i univ true)
    (t := (colorJet hm Finset.univ) ⁻¹' formDomain g r i O true) ?_
    (isClosed_closure.preimage (colorJet hm Finset.univ).continuous) hu
  intro v hv
  exact subset_closure (all_inside_smoothCore hm hms hv)

end SFLean.Full.W.RESID223
