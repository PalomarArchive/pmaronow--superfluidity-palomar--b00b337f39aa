module

public import SFLean.W.RESID228.ColorSlices
public import SFLean.W.RESID228.SourceSlices
public import SFLean.Full.Contrib.RESID228.Slices

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID228
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.RESID12 SFLean.Full.W.THW071 SFLean.Full.W.AFD27

theorem color_slices_append {U O : Set Point} {a b : ℕ} {r : ℝ} {m : Masks}
    (hm : masksValid (.container U) O m) {u : Jet (.container U) (a+b)}
    (hu : u ∈ formDomain (.container U) r (a+b) univ true) :
    (∀ᵐ Y ∂configLaw (.container U) b,
      coordinateJet (fun Z : Config a × Config b => Fin.append Z.1 Z.2)
        (fun p : Direction a => (Fin.castAdd b p.1,p.2))
        (colorJet hm (firstLabels (a+b) a) u) Y ∈
          formDomain (.container U) r a univ true) ∧
    (∀ᵐ X ∂configLaw (.container U) a,
      coordinateJet (fun Z : Config b × Config a => Fin.append Z.2 Z.1)
        (fun p : Direction b => (Fin.natAdd a p.1,p.2))
        (colorJet hm (firstLabels (a+b) a) u) X ∈
          formDomain (.container U) r b univ true) := by
  let g := Geometry.container U
  let := THW008.configLaw_sigmaFinite g a
  let := THW008.configLaw_sigmaFinite g b
  obtain ⟨L, hi, ho⟩ := hm.1
  have bi (x : Point) : |m.inside x| ≤ 1 := by
    simpa [AFD27.choice] using choice_abs_le_one hm true x
  have bo (x : Point) : |m.outside x| ≤ 1 := by
    simpa [AFD27.choice] using choice_abs_le_one hm false x
  have hGi : multiplierValid g a (sameFactor m.inside) := sameFactor_valid hi bi a
  have hGo : multiplierValid g b (sameFactor m.outside) := sameFactor_valid ho bo b
  have heleft := coordinate_color_product hm (firstLabels (a+b) a)
    (THW008.append_measurePreserving g a b)
    (fun p : Direction a => (Fin.castAdd b p.1,p.2)) hGi (sameFactor m.outside)
    (by intro X Y; rw [colorFactor_append]; ring)
    (by
      filter_upwards [] with Y
      filter_upwards [masks_config_ae_differentiable hm a] with X hX
      intro p
      rw [colorDerivative_append_left,
        sameFactor_derivative m.inside X (fun i => (hX i).1) p]
      ring) u
  have hright : MeasurePreserving
      (fun Z : Config b × Config a => Fin.append Z.2 Z.1)
      ((configLaw g b).prod (configLaw g a)) (configLaw g (a+b)) :=
    (THW008.append_measurePreserving g a b).comp Measure.measurePreserving_swap
  have heright := coordinate_color_product hm (firstLabels (a+b) a) hright
    (fun p : Direction b => (Fin.natAdd a p.1,p.2)) hGo (sameFactor m.inside)
    (by intro X Y; rw [colorFactor_append])
    (by
      filter_upwards [] with Y
      filter_upwards [masks_config_ae_differentiable hm b] with X hX
      intro p
      rw [colorDerivative_append_right,
        sameFactor_derivative m.outside X (fun i => (hX i).2) p]
      ring) u
  constructor
  · filter_upwards [heleft, left_source_slice hu] with Y he hY
    rw [he]
    exact (THW019.formSubmodule g r a univ true).smul_mem _
      (realOnJet_mem_formDomain hGi hY)
  · filter_upwards [heright, right_source_slice hu] with X he hX
    rw [he]
    exact (THW019.formSubmodule g r b univ true).smul_mem _
      (realOnJet_mem_formDomain hGo hX)

theorem color_slices_of_add_eq {U O : Set Point} (a b J : ℕ) (h : a+b = J)
    {r : ℝ} {m : Masks} (hm : masksValid (.container U) O m) (u : Jet (.container U) J)
    (hu : u ∈ formDomain (.container U) r J univ true) :
    (∀ᵐ Y ∂configLaw (.container U) b,
      coordinateJet (fun Z : Config a × Config b => Fin.append Z.1 Z.2 ∘ Fin.cast h.symm)
        (fun p : Direction a => (Fin.cast h (Fin.castAdd b p.1),p.2))
        (colorJet hm (firstLabels J a) u) Y ∈ formDomain (.container U) r a univ true) ∧
    (∀ᵐ X ∂configLaw (.container U) a,
      coordinateJet (fun Z : Config b × Config a => Fin.append Z.2 Z.1 ∘ Fin.cast h.symm)
        (fun p : Direction b => (Fin.cast h (Fin.natAdd a p.1),p.2))
        (colorJet hm (firstLabels J a) u) X ∈ formDomain (.container U) r b univ true) := by
  subst J
  simpa only [Fin.cast_refl, Function.comp_id, id_eq] using color_slices_append hm hu

theorem ContainerSlicedColorFormStatement_holds :
    SFLean.Full.Contrib.RESID228.ContainerSlicedColorFormStatement := by
  intro p _hp hcontainer J i hi O m hm u hu
  rcases p with ⟨g, N, alpha, T⟩
  obtain ⟨U, hg⟩ := hcontainer
  dsimp only at hg
  subst g
  exact color_slices_of_add_eq i (J-i) J (Nat.add_sub_of_le hi) hm u hu

end SFLean.Full.W.RESID228
