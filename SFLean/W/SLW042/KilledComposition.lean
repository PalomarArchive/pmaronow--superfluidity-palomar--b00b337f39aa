module

public import SFLean.W.SLW042.TorusComposition

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW042
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem measurable_measure_restrict {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : A → Measure B) (hf : Measurable f) (S : Set B) (hS : MeasurableSet S) :
    Measurable (fun a => (f a).restrict S) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [Measure.restrict_apply hB]
  exact (Measure.measurable_coe (hB.inter hS)).comp hf

theorem restrict_bind_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (f : A → Measure B) (hf : Measurable f) (S : Set B) (hS : MeasurableSet S) :
    (μ.bind f).restrict S = μ.bind (fun a => (f a).restrict S) := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.bind_apply (hB.inter hS) hf.aemeasurable,
    Measure.bind_apply hB (measurable_measure_restrict f hf S hS).aemeasurable]
  simp only [Measure.restrict_apply hB]

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def killedBridge (G : Gas N X) (s : Duration) (Y Z : Config N X) : Measure (SlabPath N X) :=
  (G.bridge s Y Z).restrict G.survival

theorem killedBridge_finite (G : Gas N X) (s : Duration) (Y Z : Config N X)
    (hf : IsFiniteMeasure (G.bridge s Y Z)) : IsFiniteMeasure (killedBridge G s Y Z) := by
  letI := hf
  unfold killedBridge
  infer_instance

theorem measurable_killedBridge (G : Gas N X) (s : Duration)
    (hm : Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2))
    (hS : MeasurableSet G.survival) :
    Measurable (fun c : Config N X × Config N X => killedBridge G s c.1 c.2) :=
  measurable_measure_restrict _ hm _ hS

theorem killedBridge_zero_of_endpoint (G : Gas N X) (s : Duration) (Y Z : Config N X)
    (he : ∀ᵐ x ∂G.bridge s Y Z, x oneTime = Z)
    (hS : ∀ x, x ∈ G.survival → x oneTime ∈ G.configurations)
    (hZ : Z ∉ G.configurations) : killedBridge G s Y Z = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [killedBridge, Measure.restrict_apply_univ]
  apply measure_mono_null (t := {x | x oneTime ≠ Z})
  · intro x hx hxZ
    apply hZ
    exact hxZ ▸ hS x hx
  · exact ae_iff.1 he

theorem killedBridge_composition [T2Space X] [BorelSpace X] [RegularSpace X] [SecondCountableTopology X]
    (G : Gas N X)
    (hm : ∀ s, Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2))
    (hf : ∀ s Y Z, IsFiniteMeasure (G.bridge s Y Z)) (hS : MeasurableSet G.survival)
    (he : ∀ s Y Z, ∀ᵐ x ∂G.bridge s Y Z, x oneTime = Z)
    (hsurv : ∀ x, x ∈ G.survival → x oneTime ∈ G.configurations)
    (s t : Duration) (Y Z : Config N X)
    (hfree : (G.spatial.bind (fun U => (G.bridge s Y U).prod (G.bridge t U Z))).map
      (concatPaths G s t) = G.bridge (addDuration s t) Y Z)
    (hkill : ∀ᵐ p ∂G.spatial.bind (fun U => (G.bridge s Y U).prod (G.bridge t U Z)),
      concatPaths G s t p ∈ G.survival ↔ p.1 ∈ G.survival ∧ p.2 ∈ G.survival) :
    (cutMeasure G).bind (fun U =>
      ((killedBridge G s Y U).prod (killedBridge G t U Z)).map (concatPaths G s t)) =
        killedBridge G (addDuration s t) Y Z := by
  let P := concatPaths G s t
  let F : Config N X → Measure (SlabPath N X × SlabPath N X) := fun U =>
    (G.bridge s Y U).prod (G.bridge t U Z)
  let K : Config N X → Measure (SlabPath N X) := fun U =>
    ((killedBridge G s Y U).prod (killedBridge G t U Z)).map P
  have hP : Measurable P := measurable_concatPaths G s t
  have hF : Measurable F := SFLean.Full.W.PATH012.measurable_family_prod
    (hm s).of_uncurry_left (hm t).of_uncurry_right (hf s Y) (fun U => hf t U Z)
  have hK : Measurable K := measurable_finite_prod_map _ _
    (measurable_killedBridge G s (hm s) hS).of_uncurry_left
    (measurable_killedBridge G t (hm t) hS).of_uncurry_right
    (fun U => killedBridge_finite G s Y U (hf s Y U))
    (fun U => killedBridge_finite G t U Z (hf t U Z)) P hP
  have hcut : (cutMeasure G).bind K = G.spatial.bind K := by
    ext B hB
    rw [Measure.bind_apply hB hK.aemeasurable, Measure.bind_apply hB hK.aemeasurable]
    apply setLIntegral_eq_of_support_subset
    intro U hU
    by_contra hout
    have hz := killedBridge_zero_of_endpoint G s Y U (he s Y U) hsurv hout
    exact hU (by simp [K, hz])
  change (cutMeasure G).bind K = _
  rw [hcut]
  have hprod (U : Config N X) :
      (F U).restrict (G.survival ×ˢ G.survival) =
        (killedBridge G s Y U).prod (killedBridge G t U Z) := by
    letI := hf s Y U
    letI := hf t U Z
    exact (Measure.prod_restrict (μ := G.bridge s Y U) (ν := G.bridge t U Z) _ _).symm
  have hres : (G.spatial.bind F).restrict (P ⁻¹' G.survival) =
      (G.spatial.bind F).restrict (G.survival ×ˢ G.survival) :=
    Measure.restrict_congr_set (hkill.mono (fun _ h => propext h))
  calc
    G.spatial.bind K = ((G.spatial.bind F).restrict (G.survival ×ˢ G.survival)).map P := by
      rw [restrict_bind_eq _ _ hF _ (hS.prod hS),
        SFLean.Full.W.PATH030.map_bind_eq _ _
          (measurable_measure_restrict F hF _ (hS.prod hS)) _ hP]
      simp only [hprod]
      rfl
    _ = ((G.spatial.bind F).restrict (P ⁻¹' G.survival)).map P := by rw [hres]
    _ = ((G.spatial.bind F).map P).restrict G.survival := (Measure.restrict_map hP hS).symm
    _ = killedBridge G (addDuration s t) Y Z := by rw [hfree]; rfl

end SFLean.Full.W.SLW042
