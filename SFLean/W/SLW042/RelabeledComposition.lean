module

public import SFLean.W.SLW042.KilledComposition
public import SFLean.W.SLW042.Permutations

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW042
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def encodeSlab (π : Equiv.Perm (Fin N)) (x : SlabPath N X) : Slab N X := (⟨π, π.bijective⟩, x)

theorem measurable_encodeSlab (π : Equiv.Perm (Fin N)) : Measurable (encodeSlab (X := X) π) :=
  measurable_const.prodMk measurable_id

def fixedFactor (G : Gas N X) (s : Duration) (Y Z : Config N X) (π : Equiv.Perm (Fin N)) :
    Measure (Slab N X) := (killedBridge G s Y (fun i => Z (π i))).map (encodeSlab π)

theorem fixedFactor_finite (G : Gas N X) (s : Duration) (Y Z : Config N X)
    (π : Equiv.Perm (Fin N)) (hf : IsFiniteMeasure (G.bridge s Y (fun i => Z (π i)))) :
    IsFiniteMeasure (fixedFactor G s Y Z π) := by
  letI := killedBridge_finite G s Y (fun i => Z (π i)) hf
  exact Measure.isFiniteMeasure_map _ _

theorem measurable_fixedFactor (G : Gas N X) (s : Duration)
    (hm : Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2))
    (hS : MeasurableSet G.survival) (π : Equiv.Perm (Fin N)) :
    Measurable (fun c : Config N X × Config N X => fixedFactor G s c.1 c.2 π) := by
  have hp : Measurable (fun c : Config N X × Config N X => (c.1, fun i => c.2 (π i))) := by
    fun_prop
  exact (Measure.measurable_map _ (measurable_encodeSlab π)).comp
    ((measurable_killedBridge G s hm hS).comp hp)

theorem binaryCat_relabel (G : Gas N X) (s t : Duration) (d e : Slab N X) :
    (binaryCat G s t d e).2 = concatPaths G s t (d.2, relabelPath d.1.val e.2) := by
  by_cases h : compatiblePair d e
  · have hi : compatiblePair (identityCode N,d.2) (identityCode N,relabelPath d.1.val e.2) := h
    rw [binaryCat_path_of_compatible G s t d e h]
    unfold concatPaths
    rw [binaryCat_path_of_compatible G s t _ _ hi]
    rfl
  · have hi : ¬ compatiblePair (identityCode N,d.2) (identityCode N,relabelPath d.1.val e.2) := h
    rw [binaryCat_path_of_incompatible G s t d e h]
    unfold concatPaths
    rw [binaryCat_path_of_incompatible G s t _ _ hi]

theorem binaryCat_encoded (G : Gas N X) (s t : Duration) (π τ : Equiv.Perm (Fin N))
    (x y : SlabPath N X) :
    binaryCat G s t (encodeSlab π x) (encodeSlab τ y) =
      encodeSlab (τ * π) (concatPaths G s t (x, relabelPath π y)) := by
  apply Prod.ext
  · rfl
  · exact binaryCat_relabel G s t _ _

theorem killedBridge_relabel (G : Gas N X) (s : Duration) (Y Z : Config N X)
    (hS : MeasurableSet G.survival) (π : Equiv.Perm (Fin N))
    (hR : (G.bridge s Y Z).map (relabelPath π) = G.bridge s (fun i => Y (π i)) (fun i => Z (π i)))
    (hI : ∀ x : SlabPath N X, relabelPath π x ∈ G.survival ↔ x ∈ G.survival)
    [BorelSpace X] :
    (killedBridge G s Y Z).map (relabelPath π) =
      killedBridge G s (fun i => Y (π i)) (fun i => Z (π i)) := by
  have he : relabelPath π ⁻¹' G.survival = G.survival := Set.ext hI
  unfold killedBridge
  rw [← hR, Measure.restrict_map (continuous_relabelPath π).measurable hS, he]

theorem map_prod_relabel {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (R : B → C) (hR : Measurable R) (f : A × C → D) (hf : Measurable f) :
    (μ.prod ν).map (fun p => f (p.1, R p.2)) = (μ.prod (ν.map R)).map f := by
  have h := congrArg (fun ρ : Measure (A × C) => ρ.map f)
    (Measure.map_prod_map μ ν measurable_id hR)
  rw [Measure.map_id, Measure.map_map hf (measurable_id.prodMap hR)] at h
  exact h.symm

def joinedFactor (G : Gas N X) (s t : Duration) (Y Z : Config N X)
    (π τ : Equiv.Perm (Fin N)) (U : Config N X) : Measure (Slab N X) :=
  ((fixedFactor G s Y U π).prod (fixedFactor G t U Z τ)).map (fun p => binaryCat G s t p.1 p.2)

theorem joinedFactor_relabel [T2Space X] [BorelSpace X] [RegularSpace X] [SecondCountableTopology X]
    (G : Gas N X) (s t : Duration) (Y Z U : Config N X) (π τ : Equiv.Perm (Fin N))
    (hf : ∀ s Y Z, IsFiniteMeasure (G.bridge s Y Z)) (hS : MeasurableSet G.survival)
    (hR : ∀ s Y Z (π : Equiv.Perm (Fin N)), (G.bridge s Y Z).map (relabelPath π) =
      G.bridge s (fun i => Y (π i)) (fun i => Z (π i)))
    (hI : ∀ (π : Equiv.Perm (Fin N)) x, relabelPath π x ∈ G.survival ↔ x ∈ G.survival) :
    joinedFactor G s t Y Z π τ U =
      ((killedBridge G s Y (fun i => U (π i))).prod
        (killedBridge G t (fun i => U (π i)) (fun i => Z ((τ * π) i)))).map
          (fun p => encodeSlab (τ * π) (concatPaths G s t p)) := by
  letI := killedBridge_finite G s Y (fun i => U (π i)) (hf s Y _)
  letI := killedBridge_finite G t U (fun i => Z (τ i)) (hf t U _)
  have hb := measurable_binaryCat G s t
  have henc := measurable_encodeSlab (X := X) (τ * π)
  have hc := measurable_concatPaths G s t
  rw [joinedFactor, fixedFactor, fixedFactor,
    Measure.map_prod_map _ _ (measurable_encodeSlab π) (measurable_encodeSlab τ),
    Measure.map_map hb ((measurable_encodeSlab π).prodMap (measurable_encodeSlab τ))]
  have he : (fun p : Slab N X × Slab N X => binaryCat G s t p.1 p.2) ∘
      Prod.map (encodeSlab π) (encodeSlab τ) =
        fun p : SlabPath N X × SlabPath N X =>
          encodeSlab (τ * π) (concatPaths G s t (p.1, relabelPath π p.2)) := by
    funext p
    exact binaryCat_encoded G s t π τ p.1 p.2
  rw [he, map_prod_relabel _ _ _ (continuous_relabelPath π).measurable
    (fun p => encodeSlab (τ * π) (concatPaths G s t p)) (henc.comp hc),
    killedBridge_relabel G t U (fun i => Z (τ i)) hS π (hR _ _ _ _) (hI π)]
  rfl

theorem joinedFactor_composition [T2Space X] [BorelSpace X] [RegularSpace X] [SecondCountableTopology X]
    (G : Gas N X)
    (hm : ∀ s, Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2))
    (hf : ∀ s Y Z, IsFiniteMeasure (G.bridge s Y Z)) (hS : MeasurableSet G.survival)
    (hR : ∀ s Y Z (π : Equiv.Perm (Fin N)), (G.bridge s Y Z).map (relabelPath π) =
      G.bridge s (fun i => Y (π i)) (fun i => Z (π i)))
    (hI : ∀ (π : Equiv.Perm (Fin N)) x, relabelPath π x ∈ G.survival ↔ x ∈ G.survival)
    (hP : ∀ π : Equiv.Perm (Fin N),
      MeasurePreserving (fun U : Config N X => fun i => U (π i)) (cutMeasure G) (cutMeasure G))
    (hD : ∀ π : Equiv.Perm (Fin N), ∀ U : Config N X,
      (fun i => U (π i)) ∈ G.configurations ↔ U ∈ G.configurations)
    (hK : ∀ (s t : Duration) Y Z, Y ∈ G.configurations → Z ∈ G.configurations →
      (cutMeasure G).bind (fun U => ((killedBridge G s Y U).prod (killedBridge G t U Z)).map
        (concatPaths G s t)) = killedBridge G (addDuration s t) Y Z)
    (s t : Duration) (Y Z : Config N X) (hY : Y ∈ G.configurations) (hZ : Z ∈ G.configurations)
    (π τ : Equiv.Perm (Fin N)) :
    (cutMeasure G).bind (joinedFactor G s t Y Z π τ) = fixedFactor G (addDuration s t) Y Z (τ * π) := by
  let P := concatPaths G s t
  let E := encodeSlab (X := X) (τ * π)
  let F : Config N X → Measure (SlabPath N X) := fun U =>
    ((killedBridge G s Y U).prod (killedBridge G t U (fun i => Z ((τ * π) i)))).map P
  have hF : Measurable F := measurable_finite_prod_map _ _
    (measurable_killedBridge G s (hm s) hS).of_uncurry_left
    (measurable_killedBridge G t (hm t) hS).of_uncurry_right
    (fun U => killedBridge_finite G s Y U (hf s Y U))
    (fun U => killedBridge_finite G t U _ (hf t U _)) P (measurable_concatPaths G s t)
  have hE : Measurable E := measurable_encodeSlab _
  have hFE : Measurable (fun U => (F U).map E) := (Measure.measurable_map E hE).comp hF
  calc
    _ = (cutMeasure G).bind (fun U => (F (fun i => U (π i))).map E) := by
      congr 1
      funext U
      rw [joinedFactor_relabel G s t Y Z U π τ hf hS hR hI,
        Measure.map_map hE (measurable_concatPaths G s t)]
      rfl
    _ = ((cutMeasure G).map (fun U i => U (π i))).bind (fun U => (F U).map E) :=
      (SFLean.Full.W.PATH030.bind_map_eq _ _ (hP π).measurable _ hFE).symm
    _ = (cutMeasure G).bind (fun U => (F U).map E) := by rw [(hP π).map_eq]
    _ = ((cutMeasure G).bind F).map E := (SFLean.Full.W.PATH030.map_bind_eq _ _ hF _ hE).symm
    _ = _ := by rw [hK s t Y _ hY ((hD (τ * π) Z).2 hZ)]; rfl

end SFLean.Full.W.SLW042
