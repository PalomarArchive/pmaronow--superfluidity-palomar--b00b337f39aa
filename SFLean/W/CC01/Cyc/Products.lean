module

public import SFLean.W.CYW009.ProductSplit
public import SFLean.W.CYW010.Sectors
public import SFLean.W.CYW012.StartSplit
public import SFLean.W.CYW011.LoopSlicing
public import SFLean.W.SLW040.TorusSplit
public import SFLean.W.SLW042.PhysicalBridges

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CC01.Cyc
open SFLean.Full.Defs.Paths SFLean.Full.Cycles
open SFLean.Full.W.CYW010

attribute [local irreducible] euclideanBridge torusBridge

def headLabels (n : ℕ) : SplitLabels (n + 1) 1 n where
  toFun := Fin.cases (.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv i := by
    rcases i with i | i
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    · rfl

def prependPath {n : ℕ} {L : Length} (p : Loop L × ConfigurationPath n L) :
    ConfigurationPath (n + 1) L :=
  ⟨fun u => Fin.cons (p.1 u) (p.2 u), by fun_prop⟩

theorem continuous_prependPath (n : ℕ) (L : Length) :
    Continuous (prependPath (n := n) (L := L)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Loop L × ConfigurationPath n L) × Time =>
    (Fin.cons (p.1.1 p.2) (p.1.2 p.2) : Configuration (n + 1) L))
  fun_prop

theorem prepend_split (n : ℕ) (L : Length) (x : ConfigurationPath (n + 1) L) :
    prependPath (particlePath 1 L (splitTorusPath L (headLabels n) x).1 0,
      (splitTorusPath L (headLabels n) x).2) = x := by
  ext u i c
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem splitStart_lifted {N m r : ℕ} (e : SplitLabels N m r) (L : Length)
    (Y : Start N) (k : Sector N) :
    splitStart e (liftedEndpoint N L Y k) =
      (liftedEndpoint m L (splitStart e Y).1 (splitSector e k).1,
       liftedEndpoint r L (splitStart e Y).2 (splitSector e k).2) := rfl

theorem map_sum_product {I J K A B C : Type*}
    [Countable I] [Countable J] [Countable K]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (e : I ≃ J × K) (μ : I → Measure A) (ν : J → Measure B) (ξ : K → Measure C)
    (hξ : ∀ k, IsFiniteMeasure (ξ k)) (f : A → B × C) (hf : Measurable f)
    (he : ∀ i, (μ i).map f = (ν (e i).1).prod (ξ (e i).2)) :
    (Measure.sum μ).map f = (Measure.sum ν).prod (Measure.sum ξ) := by
  letI : ∀ k, IsFiniteMeasure (ξ k) := hξ
  rw [Measure.map_sum hf.aemeasurable, Measure.prod_sum]
  calc
    _ = Measure.sum (fun i => (ν (e i).1).prod (ξ (e i).2)) :=
      congrArg Measure.sum (funext he)
    _ = _ := Measure.sum_comp_equiv e (fun p : J × K => (ν p.1).prod (ξ p.2))

theorem projectedBridge_product {N m r : ℕ} (e : SplitLabels N m r)
    (L : Length) (β : Duration) (X Y : Start N) :
    ((euclideanBridge N β X Y).map (projectedPath N L)).map (splitTorusPath L e) =
      ((euclideanBridge m β (splitStart e X).1 (splitStart e Y).1).map
        (projectedPath m L)).prod
      ((euclideanBridge r β (splitStart e X).2 (splitStart e Y).2).map
        (projectedPath r L)) := by
  letI := bridge_finite m β (splitStart e X).1 (splitStart e Y).1
  letI := bridge_finite r β (splitStart e X).2 (splitStart e Y).2
  calc
    _ = ((euclideanBridge N β X Y).map (splitEuclideanPath e)).map
        (Prod.map (projectedPath m L) (projectedPath r L)) := by
      rw [Measure.map_map (continuous_split_torus L e).measurable
        (continuous_projected N L).measurable,
        Measure.map_map ((continuous_projected m L).measurable.prodMap
          (continuous_projected r L).measurable) (continuous_split_euclidean e).measurable]
      rfl
    _ = _ := by
      rw [SFLean.Full.W.CYW009.EuclideanProductSplitStatement_holds,
        Measure.map_prod_map _ _ (continuous_projected m L).measurable
          (continuous_projected r L).measurable]

theorem torusBridge_product {N m r : ℕ} (e : SplitLabels N m r)
    (L : Length) (β : Duration) (X Y : Start N) :
    (torusBridge N L β X Y).map (splitTorusPath L e) =
      (torusBridge m L β (splitStart e X).1 (splitStart e Y).1).prod
      (torusBridge r L β (splitStart e X).2 (splitStart e Y).2) := by
  unfold torusBridge
  refine map_sum_product (splitSector e) _ _ _ ?_ _
    (continuous_split_torus L e).measurable ?_
  · intro k
    letI := bridge_finite r β (splitStart e X).2 (liftedEndpoint r L (splitStart e Y).2 k)
    infer_instance
  · intro k
    rw [projectedBridge_product, splitStart_lifted]

def scalarBridge (L : Length) (β : Duration) (x z : R3) : Measure (Loop L) :=
  (torusBridge 1 L β (fun _ => x) (fun _ => z)).map (fun p => particlePath 1 L p 0)

theorem torusBridge_prepend (n : ℕ) (L : Length) (β : Duration)
    (x z : R3) (X Y : Start n) :
    torusBridge (n + 1) L β (Fin.cons x X) (Fin.cons z Y) =
      ((scalarBridge L β x z).prod (torusBridge n L β X Y)).map prependPath := by
  letI := SFLean.Full.W.SLW042.torusBridge_finite 1 L β (fun _ => x) (fun _ => z)
  letI := SFLean.Full.W.SLW042.torusBridge_finite n L β X Y
  have h := congrArg (fun μ => μ.map (fun p : ConfigurationPath 1 L × ConfigurationPath n L =>
    prependPath (particlePath 1 L p.1 0, p.2)))
    (torusBridge_product (headLabels n) L β (Fin.cons x X) (Fin.cons z Y))
  have hp := (SFLean.Full.W.CYW011.continuous_particlePath 1 L 0).measurable
  have hc := (continuous_prependPath n L).measurable
  have hs : splitStart (headLabels n) (Fin.cons x X) = ((fun _ => x), X) := by
    apply Prod.ext <;> funext i <;> rfl
  have ht : splitStart (headLabels n) (Fin.cons z Y) = ((fun _ => z), Y) := by
    apply Prod.ext <;> funext i <;> rfl
  rw [hs, ht] at h
  have hcp : Measurable (fun p : ConfigurationPath 1 L × ConfigurationPath n L =>
      prependPath (particlePath 1 L p.1 0, p.2)) := hc.comp (hp.prodMap measurable_id)
  rw [Measure.map_map hcp (continuous_split_torus L (headLabels n)).measurable] at h
  have hid : (fun p : ConfigurationPath 1 L × ConfigurationPath n L =>
    prependPath (particlePath 1 L p.1 0, p.2)) ∘ splitTorusPath L (headLabels n) = id :=
    funext (prepend_split n L)
  rw [hid, Measure.map_id] at h
  rw [scalarBridge, ← Measure.map_id (μ := torusBridge n L β X Y),
    Measure.map_prod_map _ _ hp measurable_id,
    Measure.map_map hc (hp.prodMap measurable_id)]
  exact h

def spatialLaw (L : Length) : Measure R3 :=
  euclideanLebesgue.restrict {x : R3 | ∀ c, x c ∈ Ico 0 L.val}

theorem spatialLaw_finite (L : Length) : IsFiniteMeasure (spatialLaw L) := by
  let K : Set R3 := WithLp.toLp 2 '' (univ.pi (fun _ : Fin 3 => Icc 0 L.val))
  have hK : IsCompact K :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).image (by fun_prop)
  have hs : {x : R3 | ∀ c, x c ∈ Ico 0 L.val} ⊆ K := by
    intro x hx
    exact ⟨WithLp.ofLp x, fun c _ => ⟨(hx c).1, (hx c).2.le⟩, rfl⟩
  letI : IsFiniteMeasureOnCompacts euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  constructor
  rw [spatialLaw, Measure.restrict_apply_univ]
  exact (measure_mono hs).trans_lt hK.measure_lt_top

theorem startLaw_cons (n : ℕ) (L : Length) :
    startLaw (n + 1) L = ((spatialLaw L).prod (startLaw n L)).map
      (fun p => Fin.cons p.1 p.2) := by
  rw [SFLean.Full.W.CYW012.startLaw_pi, SFLean.Full.W.CYW012.startLaw_pi]
  letI := spatialLaw_finite L
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => spatialLaw L) 0).symm.map_eq
  simpa [MeasurableEquiv.piFinSuccAbove, Fin.consEquiv, spatialLaw] using h.symm

theorem startLaw_zero (L : Length) : startLaw 0 L = Measure.dirac (fun i => Fin.elim0 i) := by
  rw [SFLean.Full.W.CYW012.startLaw_pi]
  exact Measure.pi_of_empty _

end SFLean.Full.W.CC01.Cyc
