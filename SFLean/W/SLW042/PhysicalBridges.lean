module

public import SFLean.W.SLW042.BinaryGeometry
public import SFLean.Full.Slabs.Foundations
public import SFLean.W.PATH008.KernelMeasurable
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH012.Kernel
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH025.KernelBorel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW042
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem tsum_fin_prod {I : Type*} (n : ℕ) (f : Fin n → I → ℝ≥0∞) :
    (∑' k : Fin n → I, ∏ i, f i (k i)) = ∏ i, ∑' a, f i a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => I)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ih, ENNReal.tsum_mul_right]

theorem euclideanBridge_univ (N : ℕ) (s : Duration) (Y Z : Start N) :
    euclideanBridge N s Y Z univ = endpointWeight N s Y Z := by
  letI := (OAIBridge.euclidean_endpoint N s Y Z).1
  simp [euclideanBridge]

theorem torusBridge_univ (N : ℕ) (L : Length) (s : Duration) (Y Z : Start N) :
    torusBridge N L s Y Z univ =
      ∏ i, ∑' k : Fin 3 → ℤ, ENNReal.ofReal (heatDensity s (Z i + L.val • integerVector k - Y i)) := by
  rw [torusBridge, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.map_apply (SFLean.Full.W.PATH012.continuous_projectedPath N L).measurable
    MeasurableSet.univ, preimage_univ, euclideanBridge_univ, endpointWeight, liftedEndpoint]
  exact tsum_fin_prod N
    (fun i (k : Fin 3 → ℤ) => ENNReal.ofReal (heatDensity s (Z i + L.val • integerVector k - Y i)))

theorem torusBridge_finite (N : ℕ) (L : Length) (s : Duration) (Y Z : Start N) :
    IsFiniteMeasure (torusBridge N L s Y Z) := by
  obtain ⟨C, hC, hb⟩ := SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds L s
  refine ⟨?_⟩
  calc
    torusBridge N L s Y Z univ =
        ∏ i, ∑' k : Fin 3 → ℤ, ENNReal.ofReal
          (heatDensity s (Z i + L.val • integerVector k - Y i)) := torusBridge_univ N L s Y Z
    (∏ i, ∑' k : Fin 3 → ℤ, ENNReal.ofReal
        (heatDensity s (Z i + L.val • integerVector k - Y i))) ≤
        ∏ _i : Fin N, ENNReal.ofReal C := by
      apply Finset.prod_le_prod'
      intro i _
      simpa only [sub_add_eq_add_sub] using hb (Z i - Y i)
    _ = ENNReal.ofReal C ^ N := by simp
    _ < ⊤ := (ENNReal.pow_ne_top (by simp)).lt_top

theorem bridgeFamilyMeasurable : BridgeFamilyMeasurableStatement := by
  constructor
  · intro N L a _ s
    change Measurable (fun c : Configuration N L × Configuration N L =>
      torusBridge N L s (representative N L c.1) (representative N L c.2))
    have hp : Measurable (fun c : Configuration N L × Configuration N L =>
        (representative N L c.1, representative N L c.2)) :=
      ((SFLean.Full.W.PATH012.measurable_representative N L).comp measurable_fst).prodMk
        ((SFLean.Full.W.PATH012.measurable_representative N L).comp measurable_snd)
    have ht : Measurable (fun c : Start N × Start N => torusBridge N L s c.1 c.2) :=
      SFLean.Full.W.PATH025.measurable_torusBridge
        SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds N L s
    exact Measurable.comp (f := fun c : Configuration N L × Configuration N L =>
      (representative N L c.1, representative N L c.2))
      (g := fun c : Start N × Start N => torusBridge N L s c.1 c.2) ht hp
  · intro N L a Ω x₀ _ s
    change Measurable (fun c : Start N × Start N => euclideanBridge N s c.1 c.2)
    exact SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds N s

theorem binaryCatMeasurable : BinaryCatMeasurableStatement := by
  constructor
  · intro N L a _ s t
    exact measurable_binaryCat (torusGas N L a) s t
  · intro N L a Ω x₀ _ s t
    exact measurable_binaryCat (containerGas N L a Ω x₀) s t

theorem containerAllowed_relabel (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (π : Equiv.Perm (Fin N)) (Y : Start N) :
    (fun i => Y (π i)) ∈ containerAllowed N L a Ω ↔ Y ∈ containerAllowed N L a Ω := by
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · intro i
      simpa only [π.apply_symm_apply] using h₁ (π.symm i)
    · intro i j hij
      simpa only [π.apply_symm_apply] using
        h₂ (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i => h₁ (π i), fun i j hij => h₂ (π i) (π j) (π.injective.ne hij)⟩

theorem allowed_relabel (N : ℕ) (L : Length) (a : ℝ)
    (π : Equiv.Perm (Fin N)) (Y : Configuration N L) :
    (fun i => Y (π i)) ∈ allowed N L a ↔ Y ∈ allowed N L a := by
  constructor
  · intro h i j hij
    simpa only [π.apply_symm_apply] using
      h (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  · intro h i j hij
    exact h (π i) (π j) (π.injective.ne hij)

theorem euclideanBridge_endpoints (N : ℕ) (s : Duration) (Y Z : Start N) :
    ∀ᵐ x ∂euclideanBridge N s Y Z, x zeroTime = Y ∧ x oneTime = Z := by
  exact Measure.ae_smul_measure (OAIBridge.euclidean_endpoint N s Y Z).2 _

theorem torusBridge_endpoints (N : ℕ) (L : Length) (s : Duration) (Y Z : Start N) :
    ∀ᵐ x ∂torusBridge N L s Y Z,
      x zeroTime = projectConfiguration N L Y ∧ x oneTime = projectConfiguration N L Z := by
  unfold torusBridge
  apply (Measure.ae_sum_iff).2
  intro k
  apply (ae_map_iff (SFLean.Full.W.PATH012.continuous_projectedPath N L).measurable.aemeasurable ?_).2
  · filter_upwards [euclideanBridge_endpoints N s Y (liftedEndpoint N L Z k)] with x hx
    change projectConfiguration N L (x zeroTime) = projectConfiguration N L Y ∧
      projectConfiguration N L (x oneTime) = projectConfiguration N L Z
    rw [hx.1, hx.2, SFLean.Full.W.PATH012.project_liftedEndpoint]
    exact ⟨rfl, rfl⟩
  · exact (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)

theorem physical_bridge_finite : Physical fun _ _ _ _ G =>
    ∀ (s : Duration) Y Z, IsFiniteMeasure (G.bridge s Y Z) := by
  constructor
  · intro N L a _ s Y Z
    exact torusBridge_finite N L s (representative N L Y) (representative N L Z)
  · intro N L a Ω x₀ _ s Y Z
    exact SFLean.Full.W.PATH012.euclideanBridge_finite N s Y Z

theorem physical_bridge_endpoints : Physical fun _ _ _ _ G =>
    ∀ (s : Duration) Y Z, ∀ᵐ x ∂G.bridge s Y Z, x zeroTime = Y ∧ x oneTime = Z := by
  constructor
  · intro N L a _ s Y Z
    change ∀ᵐ x ∂torusBridge N L s (representative N L Y) (representative N L Z),
      x zeroTime = Y ∧ x oneTime = Z
    simpa only [SFLean.Full.W.PATH012.project_representative] using
      torusBridge_endpoints N L s (representative N L Y) (representative N L Z)
  · intro N L a Ω x₀ _ s Y Z
    exact euclideanBridge_endpoints N s Y Z

theorem ae_bind_of_forall {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (f : A → Measure B) (hf : Measurable f) (P : B → Prop)
    (hP : MeasurableSet {b | P b}) (h : ∀ a, ∀ᵐ b ∂f a, P b) :
    ∀ᵐ b ∂μ.bind f, P b := by
  apply ae_iff.2
  rw [Measure.bind_apply (show MeasurableSet {b | ¬ P b} from hP.compl) hf.aemeasurable]
  have hz : (fun a => f a {b | ¬ P b}) = fun _ => 0 := funext (fun a => ae_iff.1 (h a))
  rw [hz, lintegral_zero]

theorem killing_from_bridge_endpoints {N : ℕ} {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [T2Space X] [BorelSpace X] [RegularSpace X] [SecondCountableTopology X]
    (G : Gas N X)
    (hm : ∀ s, Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2))
    (hf : ∀ s Y Z, IsFiniteMeasure (G.bridge s Y Z))
    (he : ∀ s Y Z, ∀ᵐ x ∂G.bridge s Y Z, x zeroTime = Y ∧ x oneTime = Z)
    (hS : ∀ x, x ∈ G.survival ↔ ∀ u, x u ∈ G.configurations)
    (hD : ∀ (π : Equiv.Perm (Fin N)) Y,
      (fun i => Y (π i)) ∈ G.configurations ↔ Y ∈ G.configurations)
    (s t : Duration) (Y Z : Config N X) :
    ∀ᵐ p ∂G.spatial.bind (fun U => (G.bridge s Y U).prod (G.bridge t U Z)),
      (binaryCat G s t (identityCode N,p.1) (identityCode N,p.2)).2 ∈ G.survival ↔
        p.1 ∈ G.survival ∧ p.2 ∈ G.survival := by
  let F : Config N X → Measure (SlabPath N X × SlabPath N X) := fun U =>
    (G.bridge s Y U).prod (G.bridge t U Z)
  have hF : Measurable F := SFLean.Full.W.PATH012.measurable_family_prod
    (hm s).of_uncurry_left (hm t).of_uncurry_right (hf s Y) (fun U => hf t U Z)
  have hc : MeasurableSet {p : SlabPath N X × SlabPath N X |
      compatiblePair (identityCode N,p.1) (identityCode N,p.2)} := by
    change MeasurableSet {p : SlabPath N X × SlabPath N X | p.1 oneTime = p.2 zeroTime}
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hcomp := ae_bind_of_forall G.spatial F hF _ hc (fun U => by
    letI := hf t U Z
    apply (Measure.ae_prod_iff_ae_ae hc).2
    filter_upwards [he s Y U] with x hx
    filter_upwards [he t U Z] with y hy
    change x oneTime = y zeroTime
    exact hx.2.trans hy.1.symm)
  filter_upwards [hcomp] with p hp
  simp only [hS]
  exact binaryCat_survival_iff G G.configurations hD s t _ _ hp

theorem killingConcatenation : KillingConcatenationStatement := by
  constructor
  · intro N L a h s t Y Z _ _
    exact killing_from_bridge_endpoints (torusGas N L a)
      (bridgeFamilyMeasurable.1 N L a h) (physical_bridge_finite.1 N L a h)
      (physical_bridge_endpoints.1 N L a h) (fun _ => Iff.rfl)
      (allowed_relabel N L a) s t Y Z
  · intro N L a Ω x₀ h s t Y Z _ _
    exact killing_from_bridge_endpoints (containerGas N L a Ω x₀)
      (bridgeFamilyMeasurable.2 N L a Ω x₀ h) (physical_bridge_finite.2 N L a Ω x₀ h)
      (physical_bridge_endpoints.2 N L a Ω x₀ h) (fun _ => Iff.rfl)
      (containerAllowed_relabel N L a Ω) s t Y Z

end SFLean.Full.W.SLW042
