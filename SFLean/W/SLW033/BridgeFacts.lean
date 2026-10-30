module

public import SFLean.Full.Slabs.LawNodes
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH024.Geometry
public import SFLean.W.PATH009.GaussianLattice

@[expose] public section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW033
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge torusBridge

theorem normalizedEuclidean_probability (N : ℕ) (β : Duration) (Y Z : Start N) :
    IsProbabilityMeasure (normalizedEuclideanBridge N β Y Z) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by
    unfold independentNoise
    infer_instance
  unfold normalizedEuclideanBridge
  infer_instance

theorem euclideanBridge_mass (N : ℕ) (β : Duration) (Y Z : Start N) :
    euclideanBridge N β Y Z univ = endpointWeight N β Y Z := by
  let := normalizedEuclidean_probability N β Y Z
  simp [euclideanBridge]

theorem tsum_fin_prod {A : Type*} (n : ℕ) (f : Fin n → A → ℝ≥0∞) :
    (∑' k : Fin n → A, ∏ i, f i (k i)) = ∏ i, ∑' a, f i a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => A)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

theorem torusBridge_mass_ne_top (N : ℕ) (L : Length) (β : Duration) (Y Z : Start N) :
    torusBridge N L β Y Z univ ≠ ⊤ := by
  obtain ⟨C, _, hC⟩ := SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds L β
  have hmass : torusBridge N L β Y Z univ =
      ∑' k : Sector N, endpointWeight N β Y (liftedEndpoint N L Z k) := by
    simp only [torusBridge, Measure.sum_apply _ MeasurableSet.univ,
      Measure.map_apply (SFLean.Full.W.PATH024.continuous_projectedPath N L).measurable
        MeasurableSet.univ, preimage_univ, euclideanBridge_mass]
  rw [hmass]
  apply ne_of_lt
  calc
    _ = ∏ i : Fin N, ∑' k : Fin 3 → ℤ,
        ENNReal.ofReal (heatDensity β (Z i - Y i + L.val • integerVector k)) := by
      unfold endpointWeight liftedEndpoint
      simp_rw [add_sub_right_comm]
      exact tsum_fin_prod N (fun i k =>
        ENNReal.ofReal (heatDensity β (Z i - Y i + L.val • integerVector k)))
    _ ≤ ∏ _ : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun i _ => hC _
    _ < ⊤ := by simp

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem rawSlab_measurable (G : Gas N X) (s : Duration)
    (hsurvival : MeasurableSet G.survival)
    (hbridge : Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2)) :
    Measurable (rawSlab G s) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [rawSlab, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hE]
  apply Measurable.const_mul
  apply Measurable.tsum
  intro π
  have htag : Measurable (fun x : SlabPath N X =>
      ((⟨π, π.bijective⟩ : PermCode N), x)) := measurable_const.prodMk measurable_id
  have hperm : Measurable (fun c : Config N X × Config N X =>
      (c.1, fun i => c.2 (π i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (π i)).comp measurable_snd)
  simp only [Measure.map_apply htag hE, Measure.restrict_apply (htag hE)]
  exact (Measure.measurable_coe ((htag hE).inter hsurvival)).comp (hbridge.comp hperm)

theorem rawSlab_mass_ne_top (G : Gas N X) (s : Duration)
    (hbridge : ∀ Y Z, G.bridge s Y Z univ ≠ ⊤) (c : Config N X × Config N X) :
    kernelMass G s c ≠ ⊤ := by
  have hfinite (π : Equiv.Perm (Fin N)) :
      IsFiniteMeasure (G.bridge s c.1 (fun i => c.2 (π i))) :=
    ⟨(hbridge _ _).lt_top⟩
  let := hfinite
  unfold kernelMass rawSlab
  rw [Measure.smul_apply, smul_eq_mul]
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero N)
  · simp only [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_ne_top.mpr (fun π _ => measure_ne_top _ _)

theorem RawSlabMeasurableStatement_holds : SFLean.Full.Slabs.RawSlabMeasurableStatement := by
  constructor
  · intro N L a _
    obtain ⟨hconfig, hsurvival⟩ := SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a
    refine ⟨hconfig.measurableSet, hsurvival.measurableSet, fun s => ?_⟩
    have hb : Measurable (fun c : Config N (Torus L) × Config N (Torus L) =>
        (torusGas N L a).bridge s c.1 c.2) :=
      (SFLean.Full.W.PATH024.measurable_torusBridge
        SFLean.Full.W.PATH024.measurable_euclideanBridge N L s).comp
          (((SFLean.Full.W.PATH024.measurable_representative N L).comp measurable_fst).prodMk
            ((SFLean.Full.W.PATH024.measurable_representative N L).comp measurable_snd))
    have hr := rawSlab_measurable (torusGas N L a) s hsurvival.measurableSet hb
    exact ⟨hr, (Measure.measurable_coe MeasurableSet.univ).comp hr⟩
  · intro N L a Ω x₀ hs
    obtain ⟨hconfig, hsurvival⟩ :=
      SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hs.2.2.1
    have hb := SFLean.Full.W.PATH024.measurable_euclideanBridge N
    refine ⟨hconfig.measurableSet, hsurvival.measurableSet, fun s => ?_⟩
    have hr := rawSlab_measurable (containerGas N L a Ω x₀) s hsurvival.measurableSet (hb s)
    exact ⟨hr, (Measure.measurable_coe MeasurableSet.univ).comp hr⟩

theorem RawSlabFiniteStatement_holds : SFLean.Full.Slabs.RawSlabFiniteStatement := by
  constructor
  · intro N L a _ s c
    exact rawSlab_mass_ne_top (torusGas N L a) s
      (fun Y Z => torusBridge_mass_ne_top N L s _ _) c
  · intro N L a Ω x₀ _ s c
    apply rawSlab_mass_ne_top (containerGas N L a Ω x₀) s _ c
    intro Y Z
    change euclideanBridge N s Y Z univ ≠ ⊤
    rw [euclideanBridge_mass]
    exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

end SFLean.Full.W.SLW033
