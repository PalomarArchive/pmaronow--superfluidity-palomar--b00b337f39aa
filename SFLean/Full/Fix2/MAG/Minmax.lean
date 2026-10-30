module

public import SFLean.Full.Fix2.MAG.Closure
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-! Min--max transport uses the actual scalar norm and finite-dimensional trial spaces. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Fix2.MAG
open SFLean.Full.Defs SFLean.Full.Magnetic

def jetLinearMap {H K ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (E : H →L[ℂ] K) : Operators.FormJet H ι →ₗ[ℂ] Operators.FormJet K ι where
  toFun := mapJet E
  map_add' u v := by
    apply PiLp.ext
    intro d
    cases d <;> exact E.map_add _ _
  map_smul' c u := by
    apply PiLp.ext
    intro d
    cases d <;> exact E.map_smul c _

theorem minmax_le_of_map {J K H H' : Type*}
    [NormedAddCommGroup J] [NormedSpace ℂ J]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup H] [NormedAddCommGroup H']
    (T : J →ₗ[ℂ] K) (D : Set J) (D' : Set K) (s : J → H) (s' : K → H')
    (q : J → ℝ) (q' : K → ℝ)
    (hinj : Set.InjOn T D) (hmap : T '' D ⊆ D')
    (hnorm : ∀ u ∈ D, ‖s' (T u)‖ = ‖s u‖)
    (hq : ∀ u ∈ D, q' (T u) = q u) (k : ℕ) :
    Operators.minmax s' D' q' k ≤ Operators.minmax s D q k := by
  unfold Operators.minmax
  apply sInf_le_sInf
  rintro r ⟨E, hfd, hdim, hE, rfl⟩
  let : FiniteDimensional ℂ E := hfd
  have hTE : Function.Injective (T.comp E.subtype) := by
    intro u v huv
    apply Subtype.ext
    exact hinj (hE u.property) (hE v.property) huv
  have hdim' : Module.finrank ℂ (E.map T) = k + 1 := by
    have hrank := LinearMap.finrank_range_of_inj hTE
    rw [LinearMap.range_comp, Submodule.range_subtype] at hrank
    exact hrank.trans hdim
  refine ⟨E.map T, inferInstance, hdim', ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact hmap ⟨u, hE hu, rfl⟩
  · unfold Operators.levelSup
    congr 1
    ext z
    constructor
    · rintro ⟨u, hu, hn, rfl⟩
      exact ⟨T u, ⟨u, hu, rfl⟩, (hnorm u (hE hu)).trans hn,
        by rw [hq u (hE hu)]⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, hn, rfl⟩
      exact ⟨u, hu, (hnorm u (hE hu)).symm.trans hn,
        by rw [hq u (hE hu)]⟩

theorem containerMinmaxV2 : N19ContainerMinmaxStatementV2 := by
  intro htest hclosure hpair hcell hlaw hR0 hang hcomplete
    g hg M offset center field mode b R p hp he
  obtain ⟨E, F, hEF, htestEF⟩ :=
    htest hcell hlaw hR0 g hg M offset center field mode b R hp he
  have hdomain := hclosure g hg M offset center field mode b R hp he E F hEF htestEF
  let T := jetLinearMap (ι := Paths.Direction g.N) E
  let S := jetLinearMap (ι := Paths.Direction g.N) F
  let D := gasDomain g
  let D' := symFormDomain p
  let q : Operators.ContainerJet g.N → ℝ :=
    fun u => if mode then rotatingVectorEnergy center field u else containerMagneticEnergy center field u
  let q' : Jet p → ℝ := fun u => (magneticPair p u u).re
  have hleftTests : Set.EqOn (fun u => S (T u)) id
      (Operators.containerSmoothJets g.N (container g) g.exclusion) := by
    intro u hu
    obtain ⟨hs, hd⟩ := smoothJet_supported u hu
    apply PiLp.ext
    intro d
    cases d with
    | none => exact (hEF.1 (Operators.scalar u) hs).2
    | some d => exact (hEF.1 (Operators.gradient u d) (hd d)).2
  have hleft : ∀ u ∈ D, S (T u) = u :=
    hleftTests.closure ((continuous_mapJet F).comp (continuous_mapJet E)) continuous_id
  have hnormTests : Set.EqOn (fun u => ‖Operators.scalar (T u)‖)
      (fun u => ‖Operators.scalar u‖)
      (Operators.containerSmoothJets g.N (container g) g.exclusion) := by
    intro u hu
    exact (hEF.1 (Operators.scalar u) (smoothJet_supported u hu).1).1
  have hcscalar : Continuous (Operators.scalar (H := Operators.ContainerL2 g.N)
      (ι := Paths.Direction g.N)) := by
    unfold Operators.scalar
    fun_prop
  have hctscalar : Continuous (fun u : Operators.ContainerJet g.N => Operators.scalar (T u)) := by
    change Continuous (fun u : Operators.ContainerJet g.N => E (Operators.scalar u))
    exact E.continuous.comp hcscalar
  have hnorm : ∀ u ∈ D, ‖Operators.scalar (T u)‖ = ‖Operators.scalar u‖ :=
    hnormTests.closure hctscalar.norm hcscalar.norm
  have hmap : T '' D = D' := hdomain
  have henergy : ∀ u ∈ D, q' (T u) = q u :=
    hpair hang hcomplete g hg M offset center field mode b R hp he E F hEF hdomain
  have hinj : Set.InjOn T D := by
    intro u hu v hv huv
    rw [← hleft u hu, ← hleft v hv, huv]
  have hSmap : S '' D' ⊆ D := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hmap.symm ▸ hv
    rwa [hleft u hu]
  have hinjS : Set.InjOn S D' := by
    intro v hv w hw hvw
    obtain ⟨u, hu, rfl⟩ := hmap.symm ▸ hv
    obtain ⟨u', hu', rfl⟩ := hmap.symm ▸ hw
    rw [hleft u hu, hleft u' hu'] at hvw
    rw [hvw]
  have hnormS : ∀ v ∈ D', ‖Operators.scalar (S v)‖ = ‖Operators.scalar v‖ := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hmap.symm ▸ hv
    rw [hleft u hu]
    exact (hnorm u hu).symm
  have henergyS : ∀ v ∈ D', q (S v) = q' v := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hmap.symm ▸ hv
    rw [hleft u hu, henergy u hu]
  have hlevels (k : ℕ) : Operators.minmax Operators.scalar D' q' k =
      Operators.minmax Operators.scalar D q k :=
    le_antisymm (minmax_le_of_map T D D' Operators.scalar Operators.scalar q q'
      hinj hmap.subset hnorm henergy k)
      (minmax_le_of_map S D' D Operators.scalar Operators.scalar q' q
        hinjS hSmap hnormS henergyS k)
  have hheat : symHeatSum p (beta g).val =
      Operators.heatSum Operators.scalar D q (beta g).val := by
    unfold symHeatSum Operators.heatSum
    apply tsum_congr
    intro k
    rw [hlevels k]
  refine hheat.trans ?_
  cases mode <;> rfl

end SFLean.Full.Fix2.MAG
