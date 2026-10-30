module

public import SFLean.Full.Contrib.DEDUP16.SliceStatements
public import SFLean.W.RESID11.Slices
public import SFLean.W.AFD27.Permutation

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID224

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16 SFLean.Full.W.THW008

theorem coordinateSlice_congr {g : Geometry} {J K a b : ℕ}
    (F : Config a × Config b → Config J) (G : Config a × Config b → Config K)
    (u : Scalar g J) (v : Scalar g K) (Z : Config b)
    (h : (fun X => u (F (X,Z))) =ᵐ[configLaw g a] fun X => v (G (X,Z))) :
    coordinateSlice F u Z = coordinateSlice G v Z := by
  unfold coordinateSlice sliceL2
  by_cases hu : MemLp (fun X => u (F (X,Z))) 2 (configLaw g a)
  · have hv := (memLp_congr_ae h).mp hu
    rw [dite_eq_left hu, dite_eq_left hv]
    exact Lp.ext (hu.coeFn_toLp.trans (h.trans hv.coeFn_toLp.symm))
  · have hv : ¬MemLp (fun X => v (G (X,Z))) 2 (configLaw g a) :=
      fun hv => hu ((memLp_congr_ae h).mpr hv)
    rw [dite_eq_right hu, dite_eq_right hv]

theorem coordinateSlice_coe_ae {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (u : Scalar g J) :
    ∀ᵐ Z ∂configLaw g b, ∀ᵐ X ∂configLaw g a,
      coordinateSlice F u Z X = u (F (X,Z)) := by
  let := configLaw_sigmaFinite g a
  let := configLaw_sigmaFinite g b
  filter_upwards [sliceL2_memLp_ae (configLaw g a) (configLaw g b)
    ((Lp.stronglyMeasurable u).comp_measurable hF.measurable)
    ((Lp.memLp u).comp_measurePreserving hF)] with Z hZ
  exact sliceL2_coe _ hZ

theorem coordinateJetSlice_coe_ae {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) (u : Jet g J) :
    ∀ᵐ Z ∂configLaw g b,
      (∀ᵐ X ∂configLaw g a, (coordinateJetSlice F ι u Z).1 X = u.1 (F (X,Z))) ∧
      ∀ p : Direction a, ∀ᵐ X ∂configLaw g a,
        (coordinateJetSlice F ι u Z).2 p X = u.2 (ι p.1,p.2) (F (X,Z)) := by
  exact (coordinateSlice_coe_ae hF u.1).and
    (ae_all_iff.mpr (fun p => coordinateSlice_coe_ae hF (u.2 (ι p.1,p.2))))

theorem rightSlice_eq {g : Geometry} {r : ℝ} {i k : ℕ} {u : Jet g (i+k)}
    (hu : u ∈ formDomain g r (i+k) univ true) :
    ∀ᵐ Z ∂configLaw g k,
      coordinateJetSlice
        (fun P : Config i × Config k =>
          Fin.append P.2 P.1 ∘ Fin.cast (Nat.add_comm k i).symm)
        (fun q => Fin.cast (Nat.add_comm k i) (Fin.natAdd k q)) u Z =
        jetSlice g i k u Z := by
  let := configLaw_sigmaFinite g i
  let := configLaw_sigmaFinite g k
  let π := RESID11.blockSwap i k
  have hπ := AFD27.formDomain_permuteJet hu π
  have hscalar := AFD27.permuteScalar_coe g π u.1
  have hder (p : Direction i) := AFD27.permuteScalar_coe g π
    (u.2 (π.symm (Fin.castAdd k p.1),p.2))
  have hindex (q : Fin i) : π.symm (Fin.castAdd k q) =
      Fin.cast (Nat.add_comm k i) (Fin.natAdd k q) := by
    apply π.injective
    simp [π, RESID11.blockSwap, Equiv.trans_apply]
  have hscalar' : ∀ᵐ Z ∂configLaw g k, ∀ᵐ X ∂configLaw g i,
      u.1 (Fin.append Z X ∘ Fin.cast (Nat.add_comm k i).symm) = u.1 (Fin.append X Z) := by
    have he : AFD27.permuteScalar g π u.1 = u.1 := congrArg Prod.fst hπ
    rw [he] at hscalar
    have hp := (append_measurePreserving g i k).quasiMeasurePreserving.ae hscalar.symm
    have hh := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := configLaw g k)
        (ν := configLaw g i)).quasiMeasurePreserving.ae hp)
    simpa only [Prod.swap_prod_mk, π, RESID11.append_blockSwap] using hh
  have hder' (p : Direction i) :
      ∀ᵐ Z ∂configLaw g k, ∀ᵐ X ∂configLaw g i,
        u.2 (Fin.cast (Nat.add_comm k i) (Fin.natAdd k p.1),p.2)
          (Fin.append Z X ∘ Fin.cast (Nat.add_comm k i).symm) =
            u.2 (Fin.castAdd k p.1,p.2) (Fin.append X Z) := by
    have he : AFD27.permuteScalar g π
        (u.2 (π.symm (Fin.castAdd k p.1),p.2)) =
          u.2 (Fin.castAdd k p.1,p.2) :=
      congrArg (fun v : Jet g (i+k) => v.2 (Fin.castAdd k p.1,p.2)) hπ
    have hp := hder p
    rw [he] at hp
    have hh := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := configLaw g k)
        (ν := configLaw g i)).quasiMeasurePreserving.ae
          ((append_measurePreserving g i k).quasiMeasurePreserving.ae hp.symm))
    simp only [Prod.swap_prod_mk, hindex] at hh
    simpa only [π, RESID11.append_blockSwap] using hh
  filter_upwards [hscalar', ae_all_iff.mpr hder'] with Z hs hd
  apply Prod.ext
  · exact coordinateSlice_congr (g := g)
      (fun P : Config i × Config k =>
        Fin.append P.2 P.1 ∘ Fin.cast (Nat.add_comm k i).symm)
      (fun P : Config i × Config k => Fin.append P.1 P.2) u.1 u.1 Z hs
  · funext p
    exact coordinateSlice_congr (g := g)
      (fun P : Config i × Config k =>
        Fin.append P.2 P.1 ∘ Fin.cast (Nat.add_comm k i).symm)
      (fun P : Config i × Config k => Fin.append P.1 P.2)
      (u.2 (Fin.cast (Nat.add_comm k i) (Fin.natAdd k p.1),p.2))
      (u.2 (Fin.castAdd k p.1,p.2)) Z (hd p)

theorem rightSlice_mem_formDomain {g : Geometry} {r : ℝ} {J a b : ℕ}
    (h : a+b = J) {u : Jet g J} (hu : u ∈ formDomain g r J univ true) :
    ∀ᵐ Z ∂configLaw g a,
      coordinateJetSlice
        (fun P : Config b × Config a => Fin.append P.2 P.1 ∘ Fin.cast h.symm)
        (fun q => Fin.cast h (Fin.natAdd a q)) u Z ∈
          formDomain g r b univ true := by
  have he : b+a = J := (Nat.add_comm b a).trans h
  cases he
  filter_upwards [rightSlice_eq (i := b) (k := a) hu,
    jetSlice_mem_formDomain_ae (i := b) (k := a) hu] with Z he hd
  rwa [he]

theorem outside_uncolored_mem_formDomain {g : Geometry} {r : ℝ} {J : ℕ}
    (j : Fin (J+1)) {u : Jet g J} (hu : u ∈ formDomain g r J univ true) :
    ∀ᵐ Z ∂configLaw g j.val,
      coordinateJetSlice (outsideCoordinates j) (outsideIndex j) u Z ∈
        formDomain g r (J-j.val) univ true := by
  have hidx : (fun q => Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))
      (Fin.natAdd j.val q)) = outsideIndex j := by
    funext q
    apply Fin.ext
    rfl
  change ∀ᵐ Z ∂configLaw g j.val,
    coordinateJetSlice
      (fun P : Config (J-j.val) × Config j.val =>
        Fin.append P.2 P.1 ∘ Fin.cast (Nat.add_sub_of_le
          (Nat.le_of_lt_succ j.isLt)).symm) (outsideIndex j) u Z ∈ _
  simpa only [hidx] using
    rightSlice_mem_formDomain (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) hu

end SFLean.Full.W.RESID224
