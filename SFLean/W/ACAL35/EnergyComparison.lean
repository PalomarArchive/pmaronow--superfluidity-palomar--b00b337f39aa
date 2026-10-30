module

public import SFLean.Full.Contrib.ACAL35.Geometry
public import SFLean.W.ACAL.Assemblies
public import SFLean.W.THX005.GibbsVariation
public import SFLean.W.THW051.TorusOrbital
public import SFLean.W.THW063.Count

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL35
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem variation_of_weakBasis (h : SFLean.Full.Contrib.ACAL.WeakBasisStatement)
    (p : Parameters) (hp : geometryValid p.geometry) : GibbsVariationStatement p := by
  obtain ⟨d, hd, _⟩ := SFLean.Full.W.ACAL.basis_of_leaves h
    SFLean.Full.W.ACAL.MinmaxIdentificationStatement_holds p hp
  exact SFLean.Full.W.THX005.gibbsVariation_of_minmax p d hd

theorem upper_increment_sum (p : Parameters) (C : ℝ)
    (h : UpperIncrementStatement p C) (n : ℕ) (hn : n ≤ 2*p.N) :
    ∀ i, i ≤ n → freeEnergy p n (fun _ => 0) - freeEnergy p i (fun _ => 0) ≤
      C*p.alpha*((n-i : ℕ) : ℝ) := by
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    simp
  | succ n ih =>
    intro i hi
    by_cases he : i = n+1
    · subst i
      simp
    · have hin : i ≤ n := by omega
      have hh := ih (by omega) i hin
      have hs := h (n+1) (by omega) hn (fun _ => 0) zeroField_bounded
      have hd : n+1-i = (n-i)+1 := by omega
      rw [hd, Nat.cast_add, Nat.cast_one]
      simp only [Nat.add_sub_cancel] at hs
      nlinarith

theorem outside_filling_bound (p : Parameters) (A : Finset Site)
    (k j : ℕ) (c Cinc : ℝ) (ψ : Jet p.geometry k) (ρ : State p.geometry (p.N-j))
    (he : EnergyTargetStatement p c Cinc) (hv : GibbsVariationStatement p)
    (hisometry : FillingIsometryStatement p A k ψ)
    (hψ : ψ ∈ formDomain p.geometry (radius p) k univ true) (hnψ : ‖ψ.1‖ = 1)
    (hsψ : ∀ᵐ X ∂configLaw p.geometry k,
      ψ.1 X ≠ 0 → ∀ i, X i ∈ centralRegion p.geometry A (1/8))
    (hr : radius p < 1/8) (hk : k ≤ p.N) (hj : j ≤ p.N)
    (hρ : stateValid (radius p) univ ρ) (hK : finiteKinetic ρ) (hS : finiteEntropy ρ)
    (hsρ : ∀ᵐ X ∂positionLaw ρ, ∀ i, X i ∉ centralRegion p.geometry A (1/4)) :
    freeEnergy p p.N (fun _ => 0) + c*p.alpha*(k : ℝ) -
      Cinc*p.alpha*(j : ℝ) - kinetic ψ ≤ functional p (fun _ => 0) ρ := by
  obtain ⟨τ, hτ, hKτ, hSτ, hSsame, hKsame⟩ :=
    hisometry hψ hnψ hsψ hr (p.N-j) ρ hρ hK hS hsρ
  have hvar := hv (p.N-j+k) (fun _ => 0) zeroField_bounded
    ((he.1 _ (by omega)).2 _ zeroField_bounded) τ hτ hKτ hSτ (by
      have hz : particleSum (j:=p.N-j+k) (fun _ => 0) = (fun _ => (0 : ℝ)) := by
        funext X
        simp [particleSum]
      rw [hz]
      exact integrable_zero _ _ _)
  have hinc := upper_increment_sum p Cinc he.2.2.2.2 (p.N+k) (by omega)
    (p.N-j+k) (by omega)
  have hdiff : p.N+k-(p.N-j+k) = j := by omega
  rw [hdiff] at hinc
  have hadd := he.2.2.2.1 k hk
  rw [functional_zero, hKsame, hSsame] at hvar
  rw [functional_zero]
  linarith

theorem zeroMode_le_one (g : Geometry) (hsize : 1 ≤ size g) : zeroMode g ≤ 1 := by
  cases g with
  | torus L =>
    change (size (.torus L))⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ hsize
  | container U => norm_num [zeroMode]

theorem central_inside_bound (p : Parameters) (hp : parametersValid p) (hT : p.T ≤ 1)
    (C : ℝ) (hC : 0 < C) (hentropy : KineticEntropyStatement 1 C)
    (A : Finset Site) (hA : A.Nonempty)
    (hsize : (A.card : ℝ) ≤ size p.geometry)
    (hO : IsOpen (centralRegion p.geometry A (1/2)))
    (hvol : regionSize p.geometry (centralRegion p.geometry A (1/2)) ≤ (A.card : ℝ))
    {j : ℕ} (ρ : State p.geometry j)
    (hρ : stateValid (radius p) (centralRegion p.geometry A (1/2)) ρ)
    (hK : finiteKinetic ρ) :
    -p.T*(j : ℝ)-2*C*(A.card : ℝ) ≤ functional p (fun _ => 0) ρ := by
  have hfin := SFLean.Full.W.THW051.geometry_measure_of_valid p.geometry hp.1
  have hf : pointLaw p.geometry (physicalRegion p.geometry ∩
      centralRegion p.geometry A (1/2)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin.1 (measure_mono inter_subset_left)
  have he := (hentropy zero_lt_one p.geometry hp.1 (radius p) j
    (centralRegion p.geometry A (1/2)) ρ hO hf hρ hK p.T hp.2.2.2.1).2
  have hcard : 1 ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hz := zeroMode_le_one p.geometry (hcard.trans hsize)
  have hrpow : Real.rpow p.T (3/2 : ℝ) ≤ 1 := by
    exact Real.rpow_le_one hp.2.2.2.1.le hT (by norm_num)
  have hv0 : 0 ≤ regionSize p.geometry (centralRegion p.geometry A (1/2)) :=
    ENNReal.toReal_nonneg
  have hz0 : 0 ≤ zeroMode p.geometry := by
    cases p.geometry with
    | torus L => exact inv_nonneg.mpr (pow_nonneg L.property.le _)
    | container U => exact le_rfl
  have hpower0 : 0 ≤ zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ) :=
    add_nonneg hz0 (Real.rpow_nonneg hp.2.2.2.1.le _)
  have hgeom : regionSize p.geometry (centralRegion p.geometry A (1/2)) *
      (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) ≤ 2*(A.card : ℝ) := by
    calc
      _ ≤ regionSize p.geometry (centralRegion p.geometry A (1/2))*2 :=
        mul_le_mul_of_nonneg_left (by linarith) hv0
      _ ≤ _ := by nlinarith
  have hgeom0 : 0 ≤ regionSize p.geometry (centralRegion p.geometry A (1/2)) *
      (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) := mul_nonneg hv0 hpower0
  have htemp : p.T * (regionSize p.geometry (centralRegion p.geometry A (1/2)) *
      (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ))) ≤
      regionSize p.geometry (centralRegion p.geometry A (1/2)) *
        (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hT hgeom0
  have hpaid := mul_le_mul_of_nonneg_left (htemp.trans hgeom) hC.le
  rw [functional_zero]
  simp only [one_mul] at he
  nlinarith

end SFLean.Full.W.ACAL35
