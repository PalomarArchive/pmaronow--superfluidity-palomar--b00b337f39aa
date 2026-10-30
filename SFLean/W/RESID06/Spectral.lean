module

public import SFLean.Full.Contrib.RESID06.NativeHeat
public import SFLean.W.ARM03.Basis
public import SFLean.W.ARM04.HeatComparison
public import SFLean.W.THX001.Minmax
public import SFLean.W.AFD08.FieldRows
public import SFLean.W.SDX036.Spectral

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID06
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID06
open SFLean.Full.Thermal.Energy

theorem mem_nativeCarrier (q : SUPT.Job) (J : ℕ) (f : Scalar (energy q).geometry J) :
    f ∈ nativeCarrier q J ↔
      f ∈ scalarCarrier (energy q).geometry (radius (energy q)) J true :=
  THW018.mem_carrierSubmodule _ _ _ _ f

theorem scalar_mem_nativeCarrier (q : SUPT.Job) (J : ℕ)
    (u : Jet (energy q).geometry J)
    (hu : u ∈ formDomain (energy q).geometry (radius (energy q)) J univ true) :
    u.1 ∈ nativeCarrier q J :=
  (mem_nativeCarrier q J u.1).mpr (subset_closure ⟨u, hu, rfl⟩)

theorem weakEigenvector_inner_eq_zero {g : Geometry} {r : ℝ} {J : ℕ}
    {W : Point → ℝ} {a e : ℝ} {v u : Jet g J}
    (hv : weakEigenvector g r J W a v) (hu : weakEigenvector g r J W e u)
    (hae : a ≠ e) : inner ℂ v.1 u.1 = 0 := by
  have h := hu.2 v hv.1
  have h' := hv.2 u hu.1
  rw [THX001.formPair_star, h', star_mul, Complex.star_def,
    Complex.conj_ofReal, ← inner_conj_symm] at h
  simp only [starRingEnd_self_apply] at h
  have hz : ((a : ℂ) - (e : ℂ)) * inner ℂ v.1 u.1 = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hae))

theorem eigenvalues_heat_summable
    (q : SUPT.Job) (J : ℕ) (hJ : 0 < J)
    (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W)
    (a : ℕ → ℝ) (v : ℕ → Jet (energy q).geometry J)
    (ha : Monotone a) (hv : Orthonormal ℂ (fun k => (v k).1))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1)) :
      Set (Scalar (energy q).geometry J)) =
        scalarCarrier (energy q).geometry (radius (energy q)) J true)
    (he : ∀ k, weakEigenvector (energy q).geometry (radius (energy q)) J
      (fieldOnCell W) (a k) (v k)) (t : ℝ) (ht : 0 < t) :
    Summable (fun k => Real.exp (-t * a k)) := by
  have hfield := AFD08.fieldOnCell_bounded q W hW
  have hlevel (k : ℕ) :
      spectralLevel (energy q).geometry (radius (energy q)) J (fieldOnCell W) k =
        (a k : EReal) :=
    le_antisymm (THW005.minmax_upper_of_ordered_weak_eigenvectors hfield hv he ha k)
      (THX001.minmax_lower_of_ordered_weak_eigenvectors hfield hv hc ha he k)
  let p : Parameters := { energy q with T := t⁻¹ }
  have hbound := ARM04.torus_heat_comparison p (SUPT.length q) rfl (inv_pos.mpr ht)
    J (fieldOnCell W) 1 hfield (fun x => (hW.2.1 (WithLp.toLp 2 x)).2) zero_le_one
  have hfinite : partition p J (fieldOnCell W) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hs : (∑' k, ENNReal.ofReal (Real.exp (-t * a k))) ≠ ⊤ := by
    convert hfinite using 1
    simp only [partition, Nat.ne_of_gt hJ, ite_false]
    change _ = ∑' k, heatWeight t⁻¹
      (spectralLevel (energy q).geometry (radius (energy q)) J (fieldOnCell W) k)
    apply tsum_congr
    intro k
    simp [hlevel k, heatWeight, div_eq_mul_inv, mul_comm]
  simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using ENNReal.summable_toReal hs

theorem native_eigenbasis_exists (q : SUPT.Job) (hp : parametersValid (energy q))
    (J : ℕ) (hJ : 0 < J)
    (hn : nonzeroSector (energy q).geometry (radius (energy q)) J)
    (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) :
    letI : IsClosed (nativeCarrier q J : Set (Scalar (energy q).geometry J)) :=
      Submodule.isClosed_topologicalClosure _
    letI : CompleteSpace (nativeCarrier q J) := inferInstance
    ∃ K : Thermal.Sandwich.Hamiltonian (nativeCarrier q J) ℕ,
      Thermal.Sandwich.HeatRegular K ∧ NativeEigenbasis q J W K := by
  let : IsClosed (nativeCarrier q J : Set (Scalar (energy q).geometry J)) :=
    Submodule.isClosed_topologicalClosure _
  let : CompleteSpace (nativeCarrier q J) := inferInstance
  have hbase : ∃ e : SpectralWitness (energy q).geometry,
      WeakEigenbasisStatement (energy q) e :=
    ARM03.TorusWeakBasisStatement_holds q hp hp.1
  obtain ⟨e, he⟩ := hbase
  obtain ⟨ha, _, hv, hc, he⟩ := he J hJ hn (fieldOnCell W)
    (AFD08.fieldOnCell_bounded q W hW)
  let v (k : ℕ) : nativeCarrier q J :=
    ⟨(e.vector J (fieldOnCell W) k).1,
      scalar_mem_nativeCarrier q J _ (he k).1⟩
  have hv' : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite] at hv ⊢
    exact hv
  have horth : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' := (Submodule.mem_orthogonal' _ _).mp hx
    have hz (k : ℕ) : inner ℂ x.val (e.vector J (fieldOnCell W) k).1 = 0 :=
      hx' (v k) (Submodule.subset_span ⟨k, rfl⟩)
    have hker :
        closure (Submodule.span ℂ (range (fun k => (e.vector J (fieldOnCell W) k).1)) :
          Set (Scalar (energy q).geometry J)) ⊆
        (innerSL ℂ x.val).ker := by
      apply closure_minimal _ (innerSL ℂ x.val).isClosed_ker
      exact Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hz k)
    have hxx : inner ℂ x.val x.val = 0 :=
      hker (hc.symm ▸ (mem_nativeCarrier q J x.val).mp x.property)
    exact Subtype.ext (inner_self_eq_zero.mp hxx)
  let b : HilbertBasis ℕ ℂ (nativeCarrier q J) :=
    HilbertBasis.mkOfOrthogonalEqBot hv' horth
  have hb (k : ℕ) : b k = v k :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv' horth) k
  let K : Thermal.Sandwich.Hamiltonian (nativeCarrier q J) ℕ :=
    ⟨b, e.value J (fieldOnCell W)⟩
  refine ⟨K, ⟨⟨e.value J (fieldOnCell W) 0, fun k => ha (Nat.zero_le k)⟩, ?_⟩, ?_⟩
  · exact eigenvalues_heat_summable q J hJ W hW _ _ ha hv hc he
  · intro k
    exact ⟨e.vector J (fieldOnCell W) k, he k,
      (congrArg Subtype.val (hb k)).symm⟩

end SFLean.Full.W.RESID06
