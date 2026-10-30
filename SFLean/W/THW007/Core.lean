module

public import SFLean.Full.Thermal.Energy.AnalyticLeaves
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW007

open SFLean.Full.Thermal.Energy

theorem derivative_zero (j : ℕ) (p : Direction j) :
    derivative j (0 : Config j → ℂ) p = 0 := by
  funext X
  simp [SFLean.Full.Thermal.Energy.derivative]

theorem derivative_add {j : ℕ} {f h : Config j → ℂ}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (p : Direction j) :
    derivative j (f + h) p = derivative j f p + derivative j h p := by
  funext X
  simp only [derivative, fderiv_add (hf X) (hh X), ContinuousLinearMap.add_apply,
    Pi.add_apply]

theorem derivative_smul {j : ℕ} {f : Config j → ℂ}
    (hf : Differentiable ℝ f) (c : ℂ) (p : Direction j) :
    derivative j (c • f) p = c • derivative j f p := by
  funext X
  simp only [derivative, fderiv_const_smul (hf X), ContinuousLinearMap.smul_apply,
    Pi.smul_apply]

def coreSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool) :
    Submodule ℂ (Jet g j) where
  carrier := smoothCore g r j O b
  zero_mem' := by
    refine ⟨0, contDiff_const, ?_, ?_, ?_, ?_, MemLp.zero, ?_, ?_⟩
    · cases g <;> simp [periodic]
    · cases g <;> simp [HasCompactSupport]
    · simp
    · simp [symmetric]
    · intro p
      rw [derivative_zero]
      exact MemLp.zero
    · apply Prod.ext
      · rfl
      · funext p
        simp [derivative_zero, MemLp.toLp_zero]
  add_mem' := by
    rintro u v ⟨f, hf, hfp, hfc, hfs, hfb, hfl, hfd, rfl⟩
      ⟨h, hh, hhp, hhc, hhs, hhb, hhl, hhd, rfl⟩
    have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hhdiff : Differentiable ℝ h := hh.differentiable (by norm_num)
    refine ⟨f + h, hf.add hh, ?_, ?_, ?_, ?_, hfl.add hhl, ?_, ?_⟩
    · cases g with
      | container _ => trivial
      | torus L => intro z X; simp only [Pi.add_apply, hfp z X, hhp z X]
    · cases g with
      | container _ => exact hfc.add hhc
      | torus _ => trivial
    · exact (tsupport_add f h).trans (union_subset hfs hhs)
    · intro hb π X
      simp only [Pi.add_apply, hfb hb π X, hhb hb π X]
    · intro p
      rw [derivative_add hdiff hhdiff]
      exact (hfd p).add (hhd p)
    · apply Prod.ext
      · exact (MemLp.toLp_add hfl hhl).symm
      · funext p
        simp only [Pi.add_apply, derivative_add hdiff hhdiff]
        exact (MemLp.toLp_add (hfd p) (hhd p)).symm
  smul_mem' := by
    rintro c u ⟨f, hf, hfp, hfc, hfs, hfb, hfl, hfd, rfl⟩
    have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
    refine ⟨c • f, hf.const_smul c, ?_, ?_, ?_, ?_, hfl.const_smul c, ?_, ?_⟩
    · cases g with
      | container _ => trivial
      | torus L => intro z X; simp only [Pi.smul_apply, hfp z X]
    · cases g with
      | container _ => exact hfc.smul_left
      | torus _ => trivial
    · exact (tsupport_smul_subset_right (fun _ => c) f).trans hfs
    · intro hb π X
      simp only [Pi.smul_apply, hfb hb π X]
    · intro p
      rw [derivative_smul hdiff]
      exact (hfd p).const_smul c
    · apply Prod.ext
      · exact (MemLp.toLp_const_smul c hfl).symm
      · funext p
        simp only [Pi.smul_apply, derivative_smul hdiff]
        exact (MemLp.toLp_const_smul c (hfd p)).symm

def formSubmodule (g : Geometry) (r : ℝ) (j : ℕ) : Submodule ℂ (Jet g j) :=
  (coreSubmodule g r j univ true).topologicalClosure

theorem mem_formSubmodule (g : Geometry) (r : ℝ) (j : ℕ) (u : Jet g j) :
    u ∈ formSubmodule g r j ↔ u ∈ formDomain g r j univ true := Iff.rfl

abbrev HilbertJet (g : Geometry) (j : ℕ) :=
  PiLp 2 (fun _ : Option (Direction j) => Scalar g j)

def jetEquiv (g : Geometry) (j : ℕ) : HilbertJet g j ≃L[ℂ] Jet g j :=
  (PiLp.continuousLinearEquiv 2 ℂ _).trans
    { toLinearEquiv := LinearEquiv.piOptionEquivProd ℂ
      continuous_toFun := (continuous_apply none).prodMk
        (continuous_pi fun i => continuous_apply (some i))
      continuous_invFun := continuous_pi fun i => by
        cases i with
        | none => exact continuous_fst
        | some p => exact (continuous_apply p).comp continuous_snd }

theorem jet_inner (g : Geometry) (j : ℕ) (u v : HilbertJet g j) :
    inner ℂ u v = inner ℂ (jetEquiv g j u).1 (jetEquiv g j v).1 +
      ∑ p : Direction j, inner ℂ ((jetEquiv g j u).2 p) ((jetEquiv g j v).2 p) := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  rfl

def hilbertForm (g : Geometry) (r : ℝ) (j : ℕ) : Submodule ℂ (HilbertJet g j) :=
  (formSubmodule g r j).comap (jetEquiv g j).toLinearMap

theorem hilbertForm_closed (g : Geometry) (r : ℝ) (j : ℕ) :
    IsClosed (hilbertForm g r j : Set (HilbertJet g j)) :=
  (Submodule.isClosed_topologicalClosure _).preimage (jetEquiv g j).continuous

def liftJet {g : Geometry} {r : ℝ} {j : ℕ} (u : Jet g j)
    (hu : u ∈ formDomain g r j univ true) : hilbertForm g r j :=
  ⟨(jetEquiv g j).symm u, by
    change jetEquiv g j ((jetEquiv g j).symm u) ∈ formSubmodule g r j
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (mem_formSubmodule g r j u).mpr hu⟩

theorem jetEquiv_liftJet {g : Geometry} {r : ℝ} {j : ℕ} (u : Jet g j)
    (hu : u ∈ formDomain g r j univ true) :
    jetEquiv g j (liftJet u hu : HilbertJet g j) = u :=
  (jetEquiv g j).apply_symm_apply u

def scalarMap (g : Geometry) (r : ℝ) (j : ℕ) :
    hilbertForm g r j →L[ℂ] Scalar g j :=
  (PiLp.proj 2 (fun _ : Option (Direction j) => Scalar g j) none).comp
    (hilbertForm g r j).subtypeL

theorem scalarMap_apply (g : Geometry) (r : ℝ) (j : ℕ) (u : hilbertForm g r j) :
    scalarMap g r j u = (jetEquiv g j (u : HilbertJet g j)).1 := rfl

def carrierEmbedding (g : Geometry) (r : ℝ) (j : ℕ) :
    hilbertForm g r j →L[ℂ] hilbertCarrier g r j :=
  (scalarMap g r j).codRestrict (hilbertCarrier g r j) fun u => by
    change scalarMap g r j u ∈
      (Submodule.span ℂ (Prod.fst '' formDomain g r j univ true)).topologicalClosure
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨jetEquiv g j u, u.property, rfl⟩

theorem carrierEmbedding_val (g : Geometry) (r : ℝ) (j : ℕ) (u : hilbertForm g r j) :
    (carrierEmbedding g r j u).val = scalarMap g r j u := rfl

theorem carrierEmbedding_dense (g : Geometry) (r : ℝ) (j : ℕ) :
    DenseRange (carrierEmbedding g r j) := by
  letI : IsClosed (hilbertCarrier g r j : Set (Scalar g j)) :=
    Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace (hilbertCarrier g r j) := inferInstance
  change Dense ((carrierEmbedding g r j).range : Set (hilbertCarrier g r j))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' := (Submodule.mem_orthogonal' _ _).mp hx
  let K := (innerSL ℂ x.val).ker
  have hK : hilbertCarrier g r j ≤ K := by
    change (Submodule.span ℂ (Prod.fst '' formDomain g r j univ true)).topologicalClosure ≤ K
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, rfl⟩
      have hz := hx' (carrierEmbedding g r j (liftJet u hu)) ⟨liftJet u hu, rfl⟩
      change inner ℂ x.val (scalarMap g r j (liftJet u hu)) = 0 at hz
      rw [scalarMap_apply, jetEquiv_liftJet] at hz
      exact hz
    · exact (innerSL ℂ x.val).isClosed_ker
  apply Subtype.ext
  have hxx : inner ℂ x.val x.val = 0 := hK x.property
  exact inner_self_eq_zero.mp hxx

end SFLean.Full.W.THW007
