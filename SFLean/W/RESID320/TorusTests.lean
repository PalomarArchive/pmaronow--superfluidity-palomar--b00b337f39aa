module

public import SFLean.W.RESID320.Core

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID320
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007
open SFLean.Full.Operators.Fix.Reuse.OPW011

theorem torus_testJet_local (L : OAI.HardSphere.Length) (O : Set Point)
    (f : smoothFunctions 1 L 0)
    (hs : tsupport (f.val ∘ OAI.HardSphere.project 1 L) ⊆
      allowed (.torus L) 0 1 O) :
    jetEquiv (.torus L) 1 (ARM03.operatorJet 1 L (testJet f)) ∈
      smoothCore (.torus L) 0 1 O true := by
  let F : Config 1 → ℂ := f.val ∘ OAI.HardSphere.project 1 L
  have hder (p : Direction 1) : derivative 1 F p =
      SFLean.Full.Operators.torusDerivative 1 L f p ∘ OAI.HardSphere.project 1 L := by
    funext X
    exact (OAI.HardSphere.coordDerivative_project f.val p X).symm
  have hF := (test_memLp f).comp_measurePreserving (ARM03.project_operator_preserving 1 L)
  have hD (p : Direction 1) : MemLp (derivative 1 F p) 2 (configLaw (.torus L) 1) := by
    rw [hder]
    exact (derivative_memLp f p).comp_measurePreserving (ARM03.project_operator_preserving 1 L)
  refine ⟨F, f.property.1, ?_, trivial, hs, ?_, hF, hD, ?_⟩
  · intro z X
    change f.val (OAI.HardSphere.project 1 L (fun i c => X i c + L.val * (z i c : ℝ))) = _
    rw [THW003.project_period]
    rfl
  · intro _ π X
    have hπ : π = Equiv.refl _ := Subsingleton.elim _ _
    subst π
    rfl
  · apply Prod.ext
    · exact ARM03.operatorScalar_toLp (test_memLp f) hF
    · funext p
      change ARM03.operatorScalar 1 L ((derivative_memLp f p).toLp _) = (hD p).toLp _
      exact (ARM03.operatorScalar_toLp (derivative_memLp f p)
        ((derivative_memLp f p).comp_measurePreserving
          (ARM03.project_operator_preserving 1 L))).trans
        (MemLp.toLp_congr _ _ (Eventually.of_forall fun X => (congrFun (hder p) X).symm))

theorem torus_open_interpolating (L : OAI.HardSphere.Length)
    (V : Set (OAI.HardSphere.Configuration 1 L)) (hV : IsOpen V) (hne : V.Nonempty)
    (n : ℕ) :
    ∃ (x : Fin n → OAI.HardSphere.Configuration 1 L) (f : Fin n → smoothFunctions 1 L 0),
      (∀ i, tsupport (f i).val ⊆ V) ∧
      (∀ i j, (f i).val (x j) = if i = j then 1 else 0) := by
  classical
  let := configuration_nontrivial 1 zero_lt_one L
  obtain ⟨y, hy⟩ := hne
  have hinf : V.Infinite := infinite_of_mem_nhds y (hV.mem_nhds hy)
  let q : ℕ ↪ V := Set.Infinite.natEmbedding V hinf
  let x : Fin n → OAI.HardSphere.Configuration 1 L := fun i => (q i.val).val
  have hx (i : Fin n) : x i ∈ V := (q i.val).property
  have hxi : Function.Injective x := by
    intro i j hij
    exact Fin.ext (q.injective (Subtype.ext hij))
  let F (i : Fin n) := x '' {j : Fin n | j ≠ i}
  have hF (i : Fin n) : (F i).Finite := (Set.toFinite _).image x
  have hcut (i : Fin n) : ∃ g : OAI.HardSphere.SmoothMultiplier 1 L,
      EqOn g.toFun 1 {x i} ∧ tsupport g.toFun ⊆ V \ F i := by
    apply OAI.HardSphere.exists_smooth_cutoff 1 L isClosed_singleton
      (hV.sdiff (hF i).isClosed)
    intro z hz
    rw [mem_singleton_iff] at hz
    subst z
    refine ⟨hx i, ?_⟩
    rintro ⟨j, hj, hji⟩
    exact hj (hxi hji)
  choose g hg1 hgs using hcut
  let f (i : Fin n) : smoothFunctions 1 L 0 :=
    ⟨(g i).toFun, (g i).smooth, by
      intro X _ i j hij
      exact (hij (Subsingleton.elim i j)).elim, by
      intro π X
      have hπ : π = Equiv.refl _ := Subsingleton.elim _ _
      subst π
      rfl⟩
  refine ⟨x, f, fun i => (hgs i).trans sdiff_subset, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    exact (hg1 i (mem_singleton _)).trans (by simp)
  · simp only [hij, ite_false]
    by_contra hz
    exact (hgs i (subset_tsupport _ hz)).2 ⟨j, Ne.symm hij, rfl⟩

theorem interpolating_independent {L : OAI.HardSphere.Length} {n : ℕ}
    (x : Fin n → OAI.HardSphere.Configuration 1 L) (f : Fin n → smoothFunctions 1 L 0)
    (hf : ∀ i j, (f i).val (x j) = if i = j then 1 else 0) :
    LinearIndependent ℂ f := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (fun g : smoothFunctions 1 L 0 => g.val (x i)) hc
  simpa [hf] using he

end SFLean.Full.W.RESID320
