module

public import SFLean.W.CC01.HalfTrace.KernelCarrier
public import SFLean.W.F2OP007.KernelIdentity
public import SFLean.Full.Fix2.OP.PathSplits

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.HalfTrace

attribute [local irreducible] Paths.killedKernel Paths.symmetrizedKernel
  Paths.euclideanBridge Paths.torusBridge

theorem spectral_vector_mem (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) (j : ℕ) :
    scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair j) ∈
      torusSpace N L a := by
  have hs := spectralJets_spec _ _ _ (F2OP007.torus_minmax_exists N hN L a ha hne)
  exact (Submodule.le_topologicalClosure _)
    (Submodule.subset_span ⟨_, hs.2.1 j, rfl⟩)

theorem spectral_kernel_action (N : ℕ) (hN : 0 < N) (L : Length) (a t : ℝ)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) (ht : 0 < t) (j : ℕ) :
    ∀ᵐ X ∂torusLaw N L,
      (∫ Y, Fix2.OP.torusKernel N L a t X Y *
        scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair j) Y
        ∂torusLaw N L) =
      (Real.exp (-t * (minmax scalar (torusFormDomain N L a) kinetic j).toReal) : ℂ) *
        scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair j) X := by
  let := OPW009.torusLaw_finite N L
  let v := scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair j)
  let f : torusSpace N L a := ⟨v, spectral_vector_mem N hN L a ha hne j⟩
  let c : ℂ := Real.exp (-t * (minmax scalar (torusFormDomain N L a) kinetic j).toReal)
  obtain ⟨C, _, hb⟩ := F2OP007.torusKernel_uniform_bound N L t ht
  let k := fun z : Configuration N L × Configuration N L =>
    Fix2.OP.torusKernel N L a t z.1 z.2
  let hm := Contrib.CC01.HalfTrace.bounded_kernel_action_memLp
    k (F2OP007.torusKernel_measurable N L a t) C (fun z => hb a z.1 z.2) v
  let A : TorusL2 N L := hm.toLp (fun X => ∫ Y, k (X, Y) * v Y ∂torusLaw N L)
  have hA : A ∈ torusSpace N L a := action_mem_space N L a t C
    (fun z => hb a z.1 z.2) v
  have heq : A = c • v := by
    have heq' : (⟨A, hA⟩ : torusSpace N L a) = c • f := by
      apply ext_inner_left ℂ
      intro g
      change inner ℂ (g : TorusL2 N L) A = inner ℂ (g : TorusL2 N L) (c • v)
      obtain ⟨hi, hp⟩ := F2OP007.TorusHeatKernelStatementV2_holds
        N hN L a ha hne t ht f g
      calc
        _ = ∫ z, star ((g : TorusL2 N L) z.1) * k z * v z.2
            ∂((torusLaw N L).prod (torusLaw N L)) :=
          Contrib.CC01.HalfTrace.bounded_kernel_action_pairing
            k (F2OP007.torusKernel_measurable N L a t) C
              (fun z => hb a z.1 z.2) v g hi
        _ = inner ℂ (g : TorusL2 N L)
            (heatOperator (torusFormDomain N L a) kinetic kineticPair t v) := hp.symm
        _ = _ := by rw [F2OP007.torus_heat_spectral_action N hN L a ha hne t ht j]
    exact congrArg Subtype.val heq'
  filter_upwards [hm.coeFn_toLp, Lp.coeFn_smul c v] with X hX hs
  change A X = _ at hX
  rw [heq] at hX
  exact hX.symm.trans hs

theorem spectral_row_coefficient (N : ℕ) (hN : 0 < N) (L : Length) (a t : ℝ)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) (ht : 0 < t) (j : ℕ) :
    ∀ᵐ X ∂torusLaw N L,
      inner ℂ ((row_memLp N L a t ht X).toLp (Fix2.OP.torusKernel N L a t X))
        (scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair j)) =
      (Real.exp (-t * (minmax scalar (torusFormDomain N L a) kinetic j).toReal) : ℂ) *
        scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair j) X := by
  filter_upwards [spectral_kernel_action N hN L a t ha hne ht j] with X hX
  rw [L2.inner_def]
  calc
    _ = ∫ Y, Fix2.OP.torusKernel N L a t X Y *
        scalar (spectralJets (torusFormDomain N L a) kinetic kineticPair j) Y
        ∂torusLaw N L := by
      apply integral_congr_ae
      filter_upwards [(row_memLp N L a t ht X).coeFn_toLp] with Y hY
      simp only [hY, RCLike.inner_apply, starRingEnd_apply, kernel_star]
      ring
    _ = _ := hX

theorem spectral_half_square (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) (β : Paths.Duration) :
    (∫⁻ X, ∫⁻ Y, Paths.symmetrizedKernel N L a (Paths.halfDuration β) X Y ^ 2
      ∂torusLaw N L ∂torusLaw N L) =
      heatSum scalar (torusFormDomain N L a) kinetic β.val := by
  let := OPW009.torusLaw_finite N L
  have hs := spectralJets_spec _ _ _ (F2OP007.torus_minmax_exists N hN L a ha hne)
  obtain ⟨e, he⟩ := Contrib.CC01.HalfTrace.carrier_basis
    (torusSpace N L a) _ hs.2.2.1 hs.2.2.2.1
  let t := β.val / 2
  have ht : 0 < t := half_pos β.property
  have hp := Contrib.CC01.HalfTrace.kernelTrace (μ := torusLaw N L)
    (torusSpace N L a) e (Fix2.OP.torusKernel N L a t)
      (fun j => (Real.exp (-t *
        (minmax scalar (torusFormDomain N L a) kinetic j).toReal) : ℂ))
      (row_memLp N L a t ht) (row_mem_space N L a t ht)
      (fun j => by simpa only [he] using spectral_row_coefficient N hN L a t ha hne ht j)
  calc
    _ = ∫⁻ X, ∫⁻ Y, ENNReal.ofReal (‖Fix2.OP.torusKernel N L a t X Y‖ ^ 2)
        ∂torusLaw N L ∂torusLaw N L := by
      apply lintegral_congr
      intro X
      apply lintegral_congr
      intro Y
      simp only [Fix2.OP.torusKernel, dite_eq_left ht, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (F2OP007.torusKernel_finite N L a ⟨t, ht⟩ X Y)]
      rfl
    _ = _ := hp
    _ = _ := by
      unfold heatSum
      apply tsum_congr
      intro j
      rw [heatWeight, ite_eq_right (hs.1 j).2, ite_eq_right (hs.1 j).1]
      congr 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        pow_two, ← Real.exp_add]
      congr 1
      dsimp only [t]
      ring

end SFLean.Full.W.CC01.HalfTrace

namespace SFLean.Full.W.CC01

theorem TorusDiagonalTraceStatementV2_holds :
    SFLean.Full.Fix2.OP.TorusDiagonalTraceStatementV2 := by
  intro N hN L a T ha hne
  rw [FOX002.diagonal_integral_eq_half_square,
    HalfTrace.spectral_half_square N hN L a ha hne]
  simp only [torusPartition, partition, twisted_zero, Fix2.OP.duration]

theorem TorusBoseMassIdentityStatementV2_holds :
    SFLean.Full.Fix2.OP.TorusBoseMassIdentityStatementV2 :=
  Fix2.OP.torusBoseMassIdentityFromV2 TorusDiagonalTraceStatementV2_holds
    FOX002.TorusLoopDisintegrationStatementV2_holds

theorem TorusBoseTraceIdentityStatementV2_holds :
    SFLean.Full.Fix2.OP.TorusBoseTraceIdentityStatementV2 :=
  ⟨F2OP007.torusKernel_finite, F2OP007.TorusHeatKernelStatementV2_holds,
    TorusBoseMassIdentityStatementV2_holds⟩

end SFLean.Full.W.CC01
