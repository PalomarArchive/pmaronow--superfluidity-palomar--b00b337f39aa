module

public import SFLean.Full.Cycles.Easy

@[expose] public section

/-! Least orbit representatives, closed-loop integrality, and sector fiber mass. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

theorem mem_orbit {N : ℕ} (π : Equiv.Perm (Fin N)) (i j : Fin N) :
    j ∈ orbit π i ↔ π.SameCycle i j := by simp [orbit]

theorem mem_roots {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    i ∈ roots π ↔ ∀ j, π.SameCycle i j → i ≤ j := by simp [roots, mem_orbit]

theorem root_partition : RootPartitionStatement := by
  intro N π j
  have hS : (orbit π j).Nonempty := ⟨j, (mem_orbit π j j).mpr (Equiv.Perm.SameCycle.refl π j)⟩
  let i := (orbit π j).min' hS
  have hji : π.SameCycle j i := (mem_orbit π j i).mp (Finset.min'_mem _ hS)
  have hi : i ∈ roots π := (mem_roots π i).mpr (fun k hk =>
    Finset.min'_le _ k ((mem_orbit π j k).mpr (hji.trans hk)))
  refine ⟨i, ⟨hi, (mem_orbit π i j).mpr hji.symm⟩, ?_⟩
  intro k hk
  have hkj : π.SameCycle k j := (mem_orbit π k j).mp hk.2
  apply le_antisymm
  · exact (mem_roots π k).mp hk.1 i (hkj.trans hji)
  · exact (mem_roots π i).mp hi k (hji.symm.trans hkj.symm)

theorem closed_loop_integer : ClosedLoopIntegerStatement := by
  intro hl L γ hγ
  have hz : isLift L γ (liftedPath L γ) := Classical.epsilon_spec (hl L γ)
  have hk (c : Fin 3) : ∃ k : ℤ,
      (k : ℝ) * L.val = liftedPath L γ oneTime c - liftedPath L γ zeroTime c := by
    have he : ((liftedPath L γ oneTime c - liftedPath L γ zeroTime c : ℝ) : AddCircle L.val) = 0 := by
      rw [AddCircle.coe_sub, hz oneTime c, hz zeroTime c, hγ, sub_self]
    simpa only [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff L.val).mp he
  choose k hk using hk
  refine ⟨k, ?_⟩
  ext c
  change L.val⁻¹ * (liftedPath L γ oneTime c - liftedPath L γ zeroTime c) = (k c : ℝ)
  rw [← hk c]
  field_simp [ne_of_gt L.property]

theorem cycle_integer : CycleIntegerStatement := by
  intro ho hcend hc hje hclosed hl N L s hs c hmem
  obtain ⟨i, _hi, hci⟩ := Multiset.mem_map.mp hmem
  subst c
  have hx := hcend ho N L s hs i
  have he := hje hc _ (cycle_length_pos (permutation s.1) i) L _ hx
  obtain ⟨k, hk⟩ := hclosed hl L (cycleLoop L (permutation s.1) i s.2) (he.2.trans he.1.symm)
  have hp : integerLoopWinding L (cycleLoop L (permutation s.1) i s.2) = k :=
    (congrArg integerPart hk).trans (integerPart_integerVector k)
  exact hk.trans (congrArg integerVector hp.symm)

theorem loop_sector_fiber_mass : LoopSectorFiberMassStatement := by
  intro he L t k X
  have hf : Continuous (fun x : ContainerPath 1 =>
      particlePath 1 L (projectedPath 1 L x) 0) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerPath 1 × Time => project L (p.1 p.2 0))
    unfold project
    fun_prop
  rw [Measure.map_apply hf.measurable MeasurableSet.univ, Set.preimage_univ]
  change endpointWeight 1 t X (liftedEndpoint 1 L X (fun _ => k)) *
    normalizedEuclideanBridge 1 t X (liftedEndpoint 1 L X (fun _ => k)) univ = _
  rw [(he 1 t X (liftedEndpoint 1 L X (fun _ => k))).1.measure_univ, mul_one]
  simp [endpointWeight, liftedEndpoint]

end SFLean.Full.Cycles
