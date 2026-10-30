module

-- Reused proof work from RTW053.
public import SFLean.Full.Routes.Fix.Reuse.RTW053.SeedFacts
public import SFLean.Full.Routes.Fix.Reuse.RTW053.FiniteTests

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW053

open SFLean.Full.Routes

def transverseCell (K : ℕ) (t : ZMod K) (r : Fin K × Fin K)
    (w : Fin 2 → ZMod K) : Cell K :=
  ⟨![t,(r.1.val : ZMod K)+w 0,(r.2.val : ZMod K)+w 1]⟩

def windingTransverse (K v : ℕ) (z : WindingSeed K × WindingSeed K) : Fin 2 → ZMod K :=
  fun j => (⌊position z.1.2 j v⌋ : ℤ)

theorem measurable_windingTransverse (K v : ℕ) : Measurable (windingTransverse K v) := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_of_countable (fun i : ℤ => (i : ZMod K))).comp
    (((OAI.HardSphere.DyadicSkeleton.measurable_position j v).comp measurable_fst.snd).floor)

theorem projected_windingBase (K v t : ℕ) (hv : v ≤ K/2)
    (ht : t ∈ ({v,K-v} : Finset ℕ)) (z : WindingSeed K × WindingSeed K) :
    project K (windingBase K z.1 t) =
      transverseCell K (t : ZMod K) z.1.1 (windingTransverse K v z) := by
  have hfold : min t (K-t) = v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    obtain rfl | rfl := ht <;> omega
  apply congrArg Cell.mk
  funext i
  fin_cases i <;>
    simp [project, windingBase, transverseCell, windingTransverse, intCoord, ofInt, hfold]

theorem transverse_sum_shift (K : ℕ) [NeZero K] (r : Fin K × Fin K)
    (t : ZMod K) (f : Cell K → ℝ) :
    (∑ w : Fin 2 → ZMod K, f (transverseCell K t r w)) =
      ∑ w : Fin 2 → Fin K, f ⟨![t,((w 0).val : ZMod K),((w 1).val : ZMod K)]⟩ := by
  let ρ : Fin 2 → ZMod K := ![(r.1.val : ZMod K),(r.2.val : ZMod K)]
  let g : (Fin 2 → ZMod K) → ℝ := fun w => f ⟨![t,w 0,w 1]⟩
  calc
    _ = ∑ w : Fin 2 → ZMod K, g (ρ+w) := by rfl
    _ = ∑ w : Fin 2 → ZMod K, g w := Equiv.sum_comp (Equiv.addLeft ρ) g
    _ = _ := by
      have he := (Equiv.piCongrRight fun _ : Fin 2 => (ZMod.finEquiv K).toEquiv).sum_comp g
      convert he.symm using 1
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      apply congrArg Cell.mk
      funext i
      cases K with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ k =>
        fin_cases i
        · rfl
        · exact ZMod.natCast_zmod_val (n := k+1) (w 0)
        · exact ZMod.natCast_zmod_val (n := k+1) (w 1)

theorem measurable_root_test (K R Rc u : ℕ) (t : ZMod K) (w : Fin 2 → ZMod K)
    (f : List (Cell K) → Cell K → ℝ) :
    Measurable[(windingTests K R Rc).past u]
      (fun z : WindingSeed K × WindingSeed K => f (winding K z.2)
        (transverseCell K t z.1.1 w)) := by
  have hP := (measurable_winding K).comp (winding_opponent_measurable K R Rc u)
  exact (@measurable_of_countable (List (Cell K) × (Fin K × Fin K)) ℝ
    (MeasurableSpace.prod ⊤ inferInstance) inferInstance _ _
    (fun p : List (Cell K) × (Fin K × Fin K) =>
    f p.1 (transverseCell K t p.2 w))).comp
      (hP.prodMk (winding_root_measurable K R Rc u))

theorem winding_transverse_atoms_of_general
    (hperiodic : GeneralDyadicPeriodicStatement) (K R Rc u v : ℕ)
    (hK : 20 ≤ K) (huv : u < v) (hv : v ≤ K/2) (w : Fin 2 → ZMod K) :
    ∀ᵐ z ∂(windingLaw K).prod (windingLaw K),
      condExp ((windingTests K R Rc).past u) ((windingLaw K).prod (windingLaw K))
        (fun a => if windingTransverse K v a = w then (1 : ℝ) else 0) z ≤
        4*cdensity^2*((v-u : ℕ) : ℝ)^(-(3 : ℝ)/2) := by
  classical
  have h := hperiodic _ _ _ _ (winding_noiseContext K (by omega))
    u (v-u) K (by omega) (by omega) w
  rw [Nat.add_sub_of_le huv.le] at h
  exact h

theorem measurable_actual_test (K t : ℕ) (f : List (Cell K) → Cell K → ℝ) :
    Measurable (fun z : WindingSeed K × WindingSeed K =>
      f (winding K z.2) (project K (windingBase K z.1 t))) := by
  have hP : @Measurable (WindingSeed K × WindingSeed K) (List (Cell K)) inferInstance ⊤
      (fun z => winding K z.2) :=
    (measurable_winding K).comp measurable_snd
  have hx : Measurable (fun z : WindingSeed K × WindingSeed K =>
      project K (windingBase K z.1 t)) := (measurable_of_countable (project K)).comp
    ((measurable_windingBase K t).comp measurable_fst)
  exact (@measurable_of_countable (List (Cell K) × Cell K) ℝ
    (MeasurableSpace.prod ⊤ inferInstance) inferInstance _ _ (fun p => f p.1 p.2)).comp
    (hP.prodMk hx)

theorem winding_paired_bound_of_general
    (hperiodic : GeneralDyadicPeriodicStatement) (K R Rc u v : ℕ)
    (hK : 20 ≤ K) (huv : u < v) (hv : v ≤ K/2)
    (f : List (Cell K) → Cell K → ℝ) (B M D : ℝ) (hM : 0 ≤ M) (hD : 1 ≤ D)
    (hf0 : ∀ ω : WindingSeed K, ∀ x, 0 ≤ f (winding K ω) x)
    (hfB : ∀ ω : WindingSeed K, ∀ x, f (winding K ω) x ≤ B)
    (hfsum : ∀ ω : WindingSeed K, ∀ t : ZMod K,
      (∑ w : Fin 2 → Fin K,
        f (winding K ω) ⟨![t,((w 0).val : ZMod K),((w 1).val : ZMod K)]⟩) ≤ M) :
    ∀ᵐ z ∂(windingLaw K).prod (windingLaw K),
      condExp ((windingTests K R Rc).past u) ((windingLaw K).prod (windingLaw K))
        (fun a => (∑ t ∈ ({v,K-v} : Finset ℕ),
          f (winding K a.2) (project K (windingBase K a.1 t)))/D) z ≤
        2*(4*cdensity^2*((v-u : ℕ) : ℝ)^(-(3 : ℝ)/2))*M := by
  let : NeZero K := ⟨by omega⟩
  let : IsProbabilityMeasure (windingLaw K) := windingLaw_probability K (by omega)
  let μ := (windingLaw K).prod (windingLaw K)
  let m : MeasurableSpace (WindingSeed K × WindingSeed K) := inferInstance
  let F := (windingTests K R Rc).past u
  let : MeasurableSpace (WindingSeed K × WindingSeed K) := m
  let g : ℕ → (WindingSeed K × WindingSeed K) → ℝ := fun t a =>
    f (winding K a.2) (project K (windingBase K a.1 t))
  let p : ℝ := 4*cdensity^2*((v-u : ℕ) : ℝ)^(-(3 : ℝ)/2)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hgi t : Integrable (g t) μ :=
    integrable_of_nonneg_bounded μ (measurable_actual_test K t f)
      (fun a => hf0 a.2 _) (fun a => hfB a.2 _)
  have hb := paired_conditional_bound μ F g hgi (fun t a => hf0 a.2 _)
    v (K-v) hD (mul_nonneg hp hM)
  have hh : ∀ t ∈ ({v,K-v} : Finset ℕ), ∀ᵐ z ∂μ, condExp F μ (g t) z ≤ p*M := by
    intro t ht
    have htest := finite_conditional_test_bound μ F (windingPast_le K R Rc u)
      (windingTransverse K v) (measurable_windingTransverse K v)
      (fun w a => f (winding K a.2) (transverseCell K (t : ZMod K) a.1.1 w))
      (fun w => measurable_root_test K R Rc u (t : ZMod K) w f)
      (fun w a => hf0 a.2 _) B (fun w a => hfB a.2 _) M
      (fun a => by rw [transverse_sum_shift]; exact hfsum a.2 (t : ZMod K))
      p hp (winding_transverse_atoms_of_general hperiodic K R Rc u v hK huv hv)
    have he : g t = (fun a => f (winding K a.2)
        (transverseCell K (t : ZMod K) a.1.1 (windingTransverse K v a))) := by
      funext a
      change f (winding K a.2) (project K (windingBase K a.1 t)) = _
      rw [projected_windingBase K v t hv ht a]
    rw [he]
    exact htest
  simpa only [μ, F, g, p, mul_assoc] using hb hh

end SFLean.Full.Routes.Fix.Reuse.RTW053
