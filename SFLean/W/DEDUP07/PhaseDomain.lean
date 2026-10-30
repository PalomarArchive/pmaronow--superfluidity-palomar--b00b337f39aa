module

public import SFLean.W.DEDUP07.PhaseCalculus
public import SFLean.W.ARM18.Symmetry

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP07
open SFLean.Full.Thermal.Energy

theorem phaseJet_gradient_ae {n : ℕ} (g : Geometry) (k : Point) (u : Jet g (n+1))
    (p : Direction (n+1)) :
    (phaseJet g k u).2 p =ᵐ[configLaw g (n+1)]
      fun Y => planePhase k Y * (u.2 p Y + phaseSlope k p * u.1 Y) := by
  rw [phaseJet_gradient]
  filter_upwards [phaseMap_ae g k (u.2 p + phaseSlope k p • u.1),
    Lp.coeFn_add (u.2 p) (phaseSlope k p • u.1),
    Lp.coeFn_smul (phaseSlope k p) u.1] with Y h1 h2 h3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
  rw [h1, h2, h3]

theorem phaseJet_toLp {g : Geometry} {n : ℕ} (k : Point) {f : Config (n+1) → ℂ}
    (hs : ContDiff ℝ ∞ f) (hf : MemLp f 2 (configLaw g (n+1)))
    (hd : ∀ p, MemLp (derivative (n+1) f p) 2 (configLaw g (n+1))) :
    ∃ hnew : MemLp (planePhase k * f) 2 (configLaw g (n+1)),
    ∃ hder : ∀ p, MemLp (derivative (n+1) (planePhase k * f) p) 2 (configLaw g (n+1)),
      phaseJet g k (hf.toLp f, fun p => (hd p).toLp (derivative (n+1) f p)) =
        (hnew.toLp (planePhase k * f),
          fun p => (hder p).toLp (derivative (n+1) (planePhase k * f) p)) := by
  have hnew : MemLp (planePhase k * f) 2 (configLaw g (n+1)) :=
    (planePhase_memLp g k).mul hf
  have hder (p) : MemLp (derivative (n+1) (planePhase k * f) p) 2
      (configLaw g (n+1)) := by
    rw [derivative_phase_mul k hs]
    exact (planePhase_memLp g k).mul ((hd p).add (hf.const_mul (phaseSlope k p)))
  refine ⟨hnew, hder, ?_⟩
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [phaseMap_ae g k (hf.toLp f), hf.coeFn_toLp, hnew.coeFn_toLp]
      with Y h1 h2 h3
    change phaseMap g k (hf.toLp f) Y = hnew.toLp (planePhase k * f) Y
    rw [h1, h2, h3]
    rfl
  · funext p
    apply Lp.ext
    filter_upwards [phaseJet_gradient_ae g k
      (hf.toLp f, fun p => (hd p).toLp (derivative (n+1) f p)) p,
      hf.coeFn_toLp, (hd p).coeFn_toLp, (hder p).coeFn_toLp] with Y h1 h2 h3 h4
    rw [h1]
    change planePhase k Y * ((hd p).toLp (derivative (n+1) f p) Y +
      phaseSlope k p * hf.toLp f Y) = _
    rw [h2, h3, h4, derivative_phase_mul k hs]

theorem phaseJet_mem_core {g : Geometry} {n : ℕ} {r : ℝ} (k : Point)
    (hk : periodic g (n+1) (planePhase k)) {u : Jet g (n+1)}
    (hu : u ∈ smoothCore g r (n+1) univ false) :
    phaseJet g k u ∈ smoothCore g r (n+1) univ false := by
  obtain ⟨f, hs, hp, hc, hsupp, _, hf, hd, rfl⟩ := hu
  obtain ⟨hnew, hder, he⟩ := phaseJet_toLp k hs hf hd
  refine ⟨planePhase k * f, (planePhase_smooth k).mul hs, ?_, ?_,
    tsupport_mul_subset_right.trans hsupp, by simp, hnew, hder, he⟩
  · cases g with
    | container U => trivial
    | torus L => intro z Y; simp only [Pi.mul_apply, hk z Y, hp z Y]
  · cases g with
    | torus L => trivial
    | container U => exact hc.mul_left

theorem phaseJet_mem_domain {g : Geometry} {n : ℕ} {r : ℝ} (k : Point)
    (hk : periodic g (n+1) (planePhase k)) {u : Jet g (n+1)}
    (hu : u ∈ formDomain g r (n+1) univ false) :
    phaseJet g k u ∈ formDomain g r (n+1) univ false := by
  apply (formDomain_closed g r (n+1) univ false).preimage
    (phaseJet g k).continuous |>.closure_subset_iff.mpr ?_ hu
  intro v hv
  exact subset_closure (phaseJet_mem_core k hk hv)

theorem phaseJet_norm {n : ℕ} (g : Geometry) (k : Point) (u : Jet g (n+1)) :
    ‖(phaseJet g k u).1‖ = ‖u.1‖ := phaseMap_norm g k u.1

theorem phaseJet_norm_ae {n : ℕ} (g : Geometry) (k : Point) (u : Jet g (n+1)) :
    ∀ᵐ Y ∂configLaw g (n+1), ‖(phaseJet g k u).1 Y‖ = ‖u.1 Y‖ := by
  filter_upwards [phaseMap_ae g k u.1] with Y hY
  change ‖phaseMap g k u.1 Y‖ = _
  rw [hY, norm_mul, norm_planePhase, one_mul]

theorem phaseJet_oldSymmetric {g : Geometry} {n : ℕ} (k : Point) {u : Jet g (n+1)}
    (hu : ∀ π : Equiv.Perm (Fin n),
      (fun Y => u.1 (Fin.cons (Y 0) (fun i => Fin.tail Y (π i))))
        =ᵐ[configLaw g (n+1)] u.1) :
    oldSymmetric g (n+1) (phaseJet g k u).1 := by
  rw [phaseJet_scalar]
  intro m hm π
  have hmn : m = n := by omega
  subst m
  have hperm := (SFLean.Full.W.THW039.measurePreserving_permuteConfig g
    (SFLean.Full.W.ARM18.extendPermutation π)).quasiMeasurePreserving.ae
      (phaseMap_ae g k u.1)
  filter_upwards [hperm, phaseMap_ae g k u.1, hu π] with Y h1 h2 h3
  simp only [SFLean.Full.W.ARM18.permute_extend] at h1
  simpa only [Fin.cast_refl, Function.comp_id] using h1.trans (by
    rw [h3]
    exact h2.symm)

end SFLean.Full.W.DEDUP07
