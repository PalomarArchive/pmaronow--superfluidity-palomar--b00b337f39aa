module

public import SFLean.Full.Contrib.FKP.FreeEnergy

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.Contrib.FKP

open SFLean.Full.W.CC01.CFK

/-- Restriction to the actual inner physical carrier, as an orthogonal projection. -/
def projectInput (N : ℕ) (V : Set R3) (b : ℝ) :
    ContainerL2 N →L[ℂ] containerSpace N V b :=
  (containerSpace N V b).orthogonalProjectionOnto

/-- An inner killed resolvent in the common ambient L2 space. -/
def innerLaplace (N : ℕ) (V : Set R3) (b : ℝ)
    (hV : IsOpen V) (hb : Bornology.IsBounded V) (f : ContainerL2 N) : ContainerL2 N :=
  (OAI.HardSphere.semigroupLaplace (E := containerSpace N V b)
    (transition N V b hV hb) (projectInput N V b f) :
    ContainerL2 N)

/-- Open inner containers and increased exclusion radii buffer both kinds of boundary. -/
def InteriorExhaustion (N : ℕ) (U : Set R3) (a : ℝ)
    (V : ℕ → Set R3) (b : ℕ → ℝ) : Prop :=
  (∀ n, IsOpen (V n) ∧ Bornology.IsBounded (V n) ∧ 0 < b n ∧
    (containerAllowed N (V n) (b n)).Nonempty ∧
    closure (containerAllowed N (V n) (b n)) ⊆ containerAllowed N U a) ∧
  Monotone (fun n => containerAllowed N (V n) (b n)) ∧
  ∀ K : Set (Ambient N), IsCompact K → K ⊆ containerAllowed N U a →
    ∀ᶠ n in atTop, K ⊆ containerAllowed N (V n) (b n)

/-- Pure geometry; a tail of eroded containers and increased radii should supply this. -/
def ContainerInnerExhaustionStatement : Prop :=
  ∀ N, 0 < N → ∀ (U : Set R3) (a : ℝ), IsOpen U → Bornology.IsBounded U →
    0 < a → (containerAllowed N U a).Nonempty →
    ∃ (V : ℕ → Set R3) (b : ℕ → ℝ), InteriorExhaustion N U a V b

/-- Strong convergence of concrete killed resolvents, with no form-domain conclusion. -/
def ContainerInnerLaplaceConvergenceStatement : Prop :=
  ∀ N, 0 < N → ∀ (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U), 0 < a → (containerAllowed N U a).Nonempty →
    ∀ (V : ℕ → Set R3) (b : ℕ → ℝ) (hE : InteriorExhaustion N U a V b)
      (f : containerSpace N U a),
      Tendsto (fun n => innerLaplace N (V n) (b n) (hE.1 n).1 (hE.1 n).2.1
        (f : ContainerL2 N)) atTop
        (𝓝 (OAI.HardSphere.semigroupLaplace (E := containerSpace N U a)
          (transition N U a hU hb) f : ContainerL2 N))

end SFLean.Full.Contrib.FKP
