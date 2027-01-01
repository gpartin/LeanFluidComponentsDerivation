/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.MomentumFlux
public import C19Core.Extensions.CoarseGraining.EnergyBalance

/-!
An exact centered-step mechanical-momentum identity for the full native pair.
The spatial difference is an explicit skew readout. Its C19 construction and
the separation of interface transfer from lattice pinning are later gates.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

/-- Sum of the native real kinetic pairing of both live fields. -/
def nativePair {S : Type} [Fintype S] (q : State S)
    (d : S → SiteVector) : ℝ :=
  ∑ i, pair (atSite q i) (d i)

/-- A candidate lattice spatial difference has the antisymmetry required of
the infinitesimal translation readout. This is a condition to verify for the
actual C19 directed bonds, not an additional native law. -/
def SkewDifference {S : Type} [Fintype S]
    (D : State S → S → SiteVector) : Prop :=
  ∀ q r, nativePair q (D r) = -nativePair r (D q)

/-- Two-layer canonical momentum for a skew spatial readout. The same
definition uses Psi and chi and the geometrically derived equal kinetic
weights. Its identification with fluid momentum remains open. -/
def linkedMomentum {S : Type} [Fintype S] (h : ℝ)
    (D : State S → S → SiteVector) (old now : State S) : ℝ :=
  nativePair now (D old) / h

/-- The exact full-field position-Verlet step in Core's two-field site vector. -/
theorem advance_atSite {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (old now : State S) (bond : E → Bond S) (i : S) :
    atSite (LeanGauge.advance h bond old now) i =
      scalePair 2 (atSite now i) - atSite old i +
        scalePair (h ^ 2) (atSite (LeanGauge.acceleration now bond) i) := by
  apply Prod.ext <;> funext j <;>
    simp [atSite, LeanGauge.advance, scalePair, c3ScaleReal]

/-- The full-field pairing advances by the kinetic extrapolation and the
reciprocal native force, with no field frozen. -/
theorem native_pair_advance {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (old now : State S) (bond : E → Bond S)
    (d : S → SiteVector) :
    nativePair (LeanGauge.advance h bond old now) d =
      2 * nativePair now d - nativePair old d +
        h ^ 2 * nativePair (LeanGauge.acceleration now bond) d := by
  unfold nativePair
  simp_rw [advance_atSite h old now bond]
  simp_rw [show ∀ x y z : SiteVector, pair (x + y) z = pair x z + pair y z
    from fun x y z => (pairing z).map_add x y]
  simp_rw [show ∀ x y z : SiteVector, pair (x - y) z = pair x z - pair y z
    from fun x y z => (pairing z).map_sub x y]
  simp_rw [pair_scale_left]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]

/-- Exact discrete Noether identity for any verified skew spatial readout.
The right side is the native force moment, not an assumed fluid force. -/
theorem linked_momentum_step {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (hh : h ≠ 0) (old now : State S) (bond : E → Bond S)
    (D : State S → S → SiteVector) (hD : SkewDifference D) :
    linkedMomentum h D now (LeanGauge.advance h bond old now) -
      linkedMomentum h D old now =
      h * nativePair (LeanGauge.acceleration now bond) (D now) := by
  have hself := hD now now
  have hcross := hD old now
  have hzero : nativePair now (D now) = 0 := by linarith
  unfold linkedMomentum
  rw [native_pair_advance]
  rw [hzero]
  rw [hcross]
  field_simp [hh]
  ring

/-- The force moment is exactly the negative first variation of the V40.5
potential in the selected spatial direction. -/
theorem native_force_moment_eq_negative_gradient {S E : Type}
    [Fintype S] [Fintype E] (now : State S) (bond : E → Bond S)
    (d : S → SiteVector) :
    nativePair (LeanGauge.acceleration now bond) d =
      -(∑ i, pair (siteGradient now bond i) (d i)) := by
  unfold nativePair
  simp_rw [acceleration_eq_neg_gradient now bond]
  simp_rw [pair_neg_left]
  rw [Finset.sum_neg_distrib]

/-- Action-derived centered momentum change. The potential directional
variation is the lattice residual until its interface part is identified. -/
theorem linked_momentum_action_residual {S E : Type}
    [Fintype S] [Fintype E] (h : ℝ) (hh : h ≠ 0)
    (old now : State S) (bond : E → Bond S)
    (D : State S → S → SiteVector) (hD : SkewDifference D) :
    linkedMomentum h D now (LeanGauge.advance h bond old now) -
      linkedMomentum h D old now =
      -h * (∑ i, pair (siteGradient now bond i) (D now i)) := by
  rw [linked_momentum_step h hh old now bond D hD]
  rw [native_force_moment_eq_negative_gradient]
  ring

end
end FluidComponents
