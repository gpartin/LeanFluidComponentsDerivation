/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import C19Core.Extensions.Stencil
public import C19Core.BondCurrent

/-!
The exact fourth C19 moment needed by a future isotropic shear-stress limit.
This is geometry of the native action, not a constitutive or viscosity law.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac

noncomputable section

#check LeanDirac.c19_second_moment_isotropic
#check LeanDirac.directedActionFlux_eq_inner

/-- The fourth weighted moment of the native face and edge offsets. -/
def fourthMoment (a b c d : Fin 3) : ℤ :=
  ∑ direction : C19Neighbor,
    c19IntegerWeight direction * c19Coord a direction *
      c19Coord b direction * c19Coord c direction * c19Coord d direction

/-- The cubic bond set has no odd third moment. -/
def thirdMoment (a b c : Fin 3) : ℤ :=
  ∑ direction : C19Neighbor,
    c19IntegerWeight direction * c19Coord a direction *
      c19Coord b direction * c19Coord c direction

theorem third_moment_zero (a b c : Fin 3) : thirdMoment a b c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- The C19 fourth moment has the isotropic Kronecker tensor form. -/
theorem fourth_moment_isotropic (a b c d : Fin 3) :
    fourthMoment a b c d =
      4 * ((if a = b ∧ c = d then (1 : ℤ) else 0) +
        (if a = c ∧ b = d then 1 else 0) +
        (if a = d ∧ b = c then 1 else 0)) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- The diagonal fourth moment is twelve. -/
theorem fourth_moment_diagonal (a : Fin 3) : fourthMoment a a a a = 12 := by
  rw [fourth_moment_isotropic]
  simp

/-- Distinct-axis fourth moments have the coefficient four. -/
theorem fourth_moment_mixed (a b : Fin 3) (hab : a ≠ b) :
    fourthMoment a a b b = 4 := by
  rw [fourth_moment_isotropic]
  simp [hab]

/-- The C19 fourth moment contracts a general velocity gradient into the
isotropic trace plus symmetric shear form. The gradient is a test tensor;
this theorem does not claim that a native fluid velocity exists. -/
def fourthContraction (gradient : Fin 3 → Fin 3 → ℝ)
    (a b : Fin 3) : ℝ :=
  ∑ c : Fin 3, ∑ d : Fin 3,
    (fourthMoment a b c d : ℝ) * gradient c d

theorem fourth_contraction_isotropic (gradient : Fin 3 → Fin 3 → ℝ)
    (a b : Fin 3) :
    fourthContraction gradient a b =
      4 * ((if a = b then ∑ c : Fin 3, gradient c c else 0) +
        gradient a b + gradient b a) := by
  fin_cases a <;> fin_cases b <;>
    simp [fourthContraction, fourth_moment_isotropic, Fin.sum_univ_succ] <;> ring

/-- Reuse the pinned second-moment result in the same tensor vocabulary. -/
theorem second_moment_native (a b : Fin 3) :
    c19SecondMoment a b = if a = b then 12 else 0 :=
  LeanDirac.c19_second_moment_isotropic a b

/-- Reuse the action flux, with the exact C19 normalization retained. -/
theorem native_phase_flux {Site : Type} (state : State Site) (edge : Bond Site) :
    directedActionFlux state edge =
      -(edge.weight / chi0 ^ 2) *
        (inner (wedge (state.chi edge.source) (state.psi edge.source))
          (wedge (state.chi edge.target) (state.psi edge.target))).im :=
  LeanDirac.directedActionFlux_eq_inner state edge

end
end FluidComponents
