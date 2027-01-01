/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.Balance

/-!
An exact full-vector bond-current increment. Both native fields in the
exterior area are live. This is a necessary transport identity, not a
mechanical-momentum conservation or viscous-stress theorem.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac

noncomputable section

theorem cross_increment (u v du dv : ℂ) :
    LeanGauge.Matter.cross (u + du) (v + dv) -
      LeanGauge.Matter.cross u v =
    LeanGauge.Matter.cross du v + LeanGauge.Matter.cross u dv +
      LeanGauge.Matter.cross du dv := by
  simp [LeanGauge.Matter.cross, mul_add, add_mul, Complex.add_im]
  ring

theorem cross_expansion (u v du dv : ℂ) :
    LeanGauge.Matter.cross (u + du) (v + dv) =
      LeanGauge.Matter.cross u v +
      LeanGauge.Matter.cross du v + LeanGauge.Matter.cross u dv +
      LeanGauge.Matter.cross du dv := by
  have h := cross_increment u v du dv
  linarith

/-- The exact exterior-area change between two complete native layers. -/
def areaShift {S : Type} (s t : State S) (x : S) (k : Fin 3) : ℂ :=
  LeanGauge.Matter.nativeArea t k x - LeanGauge.Matter.nativeArea s k x

/-- The area change has both reciprocal field changes and their exact
quadratic cross term. No field is held fixed. -/
theorem area_shift_both_fields {S : Type} (s t : State S) (x : S)
    (k : Fin 3) :
    areaShift s t x k =
      wedge (fun c => t.chi x c - s.chi x c) (s.psi x) k +
      wedge (s.chi x) (fun c => t.psi x c - s.psi x c) k +
      wedge (fun c => t.chi x c - s.chi x c)
        (fun c => t.psi x c - s.psi x c) k := by
  fin_cases k <;>
    simp [areaShift, LeanGauge.Matter.nativeArea, wedge] <;> ring

theorem area_shift_decomp {S : Type} (s t : State S) (x : S) (k : Fin 3) :
    LeanGauge.Matter.nativeArea t k x =
      LeanGauge.Matter.nativeArea s k x + areaShift s t x k := by
  simp [areaShift]

/-- Full-vector current increment on a directed native bond. -/
theorem native_flux_increment {S : Type} (s t : State S) (edge : Bond S) :
    LeanGauge.Matter.flux t edge - LeanGauge.Matter.flux s edge =
      -(edge.weight / 19 ^ 2) *
        ∑ k : Fin 3,
          (LeanGauge.Matter.cross (areaShift s t edge.source k)
            (LeanGauge.Matter.nativeArea s k edge.target) +
           LeanGauge.Matter.cross (LeanGauge.Matter.nativeArea s k edge.source)
            (areaShift s t edge.target k) +
           LeanGauge.Matter.cross (areaShift s t edge.source k)
            (areaShift s t edge.target k)) := by
  simp only [LeanGauge.Matter.flux]
  simp_rw [area_shift_decomp s t edge.source,
    area_shift_decomp s t edge.target]
  simp_rw [cross_expansion]
  simp only [Finset.sum_add_distrib, mul_add]
  ring

/-- Apply the exact identity to the next freely advanced full two-field layer. -/
theorem native_step_flux_increment {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (p s : State S) (bond : E → Bond S) (e : E) :
    LeanGauge.Matter.flux (LeanGauge.advance h bond p s) (bond e) -
      LeanGauge.Matter.flux s (bond e) =
      -( (bond e).weight / 19 ^ 2) *
        ∑ k : Fin 3,
          (LeanGauge.Matter.cross
              (areaShift s (LeanGauge.advance h bond p s) (bond e).source k)
              (LeanGauge.Matter.nativeArea s k (bond e).target) +
           LeanGauge.Matter.cross
              (LeanGauge.Matter.nativeArea s k (bond e).source)
              (areaShift s (LeanGauge.advance h bond p s) (bond e).target k) +
           LeanGauge.Matter.cross
              (areaShift s (LeanGauge.advance h bond p s) (bond e).source k)
              (areaShift s (LeanGauge.advance h bond p s) (bond e).target k)) :=
  native_flux_increment s (LeanGauge.advance h bond p s) (bond e)

/-- Site-local spatial moment of the complete native phase flux. The offset
is an explicit geometry readout; this is not yet mechanical momentum. -/
def directionalPhaseCurrent {S E : Type} [Fintype S] [Fintype E]
    (bond : E → Bond S) (offset : E → Fin 3 → ℝ)
    (s : State S) (site : S) (axis : Fin 3) : ℝ :=
  ∑ e : E,
    LeanGauge.Matter.point site (bond e).source * offset e axis *
      LeanGauge.Matter.flux s (bond e)

/-- The local phase-current moment changes by the sum of the actual live
full-vector directed-bond current changes. -/
theorem directional_phase_current_step {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (p s : State S) (bond : E → Bond S)
    (offset : E → Fin 3 → ℝ) (site : S) (axis : Fin 3) :
    directionalPhaseCurrent bond offset (LeanGauge.advance h bond p s) site axis -
      directionalPhaseCurrent bond offset s site axis =
    ∑ e : E,
      LeanGauge.Matter.point site (bond e).source * offset e axis *
        (LeanGauge.Matter.flux (LeanGauge.advance h bond p s) (bond e) -
         LeanGauge.Matter.flux s (bond e)) := by
  simp [directionalPhaseCurrent, Finset.sum_sub_distrib, mul_sub]

/-- The complete force-derived increment at a site, with the χ and Ψ area
changes left explicit so that a later stress theorem can bound each one. -/
theorem directional_phase_current_force_step {S E : Type} [Fintype S] [Fintype E]
    (h : ℝ) (p s : State S) (bond : E → Bond S)
    (offset : E → Fin 3 → ℝ) (site : S) (axis : Fin 3) :
    directionalPhaseCurrent bond offset (LeanGauge.advance h bond p s) site axis -
      directionalPhaseCurrent bond offset s site axis =
    ∑ e : E,
      LeanGauge.Matter.point site (bond e).source * offset e axis *
        (-( (bond e).weight / 19 ^ 2) *
          ∑ k : Fin 3,
            (LeanGauge.Matter.cross
                (areaShift s (LeanGauge.advance h bond p s) (bond e).source k)
                (LeanGauge.Matter.nativeArea s k (bond e).target) +
             LeanGauge.Matter.cross
                (LeanGauge.Matter.nativeArea s k (bond e).source)
                (areaShift s (LeanGauge.advance h bond p s) (bond e).target k) +
             LeanGauge.Matter.cross
                (areaShift s (LeanGauge.advance h bond p s) (bond e).source k)
                (areaShift s (LeanGauge.advance h bond p s) (bond e).target k))) := by
  rw [directional_phase_current_step]
  apply Finset.sum_congr rfl
  intro e _
  rw [native_step_flux_increment]

end
end FluidComponents
