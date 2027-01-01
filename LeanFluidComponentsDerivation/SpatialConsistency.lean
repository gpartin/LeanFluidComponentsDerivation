/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.SpatialStress

/-!
Exact consistency of the action-derived C19 spatial readout on locally
affine profiles. This is a geometry check, not a continuum fluid closure.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

/-- The centered C19 direction annihilates a constant site value. -/
theorem directional_coefficient_sum_zero (axis : Fin 3) :
    (∑ d : C19Neighbor, directionalCoefficient axis d) = 0 := by
  fin_cases axis <;>
    norm_num [directionalCoefficient, c19Weight, c19Coord, Fin.sum_univ_succ]

/-- The C19 second moment selects the requested coordinate direction. -/
theorem directional_coefficient_coordinate (axis other : Fin 3) :
    (∑ d : C19Neighbor,
      directionalCoefficient axis d * (c19Coord other d : ℝ)) =
        if axis = other then 1 else 0 := by
  have hcast :
      (∑ d : C19Neighbor,
        (c19IntegerWeight d : ℝ) * (c19Coord axis d : ℝ) *
          (c19Coord other d : ℝ)) = (c19SecondMoment axis other : ℝ) := by
    simp [c19SecondMoment, Int.cast_sum, Int.cast_mul]
  calc
    (∑ d : C19Neighbor,
      directionalCoefficient axis d * (c19Coord other d : ℝ)) =
        (∑ d : C19Neighbor,
          (c19IntegerWeight d : ℝ) * (c19Coord axis d : ℝ) *
            (c19Coord other d : ℝ)) / 12 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro d _
          rw [directionalCoefficient, c19_weight_is_integer_weight]
          ring
    _ = (c19SecondMoment axis other : ℝ) / 12 := by rw [hcast]
    _ = if axis = other then 1 else 0 := by
      rw [c19_second_moment_isotropic]
      split_ifs <;> norm_num

/-- The C19 rule returns the slope of any affine neighborhood sample. -/
theorem directional_affine_formula (axis : Fin 3) (base : ℝ)
    (slope : Fin 3 → ℝ) :
    (∑ d : C19Neighbor, directionalCoefficient axis d *
      (base + ∑ b : Fin 3, slope b * (c19Coord b d : ℝ))) =
        slope axis := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hconstant :
      (∑ d : C19Neighbor, directionalCoefficient axis d * base) = 0 := by
    rw [← Finset.sum_mul]
    rw [directional_coefficient_sum_zero]
    ring
  rw [hconstant, zero_add]
  calc
    (∑ d : C19Neighbor,
      directionalCoefficient axis d *
        ∑ b : Fin 3, slope b * (c19Coord b d : ℝ)) =
      ∑ b : Fin 3, ∑ d : C19Neighbor,
        directionalCoefficient axis d *
          (slope b * (c19Coord b d : ℝ)) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
    _ = ∑ b : Fin 3, slope b *
      (∑ d : C19Neighbor,
        directionalCoefficient axis d * (c19Coord b d : ℝ)) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
    _ = slope axis := by
      simp [directional_coefficient_coordinate]

/-- A locally affine scalar profile has exactly its declared axis slope. -/
theorem directional_affine_scalar {S : Type} (g : C19Lattice S)
    (axis : Fin 3) (f : S → ℝ) (i : S) (slope : Fin 3 → ℝ)
    (hlocal : ∀ d : C19Neighbor,
      f (g.neighbor i d) = f i +
        ∑ b : Fin 3, slope b * (c19Coord b d : ℝ)) :
    (∑ d : C19Neighbor, directionalCoefficient axis d *
      f (g.neighbor i d)) = slope axis := by
  simp_rw [hlocal]
  exact directional_affine_formula axis (f i) slope

/-- The absolute directional weights sum to one on each cubic axis. -/
theorem directional_abs_coefficient_sum_one (axis : Fin 3) :
    (∑ d : C19Neighbor, |directionalCoefficient axis d|) = 1 := by
  fin_cases axis <;>
    norm_num [directionalCoefficient, c19Weight, c19Coord, Fin.sum_univ_succ]

/-- An approximate local affine neighborhood gives the same maximum error
bound on its derived spatial direction. No continuum or dynamic assumption is
used: a smooth-profile Taylor estimate can supply the input bound later. -/
theorem directional_affine_error {S : Type} (g : C19Lattice S)
    (axis : Fin 3) (f : S → ℝ) (i : S) (slope : Fin 3 → ℝ)
    (E : ℝ)
    (hlocal : ∀ d : C19Neighbor,
      |f (g.neighbor i d) -
        (f i + ∑ b : Fin 3, slope b * (c19Coord b d : ℝ))| ≤ E) :
    |(∑ d : C19Neighbor, directionalCoefficient axis d *
      f (g.neighbor i d)) - slope axis| ≤ E := by
  let affine : C19Neighbor → ℝ := fun d =>
    f i + ∑ b : Fin 3, slope b * (c19Coord b d : ℝ)
  have ha : (∑ d : C19Neighbor,
      directionalCoefficient axis d * affine d) = slope axis := by
    exact directional_affine_formula axis (f i) slope
  rw [← ha, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    |∑ d : C19Neighbor,
      directionalCoefficient axis d * (f (g.neighbor i d) - affine d)| ≤
      ∑ d : C19Neighbor,
        |directionalCoefficient axis d *
          (f (g.neighbor i d) - affine d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d : C19Neighbor, |directionalCoefficient axis d| * E := by
      apply Finset.sum_le_sum
      intro d _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hlocal d) (abs_nonneg _)
    _ = E := by
      rw [← Finset.sum_mul, directional_abs_coefficient_sum_one]
      ring

end
end FluidComponents
