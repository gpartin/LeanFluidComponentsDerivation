/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.InternalBasisSymmetry

/-! Joint matter/regulator error transfer into the exterior-area bond. -/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

theorem scalar_area_error (c p C P : ℂ) :
    ‖c * p - C * P‖ ≤ ‖c - C‖ * ‖p‖ + ‖C‖ * ‖p - P‖ := by
  calc
    ‖c * p - C * P‖ = ‖(c - C) * p + C * (p - P)‖ := by ring_nf
    _ ≤ ‖(c - C) * p‖ + ‖C * (p - P)‖ := norm_add_le _ _
    _ = ‖c - C‖ * ‖p‖ + ‖C‖ * ‖p - P‖ := by simp

theorem scalar_area_bond_error {S : Type} (neighbor : S → S)
    (p c P C : S → ℂ) (i : S) :
    ‖(c (neighbor i) * p (neighbor i) - c i * p i) -
      (C (neighbor i) * P (neighbor i) - C i * P i)‖ ≤
      (‖c (neighbor i) - C (neighbor i)‖ * ‖p (neighbor i)‖ +
        ‖C (neighbor i)‖ * ‖p (neighbor i) - P (neighbor i)‖) +
      (‖c i - C i‖ * ‖p i‖ + ‖C i‖ * ‖p i - P i‖) := by
  have h := norm_sub_le
    (c (neighbor i) * p (neighbor i) - C (neighbor i) * P (neighbor i))
    (c i * p i - C i * P i)
  convert h.trans (add_le_add (scalar_area_error _ _ _ _)
    (scalar_area_error _ _ _ _)) using 1; ring_nf

/-- A uniform live-field error and a uniform reference amplitude control
every C19 area-bond error. This is the estimate needed before squaring the
bond in the native action stress. -/
theorem scalar_area_bond_error_of_uniform {S : Type} (neighbor : S → S)
    (p c P C : S → ℂ) (i : S) (matterCap chiCap matterError chiError : ℝ)
    (hC : 0 ≤ chiCap) (heC : 0 ≤ chiError)
    (hp : ∀ j, ‖p j‖ ≤ matterCap)
    (hχ : ∀ j, ‖C j‖ ≤ chiCap)
    (hmp : ∀ j, ‖p j - P j‖ ≤ matterError)
    (hmc : ∀ j, ‖c j - C j‖ ≤ chiError) :
    ‖(c (neighbor i) * p (neighbor i) - c i * p i) -
      (C (neighbor i) * P (neighbor i) - C i * P i)‖ ≤
      2 * (chiError * matterCap + chiCap * matterError) := by
  have point (j : S) :
      ‖c j - C j‖ * ‖p j‖ + ‖C j‖ * ‖p j - P j‖ ≤
        chiError * matterCap + chiCap * matterError := by
    have hleft := mul_le_mul (hmc j) (hp j) (norm_nonneg _) heC
    have hright := mul_le_mul (hχ j) (hmp j) (norm_nonneg _) hC
    linarith
  have hb := scalar_area_bond_error neighbor p c P C i
  have h1 := point (neighbor i)
  have h2 := point i
  linarith

theorem norm_sq_difference_le (u v : ℂ) :
    |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := by
  have h := abs_norm_sub_norm_le u v
  have hp : 0 ≤ ‖u‖ + ‖v‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hfactor : ‖u‖ ^ 2 - ‖v‖ ^ 2 =
      (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) := by ring
  calc
    |‖u‖ ^ 2 - ‖v‖ ^ 2| = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := by
      rw [hfactor, abs_mul, abs_of_nonneg hp]
    _ ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := mul_le_mul_of_nonneg_right h hp

/-- Once both area-bond amplitudes are bounded, the same joint-field
estimate controls the squared bond energy in the native potential. -/
theorem scalar_area_bond_energy_error {S : Type} (neighbor : S → S)
    (p c P C : S → ℂ) (i : S) (matterCap chiCap matterError chiError : ℝ)
    (hC : 0 ≤ chiCap) (heC : 0 ≤ chiError)
    (hp : ∀ j, ‖p j‖ ≤ matterCap)
    (hχ : ∀ j, ‖C j‖ ≤ chiCap)
    (hmp : ∀ j, ‖p j - P j‖ ≤ matterError)
    (hmc : ∀ j, ‖c j - C j‖ ≤ chiError)
    (liveBondCap refBondCap : ℝ)
    (hLive : ‖c (neighbor i) * p (neighbor i) - c i * p i‖ ≤ liveBondCap)
    (hRef : ‖C (neighbor i) * P (neighbor i) - C i * P i‖ ≤ refBondCap) :
    |‖c (neighbor i) * p (neighbor i) - c i * p i‖ ^ 2 -
      ‖C (neighbor i) * P (neighbor i) - C i * P i‖ ^ 2| ≤
      2 * (chiError * matterCap + chiCap * matterError) *
        (liveBondCap + refBondCap) := by
  have hsum : 0 ≤ liveBondCap + refBondCap := by
    have h₁ := norm_nonneg (c (neighbor i) * p (neighbor i) - c i * p i)
    have h₂ := norm_nonneg (C (neighbor i) * P (neighbor i) - C i * P i)
    linarith
  have h1 := norm_sq_difference_le
    (c (neighbor i) * p (neighbor i) - c i * p i)
    (C (neighbor i) * P (neighbor i) - C i * P i)
  have h2 := scalar_area_bond_error_of_uniform neighbor p c P C i
    matterCap chiCap matterError chiError hC heC hp hχ hmp hmc
  have h3 :
      ‖c (neighbor i) * p (neighbor i) - c i * p i‖ +
      ‖C (neighbor i) * P (neighbor i) - C i * P i‖ ≤
      liveBondCap + refBondCap := add_le_add hLive hRef
  have herror : 0 ≤ 2 * (chiError * matterCap + chiCap * matterError) := by
    have hn := norm_nonneg ((c (neighbor i) * p (neighbor i) - c i * p i) -
      (C (neighbor i) * P (neighbor i) - C i * P i))
    linarith
  calc
    _ ≤ ‖(c (neighbor i) * p (neighbor i) - c i * p i) -
        (C (neighbor i) * P (neighbor i) - C i * P i)‖ *
        (‖c (neighbor i) * p (neighbor i) - c i * p i‖ +
          ‖C (neighbor i) * P (neighbor i) - C i * P i‖) := h1
    _ ≤ 2 * (chiError * matterCap + chiCap * matterError) *
        (‖c (neighbor i) * p (neighbor i) - c i * p i‖ +
          ‖C (neighbor i) * P (neighbor i) - C i * P i‖) :=
      mul_le_mul_of_nonneg_right h2 (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 herror

/-- The direct native chi spring uses the same pair of endpoints. -/
theorem scalar_chi_bond_error {S : Type} (neighbor : S → S)
    (c C : S → ℂ) (i : S) (chiError : ℝ)
    (hmc : ∀ j, ‖c j - C j‖ ≤ chiError) :
    ‖(c (neighbor i) - c i) - (C (neighbor i) - C i)‖ ≤
      2 * chiError := by
  have h := norm_sub_le (c (neighbor i) - C (neighbor i)) (c i - C i)
  have h1 := hmc (neighbor i)
  have h2 := hmc i
  convert h.trans (add_le_add h1 h2) using 1 <;> ring

theorem scalar_chi_bond_energy_error {S : Type} (neighbor : S → S)
    (c C : S → ℂ) (i : S) (chiError liveBondCap refBondCap : ℝ)
    (he : 0 ≤ chiError)
    (hmc : ∀ j, ‖c j - C j‖ ≤ chiError)
    (hLive : ‖c (neighbor i) - c i‖ ≤ liveBondCap)
    (hRef : ‖C (neighbor i) - C i‖ ≤ refBondCap) :
    |‖c (neighbor i) - c i‖ ^ 2 - ‖C (neighbor i) - C i‖ ^ 2| ≤
      2 * chiError * (liveBondCap + refBondCap) := by
  have h1 := norm_sq_difference_le (c (neighbor i) - c i) (C (neighbor i) - C i)
  have h2 := scalar_chi_bond_error neighbor c C i chiError hmc
  have h3 : ‖c (neighbor i) - c i‖ + ‖C (neighbor i) - C i‖ ≤
      liveBondCap + refBondCap := add_le_add hLive hRef
  calc
    _ ≤ ‖(c (neighbor i) - c i) - (C (neighbor i) - C i)‖ *
        (‖c (neighbor i) - c i‖ + ‖C (neighbor i) - C i‖) := h1
    _ ≤ 2 * chiError *
        (‖c (neighbor i) - c i‖ + ‖C (neighbor i) - C i‖) :=
      mul_le_mul_of_nonneg_right h2 (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The native stress contains a time difference divided by the step size.
Consequently, pointwise position tracking alone does not supply a uniform
stress-error bound as the step tends to zero. -/
theorem kinematic_edge_velocity_split {S : Type} (g : C19Lattice S)
    (axis : Fin 3) (old now : State S) (e : C19Edge S) :
    c19KinematicEdge g axis old now e =
      directionalCoefficient axis e.2 *
        (pair (atSite now e.1 - atSite old e.1)
          (atSite now (g.neighbor e.1 e.2)) +
         pair (atSite now e.1)
          (atSite now (g.neighbor e.1 e.2) -
            atSite old (g.neighbor e.1 e.2))) := by
  have left (x y z : SiteVector) :
      pair (x - y) z = pair x z - pair y z := by
    exact (pairing z).map_sub x y
  have right (x y z : SiteVector) :
      pair x (y - z) = pair x y - pair x z := by
    rw [pair_comm, left, pair_comm y x, pair_comm z x]
  unfold c19KinematicEdge
  rw [left, right]
  ring

theorem pair_difference (x y X Y : SiteVector) :
    pair x y - pair X Y = pair (x - X) y + pair X (y - Y) := by
  have left : pair (x - X) y = pair x y - pair X y :=
    (pairing y).map_sub x X
  have right : pair X (y - Y) = pair X y - pair X Y := by
    calc
      pair X (y - Y) = pair (y - Y) X := pair_comm _ _
      _ = pair y X - pair Y X := (pairing X).map_sub y Y
      _ = pair X y - pair X Y := by rw [pair_comm y X, pair_comm Y X]
  rw [left, right]
  ring

/-- Exact kinematic-stress error. The first and third terms require a bound
on the *difference of temporal increments*, not merely on either field's
position error. -/
theorem kinematic_edge_error_split {S : Type} (g : C19Lattice S)
    (axis : Fin 3) (old now refOld refNow : State S) (e : C19Edge S) :
    c19KinematicEdge g axis old now e -
      c19KinematicEdge g axis refOld refNow e =
      directionalCoefficient axis e.2 *
        (pair ((atSite now e.1 - atSite old e.1) -
            (atSite refNow e.1 - atSite refOld e.1))
          (atSite now (g.neighbor e.1 e.2)) +
         pair (atSite refNow e.1 - atSite refOld e.1)
          (atSite now (g.neighbor e.1 e.2) -
            atSite refNow (g.neighbor e.1 e.2)) +
         pair (atSite now e.1 - atSite refNow e.1)
          (atSite now (g.neighbor e.1 e.2) -
            atSite old (g.neighbor e.1 e.2)) +
         pair (atSite refNow e.1)
          ((atSite now (g.neighbor e.1 e.2) -
              atSite old (g.neighbor e.1 e.2)) -
           (atSite refNow (g.neighbor e.1 e.2) -
              atSite refOld (g.neighbor e.1 e.2)))) := by
  rw [kinematic_edge_velocity_split, kinematic_edge_velocity_split]
  rw [← mul_sub]
  congr 1
  have h1 := pair_difference
    (atSite now e.1 - atSite old e.1)
    (atSite now (g.neighbor e.1 e.2))
    (atSite refNow e.1 - atSite refOld e.1)
    (atSite refNow (g.neighbor e.1 e.2))
  have h2 := pair_difference
    (atSite now e.1)
    (atSite now (g.neighbor e.1 e.2) - atSite old (g.neighbor e.1 e.2))
    (atSite refNow e.1)
    (atSite refNow (g.neighbor e.1 e.2) - atSite refOld (g.neighbor e.1 e.2))
  linear_combination h1 + h2

end
end FluidComponents
