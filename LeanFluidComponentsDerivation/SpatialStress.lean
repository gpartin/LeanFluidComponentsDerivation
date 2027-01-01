/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.C19SpatialMomentum

/-!
The action-derived potential contribution to regional spatial momentum.
Core already separates regional potential work from interface transfer; this
module applies that result to the cube-selected centered spatial direction.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

#check C19Core.CoarseGraining.region_work_eq_variation_add_power
#check C19Core.CoarseGraining.acceleration_eq_neg_gradient

/-- C19's centered, second-moment-normalized spatial direction acting on
both native complex three-component fields. It is a derived readout of a
state, never an independently evolving native field. -/
def c19DirectionalState {S : Type} (g : C19Lattice S)
    (axis : Fin 3) (q : State S) : State S where
  psi i j := ∑ d : C19Neighbor,
    (directionalCoefficient axis d : ℂ) * q.psi (g.neighbor i d) j
  chi i j := ∑ d : C19Neighbor,
    (directionalCoefficient axis d : ℂ) * q.chi (g.neighbor i d) j

theorem directional_state_atSite {S : Type} (g : C19Lattice S)
    (axis : Fin 3) (q : State S) (i : S) :
    atSite (c19DirectionalState g axis q) i =
      ∑ d : C19Neighbor,
        scalePair (directionalCoefficient axis d)
          (atSite q (g.neighbor i d)) := by
  apply Prod.ext <;> funext j <;>
    simp [atSite, c19DirectionalState, scalePair, c3ScaleReal,
      Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

/-- The regional C19 spatial form is exactly work against the derived
directional state, for both native fields. -/
theorem region_spatial_form_eq_directional_work {S : Type} [Fintype S]
    (region : Finset S) (g : C19Lattice S) (axis : Fin 3)
    (q r : State S) :
    c19RegionSpatialForm region g axis q r =
      ∑ i ∈ region, pair (atSite q i)
        (atSite (c19DirectionalState g axis r) i) := by
  classical
  have hsum (x : SiteVector) (f : C19Neighbor → SiteVector)
      (s : Finset C19Neighbor) :
      pair x (∑ d ∈ s, f d) = ∑ d ∈ s, pair x (f d) := by
    induction s using Finset.induction_on with
    | empty => simpa [pair_comm] using pair_zero_left x
    | @insert d s hd ih =>
      simp only [Finset.sum_insert hd]
      rw [show pair x (f d + ∑ a ∈ s, f a) =
        pair (f d + ∑ a ∈ s, f a) x from pair_comm _ _]
      rw [show pair (f d + ∑ a ∈ s, f a) x =
        pair (f d) x + pair (∑ a ∈ s, f a) x from
        (pairing x).map_add _ _]
      rw [pair_comm (f d) x, pair_comm (∑ a ∈ s, f a) x, ih]
  simp_rw [directional_state_atSite]
  simp_rw [show ∀ x : SiteVector, ∀ f : C19Neighbor → SiteVector,
      pair x (∑ d, f d) = ∑ d, pair x (f d) from
      fun x f => by simpa only [Finset.sum_attach] using hsum x f Finset.univ]
  simp_rw [show ∀ x y : SiteVector, ∀ d : C19Neighbor,
      pair x (scalePair (directionalCoefficient axis d) y) =
        directionalCoefficient axis d * pair x y from
      fun x y d => by rw [pair_comm, pair_scale_left, pair_comm]]
  unfold c19RegionSpatialForm
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [Finset.filter_univ_mem]

/-- The complete live force moment is minus the action's regional work in
the cube-derived spatial direction. -/
theorem region_spatial_force_eq_negative_work {S : Type} [Fintype S]
    (region : Finset S) (g : C19Lattice S) (axis : Fin 3)
    (now : State S) :
    c19RegionSpatialForm region g axis
        (LeanGauge.acceleration now (c19Bond g)) now =
      -regionWork region now (c19DirectionalState g axis now) (c19Bond g) := by
  rw [region_spatial_form_eq_directional_work]
  unfold regionWork
  simp_rw [acceleration_eq_neg_gradient now (c19Bond g), pair_neg_left]
  rw [Finset.sum_neg_distrib]

/-- Exact finite-region spatial balance from one V40.5 action and the
synchronous centered update. The last term is the kinetic interface; the
first is the native potential variation under a lattice directional shift;
the second is the action-derived potential interface transfer. A continuum
stress law requires a separate controlled long-wave limit. -/
theorem c19_region_spatial_balance {S : Type} [Fintype S]
    (region : Finset S) (h : ℝ) (hh : h ≠ 0)
    (g : C19Lattice S) (axis : Fin 3) (old now : State S) :
    c19RegionLinkedMomentum region h g axis now
        (LeanGauge.advance h (c19Bond g) old now) -
      c19RegionLinkedMomentum region h g axis old now =
      -h * regionVariation region now (c19DirectionalState g axis now) (c19Bond g) -
      h * outwardPower region now (c19DirectionalState g axis now) (c19Bond g) +
      c19KinematicInterface region g axis old now / h := by
  rw [c19_region_linked_momentum_step region h hh g axis old now]
  rw [region_spatial_force_eq_negative_work]
  rw [region_work_eq_variation_add_power]
  rw [c19_kinematic_interface_exact]
  ring

end
end FluidComponents
