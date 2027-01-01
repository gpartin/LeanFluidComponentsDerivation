/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.CenteredMomentum

/-!
The C19 geometry selects a centered directional pairing of two complete
native field layers. Its skew symmetry is proved from reverse bonds; no
continuum translation symmetry is assumed.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

/-- The weight and directional offset of a C19 bond, divided by the exact
second moment twelve. -/
def directionalCoefficient (axis : Fin 3) (d : C19Neighbor) : ℝ :=
  c19Weight d * (c19Coord axis d : ℝ) / 12

theorem directional_coefficient_reverse (axis : Fin 3) (d : C19Neighbor) :
    directionalCoefficient axis (c19Reverse d) =
      -directionalCoefficient axis d := by
  simp [directionalCoefficient, c19_reverse_weight, c19_reverse_coord]
  ring

/-- Full Psi–chi C19 directional pairing of two native layers. -/
def c19SpatialForm {S : Type} [Fintype S] (g : C19Lattice S)
    (axis : Fin 3) (q r : State S) : ℝ :=
  ∑ e : C19Edge S,
    directionalCoefficient axis e.2 *
      pair (atSite q e.1) (atSite r (g.neighbor e.1 e.2))

/-- Every directed bond has a reverse with opposite offset and equal weight.
Thus the C19 directional pairing is exactly skew for arbitrary full fields. -/
theorem c19_spatial_form_skew {S : Type} [Fintype S]
    (g : C19Lattice S) (axis : Fin 3) (q r : State S) :
    c19SpatialForm g axis q r = -c19SpatialForm g axis r q := by
  classical
  unfold c19SpatialForm
  let rev := c19EdgeReverseEquiv g
  have hperm :
      (∑ e : C19Edge S,
        directionalCoefficient axis e.2 *
          pair (atSite q e.1) (atSite r (g.neighbor e.1 e.2))) =
      ∑ e : C19Edge S,
        directionalCoefficient axis (rev e).2 *
          pair (atSite q (rev e).1)
            (atSite r (g.neighbor (rev e).1 (rev e).2)) := by
    symm
    apply Fintype.sum_equiv rev
    intro e
    simp [rev, c19EdgeReverseEquiv, reverseC19Edge,
      g.neighbor_reverse]
  rw [hperm]
  calc
    (∑ e : C19Edge S,
      directionalCoefficient axis (rev e).2 *
        pair (atSite q (rev e).1)
          (atSite r (g.neighbor (rev e).1 (rev e).2))) =
        ∑ e : C19Edge S,
          -(directionalCoefficient axis e.2 *
            pair (atSite r e.1) (atSite q (g.neighbor e.1 e.2))) := by
      apply Finset.sum_congr rfl
      intro e _
      change directionalCoefficient axis (c19Reverse e.2) *
        pair (atSite q (g.neighbor e.1 e.2))
          (atSite r (g.neighbor (g.neighbor e.1 e.2) (c19Reverse e.2))) =
        -(directionalCoefficient axis e.2 *
          pair (atSite r e.1) (atSite q (g.neighbor e.1 e.2)))
      rw [g.neighbor_reverse, directional_coefficient_reverse]
      rw [pair_comm]
      ring
    _ = -∑ e : C19Edge S,
        directionalCoefficient axis e.2 *
          pair (atSite r e.1) (atSite q (g.neighbor e.1 e.2)) := by
      rw [Finset.sum_neg_distrib]

/-- The concrete C19 two-layer candidate mechanical momentum. The denominator
is the native tick, and the bond normalization comes from the C19 second
moment. -/
def c19LinkedMomentum {S : Type} [Fintype S] (h : ℝ)
    (g : C19Lattice S) (axis : Fin 3) (old now : State S) : ℝ :=
  c19SpatialForm g axis now old / h

theorem c19_spatial_form_advance {S : Type} [Fintype S]
    (h : ℝ) (g : C19Lattice S) (axis : Fin 3)
    (old now r : State S) :
    c19SpatialForm g axis (LeanGauge.advance h (c19Bond g) old now) r =
      2 * c19SpatialForm g axis now r -
        c19SpatialForm g axis old r +
        h ^ 2 * c19SpatialForm g axis
          (LeanGauge.acceleration now (c19Bond g)) r := by
  unfold c19SpatialForm
  simp_rw [advance_atSite h old now (c19Bond g)]
  simp_rw [show ∀ x y z : SiteVector, pair (x + y) z = pair x z + pair y z
    from fun x y z => (pairing z).map_add x y]
  simp_rw [show ∀ x y z : SiteVector, pair (x - y) z = pair x z - pair y z
    from fun x y z => (pairing z).map_sub x y]
  simp_rw [pair_scale_left]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have htwice :
      (∑ e : C19Edge S,
        directionalCoefficient axis e.2 *
          (2 * pair (atSite now e.1)
            (atSite r (g.neighbor e.1 e.2)))) =
      2 * ∑ e : C19Edge S,
        directionalCoefficient axis e.2 *
          pair (atSite now e.1) (atSite r (g.neighbor e.1 e.2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hfactor :
      (∑ e : C19Edge S,
        directionalCoefficient axis e.2 *
          (h ^ 2 * pair (atSite (LeanGauge.acceleration now (c19Bond g)) e.1)
            (atSite r (g.neighbor e.1 e.2)))) =
      h ^ 2 * ∑ e : C19Edge S,
        directionalCoefficient axis e.2 *
          pair (atSite (LeanGauge.acceleration now (c19Bond g)) e.1)
            (atSite r (g.neighbor e.1 e.2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [htwice, hfactor]

/-- The exact C19 centered-step momentum balance. No stress or fluid
conservation is inferred from the force moment on the right. -/
theorem c19_linked_momentum_step {S : Type} [Fintype S]
    (h : ℝ) (hh : h ≠ 0) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) :
    c19LinkedMomentum h g axis now
      (LeanGauge.advance h (c19Bond g) old now) -
      c19LinkedMomentum h g axis old now =
      h * c19SpatialForm g axis
        (LeanGauge.acceleration now (c19Bond g)) now := by
  have hself := c19_spatial_form_skew g axis now now
  have hcross := c19_spatial_form_skew g axis old now
  have hzero : c19SpatialForm g axis now now = 0 := by linarith
  unfold c19LinkedMomentum
  rw [c19_spatial_form_advance, hzero, hcross]
  field_simp [hh]
  ring

/-- This exact residual contains the complete local, exterior-area and
chi-spring gradients from the single V40.5 action. -/
def c19TranslationResidual {S : Type} [Fintype S]
    (g : C19Lattice S) (axis : Fin 3) (now : State S) : ℝ :=
  ∑ e : C19Edge S,
    directionalCoefficient axis e.2 *
      pair (siteGradient now (c19Bond g) e.1)
        (atSite now (g.neighbor e.1 e.2))

theorem c19_force_moment_eq_negative_residual {S : Type} [Fintype S]
    (g : C19Lattice S) (axis : Fin 3) (now : State S) :
    c19SpatialForm g axis
        (LeanGauge.acceleration now (c19Bond g)) now =
      -c19TranslationResidual g axis now := by
  unfold c19SpatialForm c19TranslationResidual
  simp_rw [acceleration_eq_neg_gradient now (c19Bond g)]
  simp_rw [pair_neg_left]
  simp only [mul_neg, Finset.sum_neg_distrib]

/-- Exact action-derived C19 momentum identity. A future finite-region
theorem must split this residual into interface stress and lattice pinning. -/
theorem c19_linked_momentum_action_residual {S : Type} [Fintype S]
    (h : ℝ) (hh : h ≠ 0) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) :
    c19LinkedMomentum h g axis now
      (LeanGauge.advance h (c19Bond g) old now) -
      c19LinkedMomentum h g axis old now =
      -h * c19TranslationResidual g axis now := by
  rw [c19_linked_momentum_step h hh g axis old now]
  rw [c19_force_moment_eq_negative_residual]
  ring

/-- The same native pairing with only bonds whose source lies in a chosen
region. Interior cancellation and interface support are separate claims. -/
def c19RegionSpatialForm {S : Type} [Fintype S] (region : Finset S)
    (g : C19Lattice S) (axis : Fin 3) (q r : State S) : ℝ := by
  classical
  exact ∑ e : C19Edge S,
    if e.1 ∈ region then
      directionalCoefficient axis e.2 *
        pair (atSite q e.1) (atSite r (g.neighbor e.1 e.2))
    else 0

def c19RegionLinkedMomentum {S : Type} [Fintype S] (region : Finset S)
    (h : ℝ) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) : ℝ :=
  c19RegionSpatialForm region g axis now old / h

/-- The exact finite-region advance of the native directional pairing. -/
theorem c19_region_spatial_form_advance {S : Type} [Fintype S]
    (region : Finset S) (h : ℝ) (g : C19Lattice S)
    (axis : Fin 3) (old now r : State S) :
    c19RegionSpatialForm region g axis
        (LeanGauge.advance h (c19Bond g) old now) r =
      2 * c19RegionSpatialForm region g axis now r -
        c19RegionSpatialForm region g axis old r +
        h ^ 2 * c19RegionSpatialForm region g axis
          (LeanGauge.acceleration now (c19Bond g)) r := by
  classical
  unfold c19RegionSpatialForm
  simp_rw [advance_atSite h old now (c19Bond g)]
  simp_rw [show ∀ x y z : SiteVector, pair (x + y) z = pair x z + pair y z
    from fun x y z => (pairing z).map_add x y]
  simp_rw [show ∀ x y z : SiteVector, pair (x - y) z = pair x z - pair y z
    from fun x y z => (pairing z).map_sub x y]
  simp_rw [pair_scale_left]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

/-- The unsimplified regional kinematic term. The next gate must prove it is
supported only on the boundary bonds and identify the spatial flux tensor. -/
def c19RegionKinematicResidual {S : Type} [Fintype S]
    (region : Finset S) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) : ℝ :=
  2 * c19RegionSpatialForm region g axis now now -
    c19RegionSpatialForm region g axis old now -
    c19RegionSpatialForm region g axis now old

/-- Exact finite-region one-step balance, with the native force moment and
the as-yet-unidentified boundary term both displayed. -/
theorem c19_region_linked_momentum_step {S : Type} [Fintype S]
    (region : Finset S) (h : ℝ) (hh : h ≠ 0)
    (g : C19Lattice S) (axis : Fin 3) (old now : State S) :
    c19RegionLinkedMomentum region h g axis now
        (LeanGauge.advance h (c19Bond g) old now) -
      c19RegionLinkedMomentum region h g axis old now =
      h * c19RegionSpatialForm region g axis
        (LeanGauge.acceleration now (c19Bond g)) now +
      c19RegionKinematicResidual region g axis old now / h := by
  unfold c19RegionLinkedMomentum c19RegionKinematicResidual
  rw [c19_region_spatial_form_advance]
  field_simp [hh]
  ring

theorem c19_region_form_univ {S : Type} [Fintype S]
    (g : C19Lattice S) (axis : Fin 3) (q r : State S) :
    c19RegionSpatialForm Finset.univ g axis q r =
      c19SpatialForm g axis q r := by
  classical
  simp [c19RegionSpatialForm, c19SpatialForm]

/-- On the whole finite lattice the kinematic term cancels exactly by the
reverse-bond symmetry. This is a nontrivial consistency check for the region
identity, not yet a proof of a local stress tensor. -/
theorem c19_region_kinematic_univ_zero {S : Type} [Fintype S]
    (g : C19Lattice S) (axis : Fin 3) (old now : State S) :
    c19RegionKinematicResidual Finset.univ g axis old now = 0 := by
  unfold c19RegionKinematicResidual
  simp_rw [c19_region_form_univ]
  have hself := c19_spatial_form_skew g axis now now
  have hcross := c19_spatial_form_skew g axis old now
  linarith

/-- A single directed bond's contribution to the regional kinematic term. -/
def c19KinematicEdge {S : Type} (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) (e : C19Edge S) : ℝ :=
  directionalCoefficient axis e.2 *
    (2 * pair (atSite now e.1) (atSite now (g.neighbor e.1 e.2)) -
      pair (atSite old e.1) (atSite now (g.neighbor e.1 e.2)) -
      pair (atSite now e.1) (atSite old (g.neighbor e.1 e.2)))

theorem c19_kinematic_edge_reverse {S : Type}
    (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) (e : C19Edge S) :
    c19KinematicEdge g axis old now (reverseC19Edge g e) =
      -c19KinematicEdge g axis old now e := by
  unfold c19KinematicEdge
  simp only [reverseC19Edge, g.neighbor_reverse,
    directional_coefficient_reverse]
  rw [pair_comm (atSite now (g.neighbor e.1 e.2)) (atSite now e.1)]
  rw [pair_comm (atSite old (g.neighbor e.1 e.2)) (atSite now e.1)]
  rw [pair_comm (atSite now (g.neighbor e.1 e.2)) (atSite old e.1)]
  ring

/-- The finite-region kinematic residual is a sum of antisymmetric directed
bond contributions. -/
theorem c19_region_kinematic_eq_edge_sum {S : Type} [Fintype S]
    [DecidableEq S]
    (region : Finset S) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) :
    c19RegionKinematicResidual region g axis old now =
      ∑ e : C19Edge S,
        if e.1 ∈ region then c19KinematicEdge g axis old now e else 0 := by
  classical
  unfold c19RegionKinematicResidual c19RegionSpatialForm c19KinematicEdge
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

/-- Region membership as a real indicator, used to display only crossing
directed bonds in the interface term. -/
def regionIndicator {S : Type} (region : Finset S) (i : S) : ℝ := by
  classical
  exact if i ∈ region then 1 else 0

/-- The interface part of the exact two-layer kinetic spatial transfer.
The factor one half compensates for both orientations of every C19 bond. -/
def c19KinematicInterface {S : Type} [Fintype S]
    (region : Finset S) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) : ℝ :=
  (1 / 2 : ℝ) * ∑ e : C19Edge S,
    (regionIndicator region e.1 -
      regionIndicator region (g.neighbor e.1 e.2)) *
        c19KinematicEdge g axis old now e

theorem c19_kinematic_interface_exact {S : Type} [Fintype S]
    (region : Finset S) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) :
    c19RegionKinematicResidual region g axis old now =
      c19KinematicInterface region g axis old now := by
  classical
  have htarget :
      (∑ e : C19Edge S,
        regionIndicator region (g.neighbor e.1 e.2) *
          c19KinematicEdge g axis old now e) =
      -(∑ e : C19Edge S,
        regionIndicator region e.1 *
          c19KinematicEdge g axis old now e) := by
    let rev := c19EdgeReverseEquiv g
    have hperm :
        (∑ e : C19Edge S,
          regionIndicator region (g.neighbor e.1 e.2) *
            c19KinematicEdge g axis old now e) =
        ∑ e : C19Edge S,
          regionIndicator region (g.neighbor (rev e).1 (rev e).2) *
            c19KinematicEdge g axis old now (rev e) := by
      symm
      apply Fintype.sum_equiv rev
      intro e
      simp [rev, c19EdgeReverseEquiv, reverseC19Edge,
        g.neighbor_reverse]
    rw [hperm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    change regionIndicator region
        (g.neighbor (g.neighbor e.1 e.2) (c19Reverse e.2)) *
          c19KinematicEdge g axis old now (reverseC19Edge g e) =
        -(regionIndicator region e.1 *
          c19KinematicEdge g axis old now e)
    rw [g.neighbor_reverse, c19_kinematic_edge_reverse]
    ring
  rw [c19_region_kinematic_eq_edge_sum]
  unfold c19KinematicInterface
  have hsource :
      (∑ e : C19Edge S,
        if e.1 ∈ region then c19KinematicEdge g axis old now e else 0) =
      ∑ e : C19Edge S,
        regionIndicator region e.1 * c19KinematicEdge g axis old now e := by
    apply Finset.sum_congr rfl
    intro e _
    simp [regionIndicator]
  rw [hsource]
  simp only [sub_mul, Finset.sum_sub_distrib, htarget]
  ring

end
end FluidComponents
