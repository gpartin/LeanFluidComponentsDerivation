/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.ShiftStability
public import LeanFluidComponentsDerivation.SpatialStress

/-!
An exact link-resolved spatial flux for the finite-region two-field momentum
balance. The first index is the momentum direction; the second is a cube
coordinate direction. It is a discrete action readout, not a constitutive
fluid stress or a continuum-limit theorem.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

/-- Endpoint work carried by one directed C19 bond in the selected spatial
momentum direction. Both native field families enter the endpoint gradient. -/
def c19PotentialLink {S : Type} [Fintype S]
    (g : C19Lattice S) (axis : Fin 3) (now : State S)
    (e : C19Edge S) : ℝ :=
  let b := c19Bond g e
  pair (endpointGradient now b b.source)
    (atSite (c19DirectionalState g axis now) b.source) +
  pair (endpointGradient now b b.target)
    (atSite (c19DirectionalState g axis now) b.target)

/-- Exact directed-link contribution to one centered momentum increment. -/
def c19MomentumLink {S : Type} [Fintype S]
    (h : ℝ) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) (e : C19Edge S) : ℝ :=
  -h * c19PotentialLink g axis now e +
    c19KinematicEdge g axis old now e / h

/-- Regional link transfer, with the factor one-half compensating for the
two directed presentations of each physical C19 bond. -/
def c19MomentumBoundary {S : Type} [Fintype S]
    (region : Finset S) (h : ℝ) (g : C19Lattice S)
    (axis : Fin 3) (old now : State S) : ℝ :=
  (1 / 2 : ℝ) * ∑ e : C19Edge S,
    (regionIndicator region e.1 -
      regionIndicator region (g.neighbor e.1 e.2)) *
        c19MomentumLink h g axis old now e

theorem momentum_boundary_eq_interfaces {S : Type} [Fintype S]
    (region : Finset S) (h : ℝ) (g : C19Lattice S)
    (axis : Fin 3) (old now : State S) :
    c19MomentumBoundary region h g axis old now =
      -h * outwardPower region now (c19DirectionalState g axis now)
        (c19Bond g) +
      c19KinematicInterface region g axis old now / h := by
  unfold c19MomentumBoundary c19MomentumLink c19PotentialLink
    outwardPower c19KinematicInterface
  simp only [c19Bond, indicator, regionIndicator, div_eq_mul_inv,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : e.1 ∈ region <;>
    by_cases ht : g.neighbor e.1 e.2 ∈ region <;>
    simp only [hs, ht, ite_true, ite_false] <;> ring

/-- Exact finite-region balance with the potential pinning term and one
explicit C19 boundary-link transfer. -/
theorem c19_region_balance_with_link_flux {S : Type} [Fintype S]
    (region : Finset S) (h : ℝ) (hh : h ≠ 0)
    (g : C19Lattice S) (axis : Fin 3) (old now : State S) :
    c19RegionLinkedMomentum region h g axis now
        (LeanGauge.advance h (c19Bond g) old now) -
      c19RegionLinkedMomentum region h g axis old now =
      -h * regionVariation region now (c19DirectionalState g axis now)
        (c19Bond g) +
      c19MomentumBoundary region h g axis old now := by
  rw [c19_region_spatial_balance region h hh g axis old now,
    momentum_boundary_eq_interfaces]
  ring

/-- A C19 link has squared lattice-coordinate length one or two. -/
def c19LinkLengthSq (d : C19Neighbor) : ℝ :=
  ∑ b : Fin 3, (c19Coord b d : ℝ) ^ 2

theorem c19_link_length_sq_ne_zero (d : C19Neighbor) :
    c19LinkLengthSq d ≠ 0 := by
  fin_cases d <;> norm_num [c19LinkLengthSq, Fin.sum_univ_three, c19Coord]

/-- Three-by-three spatial flux readout on a C19 link: a is momentum
direction and b is coordinate transport direction. The link length factor
splits diagonal bonds without assigning an extra field to a cube. -/
def c19SpatialFluxTensor {S : Type} [Fintype S]
    (h : ℝ) (g : C19Lattice S) (old now : State S)
    (a b : Fin 3) (e : C19Edge S) : ℝ :=
  (c19Coord b e.2 : ℝ) / c19LinkLengthSq e.2 *
    c19MomentumLink h g a old now e

theorem c19_tensor_link_contraction {S : Type} [Fintype S]
    (h : ℝ) (g : C19Lattice S) (old now : State S)
    (a : Fin 3) (e : C19Edge S) :
    (∑ b : Fin 3, (c19Coord b e.2 : ℝ) *
      c19SpatialFluxTensor h g old now a b e) =
      c19MomentumLink h g a old now e := by
  unfold c19SpatialFluxTensor
  have hz := c19_link_length_sq_ne_zero e.2
  have hs : (∑ b : Fin 3, (c19Coord b e.2 : ℝ) *
      ((c19Coord b e.2 : ℝ) / c19LinkLengthSq e.2)) = 1 := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    have hn : (∑ b : Fin 3, (c19Coord b e.2 : ℝ) *
      (c19Coord b e.2 : ℝ)) = c19LinkLengthSq e.2 := by
      simp [c19LinkLengthSq, pow_two]
    rw [hn, div_self hz]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  rw [hs, one_mul]

theorem c19_boundary_tensor_contraction {S : Type} [Fintype S]
    (region : Finset S) (h : ℝ) (g : C19Lattice S)
    (axis : Fin 3) (old now : State S) :
    c19MomentumBoundary region h g axis old now =
      (1 / 2 : ℝ) * ∑ e : C19Edge S,
        (regionIndicator region e.1 -
          regionIndicator region (g.neighbor e.1 e.2)) *
          (∑ b : Fin 3, (c19Coord b e.2 : ℝ) *
            c19SpatialFluxTensor h g old now axis b e) := by
  unfold c19MomentumBoundary
  simp_rw [c19_tensor_link_contraction]

/-- Complete exact Stage 2 regional momentum balance expressed through the
three-by-three link tensor, with lattice pinning retained as a separate
potential variation. -/
theorem c19_region_balance_with_tensor {S : Type} [Fintype S]
    (region : Finset S) (h : ℝ) (hh : h ≠ 0)
    (g : C19Lattice S) (axis : Fin 3) (old now : State S) :
    c19RegionLinkedMomentum region h g axis now
        (LeanGauge.advance h (c19Bond g) old now) -
      c19RegionLinkedMomentum region h g axis old now =
      -h * regionVariation region now (c19DirectionalState g axis now)
        (c19Bond g) +
      (1 / 2 : ℝ) * ∑ e : C19Edge S,
        (regionIndicator region e.1 -
          regionIndicator region (g.neighbor e.1 e.2)) *
          (∑ b : Fin 3, (c19Coord b e.2 : ℝ) *
            c19SpatialFluxTensor h g old now axis b e) := by
  rw [c19_region_balance_with_link_flux region h hh g axis old now,
    c19_boundary_tensor_contraction]

theorem c19_momentum_boundary_univ_zero {S : Type} [Fintype S]
    (h : ℝ) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) :
    c19MomentumBoundary Finset.univ h g axis old now = 0 := by
  simp [c19MomentumBoundary, regionIndicator]

/-- The link transfer changes sign when the observed region is replaced by
its complement. This is the finite-region antisymmetry, not a viscosity law. -/
theorem c19_momentum_boundary_compl {S : Type} [Fintype S] [DecidableEq S]
    (region : Finset S) (h : ℝ) (g : C19Lattice S)
    (axis : Fin 3) (old now : State S) :
    c19MomentumBoundary (Finset.univ \ region) h g axis old now =
      -c19MomentumBoundary region h g axis old now := by
  classical
  unfold c19MomentumBoundary
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [regionIndicator, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases hs : e.1 ∈ region <;>
    by_cases ht : g.neighbor e.1 e.2 ∈ region <;>
    simp [hs, ht]

end
end FluidComponents
