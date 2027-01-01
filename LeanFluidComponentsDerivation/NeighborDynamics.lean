/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.TranslationResidual
public import C19Core.Extensions.CoarseGraining.AreaStability

/-!
Propagation of full native field differences across a C19 bond under the
unchanged centered Ψ–χ update. The recurrence makes the missing force
regularity condition explicit; it does not freeze χ or posit fluid closure.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

#check FluidComponents.advance_atSite
#check C19Core.CoarseGraining.acceleration_eq_neg_gradient
#check C19Core.CoarseGraining.native_vector_force
#check C19Core.CoarseGraining.patchForce_smooth

/-- Difference of both live complex-C3 fields between neighboring sites. -/
def edgeDifference {S : Type} (g : C19Lattice S)
    (q : State S) (i : S) (d : C19Neighbor) : SiteVector :=
  atSite q (g.neighbor i d) - atSite q i

/-- The exact native update transports each neighbor difference by the same
centered rule as the fields, driven by their action-force difference. -/
theorem edge_difference_advance {S : Type} [Fintype S]
    (h : ℝ) (g : C19Lattice S) (old now : State S)
    (i : S) (d : C19Neighbor) :
    edgeDifference g (LeanGauge.advance h (c19Bond g) old now) i d =
      scalePair 2 (edgeDifference g now i d) -
      edgeDifference g old i d +
      scalePair (h ^ 2)
        (edgeDifference g (LeanGauge.acceleration now (c19Bond g)) i d) := by
  unfold edgeDifference
  rw [advance_atSite h old now (c19Bond g) (g.neighbor i d),
    advance_atSite h old now (c19Bond g) i]
  apply Prod.ext <;> funext k <;>
    simp [scalePair, c3ScaleReal, atSite] <;> ring

/-- This is the complete reciprocal V40.5 action gradient at both ends of
the bond. Bounding this force difference is the actual smoothness gate. -/
theorem edge_difference_action_gradient {S : Type} [Fintype S]
    (h : ℝ) (g : C19Lattice S) (old now : State S)
    (i : S) (d : C19Neighbor) :
    edgeDifference g (LeanGauge.advance h (c19Bond g) old now) i d =
      scalePair 2 (edgeDifference g now i d) -
      edgeDifference g old i d -
      scalePair (h ^ 2)
        (siteGradient now (c19Bond g) (g.neighbor i d) -
          siteGradient now (c19Bond g) i) := by
  rw [edge_difference_advance]
  unfold edgeDifference
  rw [acceleration_eq_neg_gradient now (c19Bond g) (g.neighbor i d),
    acceleration_eq_neg_gradient now (c19Bond g) i]
  apply Prod.ext <;> funext k <;>
    simp [scalePair, c3ScaleReal, atSite] <;> ring

private theorem scale_pair_real_smul (a : ℝ) (x : SiteVector) :
    scalePair a x = a • x := by
  apply Prod.ext <;> funext k <;>
    simp [scalePair, c3ScaleReal]

/-- A quantitative edge update: the only source of growth beyond centered
extrapolation is the difference of the complete action forces at its ends. -/
theorem edge_difference_norm_next {S : Type} [Fintype S]
    (h : ℝ) (g : C19Lattice S) (old now : State S)
    (i : S) (d : C19Neighbor) :
    ‖edgeDifference g (LeanGauge.advance h (c19Bond g) old now) i d‖ ≤
      2 * ‖edgeDifference g now i d‖ + ‖edgeDifference g old i d‖ +
        h ^ 2 * ‖siteGradient now (c19Bond g) (g.neighbor i d) -
          siteGradient now (c19Bond g) i‖ := by
  rw [edge_difference_action_gradient]
  simp only [scale_pair_real_smul]
  calc
    ‖(2 : ℝ) • edgeDifference g now i d - edgeDifference g old i d -
        h ^ 2 • (siteGradient now (c19Bond g) (g.neighbor i d) -
          siteGradient now (c19Bond g) i)‖ ≤
      ‖(2 : ℝ) • edgeDifference g now i d - edgeDifference g old i d‖ +
        ‖h ^ 2 • (siteGradient now (c19Bond g) (g.neighbor i d) -
          siteGradient now (c19Bond g) i)‖ := norm_sub_le _ _
    _ ≤ (‖(2 : ℝ) • edgeDifference g now i d‖ +
        ‖edgeDifference g old i d‖) +
        ‖h ^ 2 • (siteGradient now (c19Bond g) (g.neighbor i d) -
          siteGradient now (c19Bond g) i)‖ := by
      exact add_le_add_left
        (norm_sub_le ((2 : ℝ) • edgeDifference g now i d)
          (edgeDifference g old i d)) _
    _ = 2 * ‖edgeDifference g now i d‖ +
        ‖edgeDifference g old i d‖ +
        h ^ 2 * ‖siteGradient now (c19Bond g) (g.neighbor i d) -
          siteGradient now (c19Bond g) i‖ := by
      simp [norm_smul, Real.norm_eq_abs]

/-- On a bounded full Ψ–χ neighborhood, the complete native force has a
site-independent spatial Lipschitz constant. The right side compares the
center and all eighteen corresponding neighbor entries of the two patches. -/
theorem action_force_spatial_lipschitz (M : ℝ) :
    ∃ L ≥ 0, ∀ {S : Type} [Fintype S] (g : C19Lattice S)
      (q : State S) (i : S) (d : C19Neighbor),
      ‖forcePatch g (vectorLayer q) i‖ ≤ M →
      ‖forcePatch g (vectorLayer q) (g.neighbor i d)‖ ≤ M →
      ‖siteGradient q (c19Bond g) (g.neighbor i d) -
        siteGradient q (c19Bond g) i‖ ≤
        L * ‖forcePatch g (vectorLayer q) (g.neighbor i d) -
          forcePatch g (vectorLayer q) i‖ := by
  obtain ⟨K, hK⟩ := patchForce_smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ForcePatch) M) (isCompact_closedBall (0 : ForcePatch) M)
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro S _ g q i d hpi hpj
  have hi : forcePatch g (vectorLayer q) i ∈ Metric.closedBall (0 : ForcePatch) M := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hpi
  have hj : forcePatch g (vectorLayer q) (g.neighbor i d) ∈
      Metric.closedBall (0 : ForcePatch) M := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hpj
  have hf := hK.dist_le_mul _ hj _ hi
  rw [dist_eq_norm,
    ← vectorForce_eq_patch g (vectorLayer q) (g.neighbor i d),
    ← vectorForce_eq_patch g (vectorLayer q) i,
    ← native_vector_force g q] at hf
  simp only [vectorLayer, acceleration_eq_neg_gradient] at hf
  have he :
      -siteGradient q (c19Bond g) (g.neighbor i d) +
        siteGradient q (c19Bond g) i =
      -(siteGradient q (c19Bond g) (g.neighbor i d) -
        siteGradient q (c19Bond g) i) := by abel
  rw [sub_neg_eq_add, he, norm_neg, dist_eq_norm] at hf
  exact hf

/-- A regular cubic neighbor action commutes under two spatial translations.
The generic `C19Lattice` interface supplies reverses but does not assert this. -/
def CommutingNeighbors {S : Type} (g : C19Lattice S) : Prop :=
  ∀ i d e, g.neighbor (g.neighbor i d) e =
    g.neighbor (g.neighbor i e) d

/-- If every live field difference across a C19 bond is at most R, the
complete two-site force-patch difference is at most R on commuting geometry. -/
theorem force_patch_spatial_bound {S : Type} [Fintype S]
    (g : C19Lattice S) (q : State S) (R : ℝ)
    (hc : CommutingNeighbors g)
    (hb : ∀ i d, ‖edgeDifference g q i d‖ ≤ R)
    (i : S) (d : C19Neighbor) :
    ‖forcePatch g (vectorLayer q) (g.neighbor i d) -
      forcePatch g (vectorLayer q) i‖ ≤ R := by
  have hR : 0 ≤ R := (norm_nonneg (edgeDifference g q i d)).trans (hb i d)
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro e
  cases e with
  | none => simpa [forcePatch, vectorLayer, edgeDifference] using hb i d
  | some n =>
      have he := hb (g.neighbor i n) d
      simpa [forcePatch, vectorLayer, edgeDifference, CommutingNeighbors,
        hc i d n] using he

/-- The actual periodic C19 cube has the commuting-neighbor geometry needed
by the spatial estimate. This is not an added dynamical assumption. -/
theorem periodic_c19_commuting (L : ℕ) :
    CommutingNeighbors (periodicC19Geometry L) := by
  intro i d e
  funext axis
  simp only [periodicC19Geometry, periodicC19Neighbor]
  abel

/-- A spatial field-difference bound controls the full live action-force
difference on any amplitude-bounded commuting C19 lattice. -/
theorem action_gradient_from_field_bound (M : ℝ) :
    ∃ L ≥ 0, ∀ {S : Type} [Fintype S] (g : C19Lattice S)
      (q : State S) (R : ℝ),
      CommutingNeighbors g →
      (∀ i, ‖forcePatch g (vectorLayer q) i‖ ≤ M) →
      (∀ i d, ‖edgeDifference g q i d‖ ≤ R) →
      ∀ i d,
      ‖siteGradient q (c19Bond g) (g.neighbor i d) -
        siteGradient q (c19Bond g) i‖ ≤ L * R := by
  obtain ⟨L, hL, hforce⟩ := action_force_spatial_lipschitz M
  refine ⟨L, hL, ?_⟩
  intro S _ g q R hc hM hR i d
  exact (hforce g q i d (hM i) (hM (g.neighbor i d))).trans
    (mul_le_mul_of_nonneg_left (force_patch_spatial_bound g q R hc hR i d) hL)

/-- One full native update now has a closed quantitative spatial estimate.
The current-layer amplitude and field-variation budgets are explicit, so this
does not claim an unproved long-time bootstrap from the initial two layers. -/
theorem edge_difference_bounded_step (M : ℝ) :
    ∃ L ≥ 0, ∀ {S : Type} [Fintype S] (h : ℝ) (g : C19Lattice S)
      (old now : State S) (R : ℝ),
      CommutingNeighbors g →
      (∀ i, ‖forcePatch g (vectorLayer now) i‖ ≤ M) →
      (∀ i d, ‖edgeDifference g now i d‖ ≤ R) →
      ∀ i d,
      ‖edgeDifference g (LeanGauge.advance h (c19Bond g) old now) i d‖ ≤
        2 * ‖edgeDifference g now i d‖ + ‖edgeDifference g old i d‖ +
          h ^ 2 * (L * R) := by
  obtain ⟨L, hL, hforce⟩ := action_gradient_from_field_bound M
  refine ⟨L, hL, ?_⟩
  intro S _ h g old now R hc hM hR i d
  exact (edge_difference_norm_next h g old now i d).trans
    (add_le_add_right
      (mul_le_mul_of_nonneg_left (hforce g now R hc hM hR i d) (sq_nonneg h)) _)

end
end FluidComponents
