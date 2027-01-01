/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.TemporalErrorTransfer

/-! Componentwise bounds for the native real pairing in kinematic stress. -/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

def c3PairAbsoluteBound (u v : C3) : ℝ :=
  ∑ j : Fin 3, ‖u j‖ * ‖v j‖

def sitePairAbsoluteBound (u v : SiteVector) : ℝ :=
  c3PairAbsoluteBound u.1 v.1 + c3PairAbsoluteBound u.2 v.2

theorem abs_c3RealPair_le (u v : C3) :
    |c3RealPair u v| ≤ c3PairAbsoluteBound u v := by
  unfold c3RealPair c3PairAbsoluteBound
  calc
    |∑ j : Fin 3, (u j * star (v j)).re| ≤
        ∑ j : Fin 3, |(u j * star (v j)).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 3, ‖u j‖ * ‖v j‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (Complex.abs_re_le_norm _).trans_eq (by simp)

theorem abs_pair_le (u v : SiteVector) :
    |pair u v| ≤ sitePairAbsoluteBound u v := by
  unfold pair sitePairAbsoluteBound
  exact (abs_add_le _ _).trans
    (add_le_add (abs_c3RealPair_le u.1 v.1) (abs_c3RealPair_le u.2 v.2))

/-- A real-pairing difference has one field-error contribution from each
argument. This applies to either endpoint of the native potential link. -/
theorem abs_pair_difference_le (x y X Y : SiteVector) :
    |pair x y - pair X Y| ≤
      sitePairAbsoluteBound (x - X) y +
        sitePairAbsoluteBound X (y - Y) := by
  rw [pair_difference]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_pair_le _ _) (abs_pair_le _ _))

/-- The complete potential-link error exposes the two endpoint-gradient
errors and the two errors in the native directional state. No endpoint is
discarded. -/
theorem abs_potential_link_error_le {S : Type} (g : C19Lattice S)
    (axis : Fin 3) (now ref : State S) (e : C19Edge S) :
    let b := c19Bond g e
    |c19PotentialLink g axis now e - c19PotentialLink g axis ref e| ≤
      sitePairAbsoluteBound
          (endpointGradient now b b.source - endpointGradient ref b b.source)
          (atSite (c19DirectionalState g axis now) b.source) +
      sitePairAbsoluteBound
          (endpointGradient ref b b.source)
          (atSite (c19DirectionalState g axis now) b.source -
            atSite (c19DirectionalState g axis ref) b.source) +
      sitePairAbsoluteBound
          (endpointGradient now b b.target - endpointGradient ref b b.target)
          (atSite (c19DirectionalState g axis now) b.target) +
      sitePairAbsoluteBound
          (endpointGradient ref b b.target)
          (atSite (c19DirectionalState g axis now) b.target -
            atSite (c19DirectionalState g axis ref) b.target) := by
  dsimp only
  let b := c19Bond g e
  let xs := endpointGradient now b b.source
  let xr := endpointGradient ref b b.source
  let ys := atSite (c19DirectionalState g axis now) b.source
  let yr := atSite (c19DirectionalState g axis ref) b.source
  let Xs := endpointGradient now b b.target
  let Xr := endpointGradient ref b b.target
  let Ys := atSite (c19DirectionalState g axis now) b.target
  let Yr := atSite (c19DirectionalState g axis ref) b.target
  change |(pair xs ys + pair Xs Ys) - (pair xr yr + pair Xr Yr)| ≤
      sitePairAbsoluteBound (xs - xr) ys + sitePairAbsoluteBound xr (ys - yr) +
      sitePairAbsoluteBound (Xs - Xr) Ys + sitePairAbsoluteBound Xr (Ys - Yr)
  calc
    |(pair xs ys + pair Xs Ys) - (pair xr yr + pair Xr Yr)| =
        |(pair xs ys - pair xr yr) + (pair Xs Ys - pair Xr Yr)| := by ring
    _ ≤ |pair xs ys - pair xr yr| + |pair Xs Ys - pair Xr Yr| :=
      abs_add_le _ _
    _ ≤ (sitePairAbsoluteBound (xs - xr) ys +
          sitePairAbsoluteBound xr (ys - yr)) +
        (sitePairAbsoluteBound (Xs - Xr) Ys +
          sitePairAbsoluteBound Xr (Ys - Yr)) :=
      add_le_add (abs_pair_difference_le xs ys xr yr)
        (abs_pair_difference_le Xs Ys Xr Yr)
    _ = _ := by ring

private theorem abs_four_sum_le (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  calc
    |a + b + c + d| = |(a + b) + (c + d)| := by abel
    _ ≤ |a + b| + |c + d| := abs_add_le _ _
    _ ≤ (|a| + |b|) + (|c| + |d|) :=
      add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = |a| + |b| + |c| + |d| := by abel

/-- Pointwise component bounds give a uniform bound on the native real
pairing, with six complex components across the two live fields. -/
theorem sitePairAbsoluteBound_le (u v : SiteVector) (M N : ℝ)
    (hM : 0 ≤ M)
    (huΨ : ∀ j : Fin 3, ‖u.1 j‖ ≤ M)
    (hvΨ : ∀ j : Fin 3, ‖v.1 j‖ ≤ N)
    (huχ : ∀ j : Fin 3, ‖u.2 j‖ ≤ M)
    (hvχ : ∀ j : Fin 3, ‖v.2 j‖ ≤ N) :
    sitePairAbsoluteBound u v ≤ 6 * M * N := by
  have single (x y : C3) (hx : ∀ j : Fin 3, ‖x j‖ ≤ M)
      (hy : ∀ j : Fin 3, ‖y j‖ ≤ N) :
      c3PairAbsoluteBound x y ≤ 3 * M * N := by
    unfold c3PairAbsoluteBound
    calc
      (∑ j : Fin 3, ‖x j‖ * ‖y j‖) ≤ ∑ _j : Fin 3, M * N := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul (hx j) (hy j) (norm_nonneg _) hM
      _ = 3 * M * N := by simp; ring
  unfold sitePairAbsoluteBound
  have h1 := single u.1 v.1 huΨ hvΨ
  have h2 := single u.2 v.2 huχ hvχ
  linarith

/-- A quantitative bound for all four terms of the exact native kinematic
stress error. Its first and fourth arguments are temporal increment errors;
they must be bounded at the velocity scale to obtain a uniform limit. -/
theorem abs_kinematic_edge_error_le {S : Type} (g : C19Lattice S)
    (axis : Fin 3) (old now refOld refNow : State S) (e : C19Edge S) :
    |c19KinematicEdge g axis old now e -
      c19KinematicEdge g axis refOld refNow e| ≤
      |directionalCoefficient axis e.2| *
        (sitePairAbsoluteBound
            ((atSite now e.1 - atSite old e.1) -
              (atSite refNow e.1 - atSite refOld e.1))
            (atSite now (g.neighbor e.1 e.2)) +
         sitePairAbsoluteBound
            (atSite refNow e.1 - atSite refOld e.1)
            (atSite now (g.neighbor e.1 e.2) -
              atSite refNow (g.neighbor e.1 e.2)) +
         sitePairAbsoluteBound
            (atSite now e.1 - atSite refNow e.1)
            (atSite now (g.neighbor e.1 e.2) -
              atSite old (g.neighbor e.1 e.2)) +
         sitePairAbsoluteBound
            (atSite refNow e.1)
            ((atSite now (g.neighbor e.1 e.2) -
                atSite old (g.neighbor e.1 e.2)) -
              (atSite refNow (g.neighbor e.1 e.2) -
                atSite refOld (g.neighbor e.1 e.2)))) := by
  rw [kinematic_edge_error_split, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    |pair ((atSite now e.1 - atSite old e.1) -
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
              atSite refOld (g.neighbor e.1 e.2)))| ≤
      |pair ((atSite now e.1 - atSite old e.1) -
            (atSite refNow e.1 - atSite refOld e.1))
          (atSite now (g.neighbor e.1 e.2))| +
      |pair (atSite refNow e.1 - atSite refOld e.1)
          (atSite now (g.neighbor e.1 e.2) -
            atSite refNow (g.neighbor e.1 e.2))| +
      |pair (atSite now e.1 - atSite refNow e.1)
          (atSite now (g.neighbor e.1 e.2) -
            atSite old (g.neighbor e.1 e.2))| +
      |pair (atSite refNow e.1)
          ((atSite now (g.neighbor e.1 e.2) -
              atSite old (g.neighbor e.1 e.2)) -
            (atSite refNow (g.neighbor e.1 e.2) -
              atSite refOld (g.neighbor e.1 e.2)))| := abs_four_sum_le _ _ _ _
    _ ≤ _ := by
      gcongr
      · exact abs_pair_le _ _
      · exact abs_pair_le _ _
      · exact abs_pair_le _ _
      · exact abs_pair_le _ _

/-- The native momentum-link error combines the two-endpoint potential
gradient error and the temporal kinematic error, retaining their exact
timestep factors. This is the link-level tensor budget before a continuum
limit or a moving-profile application. -/
theorem abs_momentum_link_error_le {S : Type}
    (h : ℝ) (hh : h ≠ 0) (g : C19Lattice S)
    (axis : Fin 3) (old now refOld refNow : State S) (e : C19Edge S)
    (P K : ℝ)
    (hpot : |c19PotentialLink g axis now e -
      c19PotentialLink g axis refNow e| ≤ P)
    (hkin : |c19KinematicEdge g axis old now e -
      c19KinematicEdge g axis refOld refNow e| ≤ K) :
    |c19MomentumLink h g axis old now e -
      c19MomentumLink h g axis refOld refNow e| ≤
      |h| * P + K / |h| := by
  have hpos : 0 < |h| := abs_pos.mpr hh
  calc
    |c19MomentumLink h g axis old now e -
        c19MomentumLink h g axis refOld refNow e| =
        |-h * (c19PotentialLink g axis now e -
          c19PotentialLink g axis refNow e) +
          (c19KinematicEdge g axis old now e -
            c19KinematicEdge g axis refOld refNow e) / h| := by
      unfold c19MomentumLink
      ring
    _ ≤ |-h * (c19PotentialLink g axis now e -
          c19PotentialLink g axis refNow e)| +
        |(c19KinematicEdge g axis old now e -
          c19KinematicEdge g axis refOld refNow e) / h| :=
      abs_add_le _ _
    _ = |h| * |c19PotentialLink g axis now e -
          c19PotentialLink g axis refNow e| +
        |c19KinematicEdge g axis old now e -
          c19KinematicEdge g axis refOld refNow e| / |h| := by
      simp [abs_mul, abs_div]
    _ ≤ |h| * P + K / |h| := by
      gcongr

/-- The exact C19 tensor component inherits the native link budget with
its geometric coordinate factor. The remaining task is to supply uniform
field, force and reference bounds for one live moving history. -/
theorem abs_spatial_flux_tensor_error_le {S : Type}
    (h : ℝ) (hh : h ≠ 0) (g : C19Lattice S)
    (a b : Fin 3) (old now refOld refNow : State S) (e : C19Edge S)
    (P K : ℝ)
    (hpot : |c19PotentialLink g a now e -
      c19PotentialLink g a refNow e| ≤ P)
    (hkin : |c19KinematicEdge g a old now e -
      c19KinematicEdge g a refOld refNow e| ≤ K) :
    |c19SpatialFluxTensor h g old now a b e -
      c19SpatialFluxTensor h g refOld refNow a b e| ≤
      |(c19Coord b e.2 : ℝ) / c19LinkLengthSq e.2| *
        (|h| * P + K / |h|) := by
  unfold c19SpatialFluxTensor
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_momentum_link_error_le h hh g a old now refOld refNow e P K hpot hkin)
    (abs_nonneg _)

end
end FluidComponents
