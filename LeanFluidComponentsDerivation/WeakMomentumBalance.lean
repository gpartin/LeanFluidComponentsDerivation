/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.StressPairBound

/-! Exact weak form of the native C19 spatial momentum balance. -/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

theorem weighted_singleton_indicator {S : Type} [Fintype S]
    [DecidableEq S] (test : S → ℝ) (j : S) :
    (∑ i : S, test i * regionIndicator ({i} : Finset S) j) = test j := by
  simp [regionIndicator]

private theorem exchange_weighted_sums {A B : Type} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : A → B → ℝ) (w : B → ℝ) (c : ℝ) :
    (∑ i : A, u i * (c * ∑ e : B, v i e * w e)) =
      c * ∑ e : B, (∑ i : A, u i * v i e) * w e := by
  calc
    (∑ i : A, u i * (c * ∑ e : B, v i e * w e)) =
        c * ∑ i : A, ∑ e : B, (u i * v i e) * w e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      calc
        u i * (c * ∑ e : B, v i e * w e) =
            (c * u i) * ∑ e : B, v i e * w e := by ring
        _ = ∑ e : B, (c * u i) * (v i e * w e) := by rw [Finset.mul_sum]
        _ = ∑ e : B, c * ((u i * v i e) * w e) := by
          apply Finset.sum_congr rfl
          intro e _
          ring
        _ = c * ∑ e : B, (u i * v i e) * w e := by rw [Finset.mul_sum]
    _ = c * ∑ e : B, ∑ i : A, (u i * v i e) * w e := by
      rw [Finset.sum_comm]
    _ = c * ∑ e : B, (∑ i : A, u i * v i e) * w e := by
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_mul]

/-- Testing singleton regional fluxes against any real test function
produces the expected difference of the test function across each native
C19 link. This is an exact algebraic weak-form bridge, with no trajectory or
continuum equation assumed. -/
theorem weighted_singleton_boundary {S : Type} [Fintype S] [DecidableEq S]
    (test : S → ℝ) (h : ℝ) (g : C19Lattice S)
    (axis : Fin 3) (old now : State S) :
    (∑ i : S, test i *
      c19MomentumBoundary ({i} : Finset S) h g axis old now) =
      (1 / 2 : ℝ) * ∑ e : C19Edge S,
        (test e.1 - test (g.neighbor e.1 e.2)) *
          c19MomentumLink h g axis old now e := by
  classical
  unfold c19MomentumBoundary
  calc
    (∑ i : S, test i *
      ((1 / 2 : ℝ) * ∑ e : C19Edge S,
        (regionIndicator ({i} : Finset S) e.1 -
          regionIndicator ({i} : Finset S) (g.neighbor e.1 e.2)) *
            c19MomentumLink h g axis old now e)) =
      (1 / 2 : ℝ) * ∑ e : C19Edge S,
        (∑ i : S, test i *
          (regionIndicator ({i} : Finset S) e.1 -
            regionIndicator ({i} : Finset S) (g.neighbor e.1 e.2))) *
          c19MomentumLink h g axis old now e :=
      exchange_weighted_sums test
        (fun i e => regionIndicator ({i} : Finset S) e.1 -
          regionIndicator ({i} : Finset S) (g.neighbor e.1 e.2))
        (fun e => c19MomentumLink h g axis old now e) (1 / 2)
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,
        weighted_singleton_indicator test e.1,
        weighted_singleton_indicator test (g.neighbor e.1 e.2)]

/-- A spatially weighted native momentum readout. The test function is an
observer's mathematical probe, not a new substrate field. -/
def weakLinkedMomentum {S : Type} [Fintype S] [DecidableEq S]
    (test : S → ℝ) (h : ℝ) (g : C19Lattice S)
    (axis : Fin 3) (old now : State S) : ℝ :=
  ∑ i : S, test i *
    c19RegionLinkedMomentum ({i} : Finset S) h g axis old now

def weakPinning {S : Type} [Fintype S] [DecidableEq S]
    (test : S → ℝ) (g : C19Lattice S)
    (axis : Fin 3) (now : State S) : ℝ :=
  ∑ i : S, test i *
    regionVariation ({i} : Finset S) now
      (c19DirectionalState g axis now) (c19Bond g)

/-- Exact weak balance of the two-field centered update. The action-derived
pinning/Umklapp term remains explicit; the equation does not assume an Euler
law or a continuum limit. -/
theorem weak_native_momentum_balance {S : Type} [Fintype S] [DecidableEq S]
    (test : S → ℝ) (h : ℝ) (hh : h ≠ 0) (g : C19Lattice S)
    (axis : Fin 3) (old now : State S) :
    weakLinkedMomentum test h g axis now
        (LeanGauge.advance h (c19Bond g) old now) -
      weakLinkedMomentum test h g axis old now =
      -h * weakPinning test g axis now +
      (1 / 2 : ℝ) * ∑ e : C19Edge S,
        (test e.1 - test (g.neighbor e.1 e.2)) *
          c19MomentumLink h g axis old now e := by
  classical
  unfold weakLinkedMomentum weakPinning
  rw [← Finset.sum_sub_distrib]
  have hs (i : S) :=
    c19_region_balance_with_link_flux ({i} : Finset S) h hh g axis old now
  calc
    (∑ i : S,
      (test i * c19RegionLinkedMomentum ({i} : Finset S) h g axis now
        (LeanGauge.advance h (c19Bond g) old now) -
      test i * c19RegionLinkedMomentum ({i} : Finset S) h g axis old now)) =
        ∑ i : S, test i *
          (c19RegionLinkedMomentum ({i} : Finset S) h g axis now
              (LeanGauge.advance h (c19Bond g) old now) -
            c19RegionLinkedMomentum ({i} : Finset S) h g axis old now) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i : S, test i *
          (-h * regionVariation ({i} : Finset S) now
              (c19DirectionalState g axis now) (c19Bond g) +
            c19MomentumBoundary ({i} : Finset S) h g axis old now) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hs i]
    _ = -h * (∑ i : S, test i *
          regionVariation ({i} : Finset S) now
            (c19DirectionalState g axis now) (c19Bond g)) +
        ∑ i : S, test i *
          c19MomentumBoundary ({i} : Finset S) h g axis old now := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro i _
        ring
      · rfl
    _ = _ := by rw [weighted_singleton_boundary]

/-- The same exact weak law exposes all three spatial coordinates of the
native link tensor. The lattice pinning term remains visible and must be
bounded before any Euler interpretation. -/
theorem weak_native_momentum_balance_tensor {S : Type}
    [Fintype S] [DecidableEq S]
    (test : S → ℝ) (h : ℝ) (hh : h ≠ 0) (g : C19Lattice S)
    (axis : Fin 3) (old now : State S) :
    weakLinkedMomentum test h g axis now
        (LeanGauge.advance h (c19Bond g) old now) -
      weakLinkedMomentum test h g axis old now =
      -h * weakPinning test g axis now +
      (1 / 2 : ℝ) * ∑ e : C19Edge S,
        (test e.1 - test (g.neighbor e.1 e.2)) *
          (∑ b : Fin 3, (c19Coord b e.2 : ℝ) *
            c19SpatialFluxTensor h g old now axis b e) := by
  rw [weak_native_momentum_balance test h hh g axis old now]
  congr 1
  apply congrArg (fun z : ℝ => (1 / 2 : ℝ) * z)
  apply Finset.sum_congr rfl
  intro e _
  rw [c19_tensor_link_contraction]

end
end FluidComponents
