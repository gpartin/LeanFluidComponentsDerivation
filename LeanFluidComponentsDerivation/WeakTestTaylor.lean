/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.WeakMomentumBalance
public import Mathlib.Analysis.Calculus.Taylor

/-! First-order C19 test-function consistency for the exact weak flux. -/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining
open Set

noncomputable section

private theorem taylor_eval_one (f : ℝ → ℝ) (x y : ℝ) (hxy : x ≠ y)
    (hf : ContDiff ℝ 2 f) :
    taylorWithinEval f 1 (uIcc x y) x y =
      f x + (y - x) * deriv f x := by
  have hu : UniqueDiffOn ℝ (uIcc x y) := uniqueDiffOn_uIcc hxy
  have hxmem : x ∈ uIcc x y := left_mem_uIcc
  have h0 : iteratedDerivWithin 0 f (uIcc x y) x = iteratedDeriv 0 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by norm_num)) hxmem
  have h1 : iteratedDerivWithin 1 f (uIcc x y) x = iteratedDeriv 1 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by norm_num)) hxmem
  rw [taylor_within_apply]
  norm_num [Finset.sum_range_succ, h0, h1, iteratedDeriv_zero,
    iteratedDeriv_one]

/-- A concrete one-dimensional smoothness certificate for the local C19
test-function Taylor hypothesis. -/
theorem first_taylor_error (f : ℝ → ℝ) (x step M : ℝ)
    (hf : ContDiff ℝ 2 f)
    (hM : ∀ y, |iteratedDeriv 2 f y| ≤ M) :
    |f (x + step) - (f x + step * deriv f x)| ≤ M * step ^ 2 / 2 := by
  rcases eq_or_ne step 0 with rfl | hstep
  · simp
  have hdistinct : x ≠ x + step := fun h => hstep (by linarith)
  obtain ⟨y, _, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
      hdistinct hf.contDiffOn
  rw [taylor_eval_one f x (x + step) hdistinct hf] at hrem
  have heq : f (x + step) - (f x + step * deriv f x) =
      iteratedDeriv 2 f y * step ^ 2 / 2 := by
    simpa using hrem
  rw [heq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg step),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM y) (sq_nonneg step))
    (by norm_num)

/-- A local Taylor certificate for an observer's test function. It is an
analytic hypothesis, not another substrate field or an imposed force. -/
def LocalTestTaylor {S : Type} (g : C19Lattice S) (ε E : ℝ)
    (test : S → ℝ) (gradient : S → Fin 3 → ℝ) : Prop :=
  ∀ i d, |test (g.neighbor i d) -
      (test i + ε * ∑ b : Fin 3,
        gradient i b * (c19Coord b d : ℝ))| ≤ E

/-- Smooth one-dimensional restrictions along every C19 link construct the
Taylor certificate used by the weak flux. The derivative and sampling
equalities identify one common spatial test function; they are not field
equations. -/
theorem local_test_taylor_of_smooth {S : Type} (g : C19Lattice S)
    (ε M : ℝ) (test : S → ℝ) (gradient : S → Fin 3 → ℝ)
    (line : S → C19Neighbor → ℝ → ℝ)
    (hzero : ∀ i d, line i d 0 = test i)
    (hplus : ∀ i d, line i d ε = test (g.neighbor i d))
    (hfirst : ∀ i d, deriv (line i d) 0 =
      ∑ b : Fin 3, gradient i b * (c19Coord b d : ℝ))
    (hsmooth : ∀ i d, ContDiff ℝ 2 (line i d))
    (hsecond : ∀ i d y, |iteratedDeriv 2 (line i d) y| ≤ M) :
    LocalTestTaylor g ε (M * ε ^ 2 / 2) test gradient := by
  intro i d
  have h := first_taylor_error (line i d) 0 ε M
    (hsmooth i d) (hsecond i d)
  simpa only [zero_add, hzero i d, hplus i d, hfirst i d] using h

def weakTestRemainder {S : Type} (g : C19Lattice S) (ε : ℝ)
    (test : S → ℝ) (gradient : S → Fin 3 → ℝ)
    (e : C19Edge S) : ℝ :=
  (test e.1 - test (g.neighbor e.1 e.2)) +
    ε * ∑ b : Fin 3, gradient e.1 b * (c19Coord b e.2 : ℝ)

theorem weak_test_remainder_le {S : Type} (g : C19Lattice S)
    (ε E : ℝ) (test : S → ℝ) (gradient : S → Fin 3 → ℝ)
    (hTaylor : LocalTestTaylor g ε E test gradient)
    (e : C19Edge S) :
    |weakTestRemainder g ε test gradient e| ≤ E := by
  have h := hTaylor e.1 e.2
  have heq : weakTestRemainder g ε test gradient e =
      -(test (g.neighbor e.1 e.2) -
        (test e.1 + ε * ∑ b : Fin 3,
          gradient e.1 b * (c19Coord b e.2 : ℝ))) := by
    unfold weakTestRemainder
    ring
  rw [heq, abs_neg]
  exact h

/-- The exact weak flux decomposes into a first-gradient contribution and a
separately bounded Taylor remainder, retaining the full native link force. -/
theorem weak_flux_gradient_split {S : Type} [Fintype S]
    (test : S → ℝ) (gradient : S → Fin 3 → ℝ)
    (ε h : ℝ) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) :
    (1 / 2 : ℝ) * ∑ e : C19Edge S,
      (test e.1 - test (g.neighbor e.1 e.2)) *
        c19MomentumLink h g axis old now e =
      -(ε / 2) * ∑ e : C19Edge S,
        (∑ b : Fin 3, gradient e.1 b * (c19Coord b e.2 : ℝ)) *
          c19MomentumLink h g axis old now e +
      (1 / 2 : ℝ) * ∑ e : C19Edge S,
        weakTestRemainder g ε test gradient e *
          c19MomentumLink h g axis old now e := by
  unfold weakTestRemainder
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hdistrib :
      (∑ x : Fin 3, ε * (gradient e.1 x * (c19Coord x e.2 : ℝ))) =
        ε * ∑ x : Fin 3, gradient e.1 x * (c19Coord x e.2 : ℝ) := by
    rw [Finset.mul_sum]
  rw [hdistrib]
  ring

/-- Quantitative link-test error in the rules-only weak balance. No
continuum stress is supplied as an assumption. -/
theorem weak_flux_remainder_bound {S : Type} [Fintype S]
    (test : S → ℝ) (gradient : S → Fin 3 → ℝ)
    (ε E h : ℝ) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S)
    (hTaylor : LocalTestTaylor g ε E test gradient) :
    |(1 / 2 : ℝ) * ∑ e : C19Edge S,
      weakTestRemainder g ε test gradient e *
        c19MomentumLink h g axis old now e| ≤
      (1 / 2 : ℝ) * ∑ e : C19Edge S,
        E * |c19MomentumLink h g axis old now e| := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  calc
    |∑ e : C19Edge S,
      weakTestRemainder g ε test gradient e *
        c19MomentumLink h g axis old now e| ≤
      ∑ e : C19Edge S,
        |weakTestRemainder g ε test gradient e *
          c19MomentumLink h g axis old now e| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : C19Edge S,
        E * |c19MomentumLink h g axis old now e| := by
      apply Finset.sum_le_sum
      intro e _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (weak_test_remainder_le g ε E test gradient hTaylor e) (abs_nonneg _)

/-- The test-function part of the exact weak C19 flux has a genuine
second-order smoothness remainder. This is one quantitative piece of the
continuum bridge; it does not bound the native tensor or pinning term. -/
theorem smooth_weak_flux_error {S : Type} [Fintype S]
    (test : S → ℝ) (gradient : S → Fin 3 → ℝ)
    (line : S → C19Neighbor → ℝ → ℝ)
    (ε M h : ℝ) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S)
    (hzero : ∀ i d, line i d 0 = test i)
    (hplus : ∀ i d, line i d ε = test (g.neighbor i d))
    (hfirst : ∀ i d, deriv (line i d) 0 =
      ∑ b : Fin 3, gradient i b * (c19Coord b d : ℝ))
    (hsmooth : ∀ i d, ContDiff ℝ 2 (line i d))
    (hsecond : ∀ i d y, |iteratedDeriv 2 (line i d) y| ≤ M) :
    |(1 / 2 : ℝ) * ∑ e : C19Edge S,
      weakTestRemainder g ε test gradient e *
        c19MomentumLink h g axis old now e| ≤
      (M * ε ^ 2 / 4) * ∑ e : C19Edge S,
        |c19MomentumLink h g axis old now e| := by
  have ht := local_test_taylor_of_smooth g ε M test gradient line
    hzero hplus hfirst hsmooth hsecond
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ e : C19Edge S,
          (M * ε ^ 2 / 2) * |c19MomentumLink h g axis old now e| :=
      weak_flux_remainder_bound test gradient ε (M * ε ^ 2 / 2)
        h g axis old now ht
    _ = _ := by
      rw [← Finset.mul_sum]
      ring

/-- An exact action-derived weak momentum equation with an explicit
first-gradient term and the remaining C19 test-function Taylor error. -/
theorem weak_balance_gradient_split {S : Type} [Fintype S] [DecidableEq S]
    (test : S → ℝ) (gradient : S → Fin 3 → ℝ)
    (ε h : ℝ) (hh : h ≠ 0) (g : C19Lattice S) (axis : Fin 3)
    (old now : State S) :
    weakLinkedMomentum test h g axis now
        (LeanGauge.advance h (c19Bond g) old now) -
      weakLinkedMomentum test h g axis old now =
      -h * weakPinning test g axis now -
      (ε / 2) * ∑ e : C19Edge S,
        (∑ b : Fin 3, gradient e.1 b * (c19Coord b e.2 : ℝ)) *
          c19MomentumLink h g axis old now e +
      (1 / 2 : ℝ) * ∑ e : C19Edge S,
        weakTestRemainder g ε test gradient e *
          c19MomentumLink h g axis old now e := by
  rw [weak_native_momentum_balance test h hh g axis old now,
    weak_flux_gradient_split test gradient ε h g axis old now]
  ring

/-- The exact native weak balance differs from its first-gradient expression
by at most the smooth C19 test-function error. No equation for the limiting
fluid has been inserted. -/
theorem smooth_weak_balance_gradient_error {S : Type}
    [Fintype S] [DecidableEq S]
    (test : S → ℝ) (gradient : S → Fin 3 → ℝ)
    (line : S → C19Neighbor → ℝ → ℝ)
    (ε M h : ℝ) (hh : h ≠ 0) (g : C19Lattice S)
    (axis : Fin 3) (old now : State S)
    (hzero : ∀ i d, line i d 0 = test i)
    (hplus : ∀ i d, line i d ε = test (g.neighbor i d))
    (hfirst : ∀ i d, deriv (line i d) 0 =
      ∑ b : Fin 3, gradient i b * (c19Coord b d : ℝ))
    (hsmooth : ∀ i d, ContDiff ℝ 2 (line i d))
    (hsecond : ∀ i d y, |iteratedDeriv 2 (line i d) y| ≤ M) :
    |(weakLinkedMomentum test h g axis now
        (LeanGauge.advance h (c19Bond g) old now) -
        weakLinkedMomentum test h g axis old now) +
      h * weakPinning test g axis now +
      (ε / 2) * ∑ e : C19Edge S,
        (∑ b : Fin 3, gradient e.1 b * (c19Coord b e.2 : ℝ)) *
          c19MomentumLink h g axis old now e| ≤
      (M * ε ^ 2 / 4) * ∑ e : C19Edge S,
        |c19MomentumLink h g axis old now e| := by
  have hs := weak_balance_gradient_split test gradient ε h hh g axis old now
  rw [hs]
  convert smooth_weak_flux_error test gradient line ε M h g axis old now
    hzero hplus hfirst hsmooth hsecond using 1; ring

end
end FluidComponents
