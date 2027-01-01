/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.AreaErrorTransfer

/-! Discrete acceleration defects control the temporal increment entering
the action-derived kinematic stress. -/

@[expose] public section

namespace FluidComponents

noncomputable section

theorem increment_telescope (e : ℕ → ℂ) (n : ℕ) :
    e (n + 1) - e n = (e 1 - e 0) +
      ∑ k ∈ Finset.range n,
        (e (k + 2) - 2 * e (k + 1) + e k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        e (n + 1 + 1) - e (n + 1) =
            (e (n + 1) - e n) +
              (e (n + 2) - 2 * e (n + 1) + e n) := by ring
        _ = (e 1 - e 0) +
              ((∑ k ∈ Finset.range n,
                (e (k + 2) - 2 * e (k + 1) + e k)) +
                (e (n + 2) - 2 * e (n + 1) + e n)) := by rw [ih]; ring

theorem increment_bound_from_acceleration (e : ℕ → ℂ) (n : ℕ)
    (M : ℝ) (hstart : e 1 = e 0)
    (hres : ∀ k < n, ‖e (k + 2) - 2 * e (k + 1) + e k‖ ≤ M) :
    ‖e (n + 1) - e n‖ ≤ (n : ℝ) * M := by
  rw [increment_telescope, hstart, sub_self, zero_add]
  calc
    ‖∑ k ∈ Finset.range n,
        (e (k + 2) - 2 * e (k + 1) + e k)‖ ≤
      ∑ k ∈ Finset.range n,
        ‖e (k + 2) - 2 * e (k + 1) + e k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, M := by
      apply Finset.sum_le_sum
      intro k hk
      exact hres k (Finset.mem_range.mp hk)
    _ = (n : ℝ) * M := by simp

/-- A second-difference defect of order h² gives a first-difference
velocity error of order n h. This is the temporal budget required by the
kinematic part of the exact spatial stress. -/
theorem velocity_error_from_acceleration (e : ℕ → ℂ) (n : ℕ)
    (h R : ℝ) (hh : 0 < h) (hstart : e 1 = e 0)
    (hres : ∀ k < n,
      ‖e (k + 2) - 2 * e (k + 1) + e k‖ ≤ h ^ 2 * R) :
    ‖(e (n + 1) - e n) / (h : ℂ)‖ ≤ (n : ℝ) * h * R := by
  have hb := increment_bound_from_acceleration e n (h ^ 2 * R) hstart hres
  have hn : ‖(h : ℂ)‖ = h := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  rw [norm_div, hn]
  apply (div_le_iff₀ hh).2
  nlinarith [hb]

/-- Subtract a freely evolving scalar channel from a proposed reference
channel. The reference defect remains explicit, so both Psi and chi can use
the same identity without assigning either a held background. -/
theorem scalar_error_second_difference (h : ℝ)
    (live ref forceLive forceRef defect : ℕ → ℂ) (n : ℕ)
    (hlive : live (n + 2) = 2 * live (n + 1) - live n +
      (h : ℂ) ^ 2 * forceLive n)
    (href : ref (n + 2) = 2 * ref (n + 1) - ref n +
      (h : ℂ) ^ 2 * forceRef n + defect n) :
    (live (n + 2) - ref (n + 2)) -
        2 * (live (n + 1) - ref (n + 1)) +
        (live n - ref n) =
      (h : ℂ) ^ 2 * (forceLive n - forceRef n) - defect n := by
  rw [hlive, href]
  ring

theorem scalar_error_acceleration_bound (h L D : ℝ)
    (live ref forceLive forceRef defect : ℕ → ℂ) (n : ℕ)
    (hh : 0 ≤ h)
    (hlive : live (n + 2) = 2 * live (n + 1) - live n +
      (h : ℂ) ^ 2 * forceLive n)
    (href : ref (n + 2) = 2 * ref (n + 1) - ref n +
      (h : ℂ) ^ 2 * forceRef n + defect n)
    (hforce : ‖forceLive n - forceRef n‖ ≤ L)
    (hdefect : ‖defect n‖ ≤ h ^ 2 * D) :
    ‖(live (n + 2) - ref (n + 2)) -
        2 * (live (n + 1) - ref (n + 1)) +
        (live n - ref n)‖ ≤ h ^ 2 * (L + D) := by
  rw [scalar_error_second_difference h live ref forceLive forceRef defect n hlive href]
  calc
    ‖(h : ℂ) ^ 2 * (forceLive n - forceRef n) - defect n‖ ≤
        ‖(h : ℂ) ^ 2 * (forceLive n - forceRef n)‖ + ‖defect n‖ :=
      norm_sub_le _ _
    _ = h ^ 2 * ‖forceLive n - forceRef n‖ + ‖defect n‖ := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
    _ ≤ h ^ 2 * L + h ^ 2 * D :=
      add_le_add (mul_le_mul_of_nonneg_left hforce (sq_nonneg h)) hdefect
    _ = h ^ 2 * (L + D) := by ring

/-- The scalar force difference and reference defect together bound the
time-difference error that appears divided by h in the spatial stress. -/
theorem scalar_velocity_error_of_force_bounds (h L D : ℝ)
    (live ref forceLive forceRef defect : ℕ → ℂ) (N : ℕ)
    (hh : 0 < h)
    (hstart0 : live 0 = ref 0) (hstart1 : live 1 = ref 1)
    (hlive : ∀ n < N, live (n + 2) =
      2 * live (n + 1) - live n + (h : ℂ) ^ 2 * forceLive n)
    (href : ∀ n < N, ref (n + 2) =
      2 * ref (n + 1) - ref n + (h : ℂ) ^ 2 * forceRef n + defect n)
    (hforce : ∀ n < N, ‖forceLive n - forceRef n‖ ≤ L)
    (hdefect : ∀ n < N, ‖defect n‖ ≤ h ^ 2 * D) :
    ‖((live (N + 1) - ref (N + 1)) -
        (live N - ref N)) / (h : ℂ)‖ ≤ (N : ℝ) * h * (L + D) := by
  apply velocity_error_from_acceleration
    (fun n => live n - ref n) N h (L + D) hh
  · simp [hstart0, hstart1]
  · intro n hn
    exact scalar_error_acceleration_bound h L D live ref forceLive forceRef defect n
      hh.le (hlive n hn) (href n hn) (hforce n hn) (hdefect n hn)

end
end FluidComponents
