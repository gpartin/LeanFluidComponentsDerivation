/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.SpatialConsistency

/-!
The exact action-derived spatial momentum residual depends on differences
between neighboring live fields, not on an absolute homogeneous field value.
The estimates below retain their explicit smoothness hypotheses.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

#check C19Core.CoarseGraining.siteGradient
#check FluidComponents.c19_linked_momentum_action_residual
#check FluidComponents.directional_abs_coefficient_sum_one

private theorem pair_sub_right (x y z : SiteVector) :
    pair x (y - z) = pair x y - pair x z := by
  rw [pair_comm x (y - z)]
  change (pairing x) (y - z) = pair x y - pair x z
  rw [map_sub]
  change pair y x - pair z x = pair x y - pair x z
  rw [pair_comm y x, pair_comm z x]

/-- Centering removes the absolute field value by the exact odd C19 moment.
The gradient includes every local, exterior-area and chi-spring variation of
the unchanged action. -/
theorem translation_residual_centered {S : Type} [Fintype S]
    (g : C19Lattice S) (axis : Fin 3) (q : State S) :
    c19TranslationResidual g axis q =
      ∑ i : S, ∑ d : C19Neighbor,
        directionalCoefficient axis d *
          pair (siteGradient q (c19Bond g) i)
            (atSite q (g.neighbor i d) - atSite q i) := by
  classical
  have hcenter (i : S) :
      (∑ d : C19Neighbor,
        directionalCoefficient axis d *
          pair (siteGradient q (c19Bond g) i) (atSite q i)) = 0 := by
    rw [← Finset.sum_mul, directional_coefficient_sum_zero]
    ring
  unfold c19TranslationResidual
  rw [Fintype.sum_prod_type]
  calc
    (∑ i : S, ∑ d : C19Neighbor,
      directionalCoefficient axis d *
        pair (siteGradient q (c19Bond g) i)
          (atSite q (g.neighbor i d))) =
      ∑ i : S,
        ((∑ d : C19Neighbor,
            directionalCoefficient axis d *
              pair (siteGradient q (c19Bond g) i)
                (atSite q (g.neighbor i d))) -
          ∑ d : C19Neighbor,
            directionalCoefficient axis d *
              pair (siteGradient q (c19Bond g) i) (atSite q i)) := by
          simp_rw [hcenter, sub_zero]
    _ = ∑ i : S, ∑ d : C19Neighbor,
          directionalCoefficient axis d *
            pair (siteGradient q (c19Bond g) i)
              (atSite q (g.neighbor i d) - atSite q i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro d _
          rw [pair_sub_right]
          ring

/-- An absolute per-bond native force-work bound passes through one C19
direction without amplification: its absolute weights sum to exactly one. -/
theorem site_translation_work_abs_le {S : Type} [Fintype S]
    (g : C19Lattice S) (axis : Fin 3) (q : State S)
    (i : S) (E : ℝ)
    (hwork : ∀ d : C19Neighbor,
      |pair (siteGradient q (c19Bond g) i)
        (atSite q (g.neighbor i d) - atSite q i)| ≤ E) :
    |∑ d : C19Neighbor,
      directionalCoefficient axis d *
        pair (siteGradient q (c19Bond g) i)
          (atSite q (g.neighbor i d) - atSite q i)| ≤ E := by
  calc
    _ ≤ ∑ d : C19Neighbor,
        |directionalCoefficient axis d *
          pair (siteGradient q (c19Bond g) i)
            (atSite q (g.neighbor i d) - atSite q i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d : C19Neighbor, |directionalCoefficient axis d| * E := by
      apply Finset.sum_le_sum
      intro d _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hwork d) (abs_nonneg _)
    _ = E := by
      rw [← Finset.sum_mul, directional_abs_coefficient_sum_one]
      ring

/-- Exact finite-lattice residual estimate. Its hypothesis is a measurable
condition on the freely evolving full Ψ–χ state; no smoothness is assumed by
the action itself. -/
theorem translation_residual_abs_le {S : Type} [Fintype S]
    (g : C19Lattice S) (axis : Fin 3) (q : State S) (E : ℝ)
    (hwork : ∀ i : S, ∀ d : C19Neighbor,
      |pair (siteGradient q (c19Bond g) i)
        (atSite q (g.neighbor i d) - atSite q i)| ≤ E) :
    |c19TranslationResidual g axis q| ≤ (Fintype.card S : ℝ) * E := by
  rw [translation_residual_centered]
  calc
    _ ≤ ∑ i : S, |∑ d : C19Neighbor,
        directionalCoefficient axis d *
          pair (siteGradient q (c19Bond g) i)
            (atSite q (g.neighbor i d) - atSite q i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : S, E := by
      apply Finset.sum_le_sum
      intro i _
      exact site_translation_work_abs_le g axis q i E (hwork i)
    _ = (Fintype.card S : ℝ) * E := by simp

/-- The exact native centered update inherits the same one-step momentum
drift bound. A full time interval needs a uniform estimate on every layer. -/
theorem linked_momentum_drift_abs_le {S : Type} [Fintype S]
    (h : ℝ) (hh : h ≠ 0) (g : C19Lattice S)
    (axis : Fin 3) (old now : State S) (E : ℝ)
    (hwork : ∀ i : S, ∀ d : C19Neighbor,
      |pair (siteGradient now (c19Bond g) i)
        (atSite now (g.neighbor i d) - atSite now i)| ≤ E) :
    |c19LinkedMomentum h g axis now
        (LeanGauge.advance h (c19Bond g) old now) -
      c19LinkedMomentum h g axis old now| ≤
        |h| * ((Fintype.card S : ℝ) * E) := by
  rw [c19_linked_momentum_action_residual h hh]
  rw [abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left
    (translation_residual_abs_le g axis now E hwork) (abs_nonneg h)

/-- A uniform per-bond work bound on a freely evolving full two-field history
controls its spatial momentum drift for any finite number of native ticks.
The assumption must still be established from a chosen initial-data class;
this theorem does not infer it from the action alone. -/
theorem linked_momentum_history_drift_abs_le {S : Type} [Fintype S]
    (h : ℝ) (hh : h ≠ 0) (g : C19Lattice S)
    (axis : Fin 3) (history : ℕ → State S) (E : ℝ)
    (hstep : ∀ n : ℕ, history (n + 2) =
      LeanGauge.advance h (c19Bond g) (history n) (history (n + 1)))
    (hwork : ∀ n : ℕ, ∀ i : S, ∀ d : C19Neighbor,
      |pair (siteGradient (history (n + 1)) (c19Bond g) i)
        (atSite (history (n + 1)) (g.neighbor i d) -
          atSite (history (n + 1)) i)| ≤ E)
    (n : ℕ) :
    |c19LinkedMomentum h g axis (history n) (history (n + 1)) -
      c19LinkedMomentum h g axis (history 0) (history 1)| ≤
        (n : ℝ) * (|h| * ((Fintype.card S : ℝ) * E)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsingle := linked_momentum_drift_abs_le h hh g axis
      (history n) (history (n + 1)) E (hwork n)
    rw [← hstep n] at hsingle
    calc
      |c19LinkedMomentum h g axis (history (n + 1))
            (history (n + 1 + 1)) -
          c19LinkedMomentum h g axis (history 0) (history 1)| =
        |(c19LinkedMomentum h g axis (history (n + 1))
              (history (n + 2)) -
            c19LinkedMomentum h g axis (history n) (history (n + 1))) +
          (c19LinkedMomentum h g axis (history n) (history (n + 1)) -
            c19LinkedMomentum h g axis (history 0) (history 1))| := by
        congr 1
        simp only [Nat.add_assoc]
        ring
      _ ≤ |c19LinkedMomentum h g axis (history (n + 1))
              (history (n + 2)) -
            c19LinkedMomentum h g axis (history n) (history (n + 1))| +
          |c19LinkedMomentum h g axis (history n) (history (n + 1)) -
            c19LinkedMomentum h g axis (history 0) (history 1)| :=
        abs_add_le _ _
      _ ≤ |h| * ((Fintype.card S : ℝ) * E) +
          (n : ℝ) * (|h| * ((Fintype.card S : ℝ) * E)) :=
        add_le_add hsingle ih
      _ = ((n + 1 : ℕ) : ℝ) *
          (|h| * ((Fintype.card S : ℝ) * E)) := by
        push_cast
        ring

/-- Dividing by the number of sites gives a size-independent finite-time
momentum-density estimate. Its live per-bond hypothesis remains explicit. -/
theorem normalized_history_drift_abs_le {S : Type} [Fintype S]
    (h : ℝ) (hh : h ≠ 0) (g : C19Lattice S)
    (axis : Fin 3) (history : ℕ → State S) (E : ℝ)
    (hcard : 0 < (Fintype.card S : ℝ))
    (hstep : ∀ n : ℕ, history (n + 2) =
      LeanGauge.advance h (c19Bond g) (history n) (history (n + 1)))
    (hwork : ∀ n : ℕ, ∀ i : S, ∀ d : C19Neighbor,
      |pair (siteGradient (history (n + 1)) (c19Bond g) i)
        (atSite (history (n + 1)) (g.neighbor i d) -
          atSite (history (n + 1)) i)| ≤ E)
    (n : ℕ) :
    |c19LinkedMomentum h g axis (history n) (history (n + 1)) -
      c19LinkedMomentum h g axis (history 0) (history 1)| /
        (Fintype.card S : ℝ) ≤ (n : ℝ) * |h| * E := by
  apply (div_le_iff₀ hcard).2
  calc
    _ ≤ (n : ℝ) *
      (|h| * ((Fintype.card S : ℝ) * E)) :=
        linked_momentum_history_drift_abs_le h hh g axis history E
          hstep hwork n
    _ = ((n : ℝ) * |h| * E) * (Fintype.card S : ℝ) := by ring

end
end FluidComponents
