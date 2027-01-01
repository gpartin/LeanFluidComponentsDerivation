/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Greg D. Partin
-/

module

public import LeanFluidComponentsDerivation.BoxWindow
public import C19Core.Extensions.CoarseGraining.PhaseModulation

/-!
The exact scalar-polarized interface to the full live vector recurrence. This
allows an independently verified moving profile to enter the finite-window
stress theorem only after its actual two-field scalar recurrences are proved.
-/

@[expose] public section

namespace FluidComponents

open LeanDirac C19Core.CoarseGraining

noncomputable section

theorem polarized_scalar_history_live (h : ℝ)
    (a b c : ℕ → InfiniteCubicSite → ℂ)
    (ha : ∀ n i, a (n + 2) i =
      2 * a (n + 1) i - a n i + (h : ℂ)^2 *
        polarizedPsiForce infiniteC19Geometry
          (a (n + 1)) (b (n + 1)) (c (n + 1)) i)
    (hb : ∀ n i, b (n + 2) i =
      2 * b (n + 1) i - b n i + (h : ℂ)^2 *
        polarizedChiForce infiniteC19Geometry
          (a (n + 1)) (b (n + 1)) (c (n + 1)) i)
    (hc : ∀ n i, c (n + 2) i =
      2 * c (n + 1) i - c n i + (h : ℂ)^2 *
        polarizedChiForce infiniteC19Geometry
          (a (n + 1)) (c (n + 1)) (b (n + 1)) i) :
    VectorHistoryEvolves infiniteC19Geometry h
      (fun n => polarizedLayer (a n) (b n) (c n)) := by
  intro n i
  have hf := congrFun (polarized_vector_force infiniteC19Geometry
    (a (n + 1)) (b (n + 1)) (c (n + 1))) i
  rw [hf]
  apply Prod.ext
  · funext j
    fin_cases j <;> simp [polarizedLayer, Complex.real_smul,
      ← Complex.ofReal_pow, ha n i]
  · funext j
    fin_cases j <;> simp [polarizedLayer, Complex.real_smul,
      ← Complex.ofReal_pow, hb n i, hc n i]

/-- The C19Core two-scalar polarized sector is closed under the same live
native recurrence, provided its two exact scalar equations are verified. The
absent third component is a structural zero, not a held regulator. The legacy
Madelung source embeds its two fields in the opposite internal components;
an internal-basis and stress-readout comparison is still required there. -/
theorem polarized_two_field_history_live (h : ℝ)
    (a b : ℕ → InfiniteCubicSite → ℂ)
    (ha : ∀ n i, a (n + 2) i =
      2 * a (n + 1) i - a n i + (h : ℂ)^2 *
        polarizedPsiForce infiniteC19Geometry
          (a (n + 1)) (b (n + 1)) (fun _ => 0) i)
    (hb : ∀ n i, b (n + 2) i =
      2 * b (n + 1) i - b n i + (h : ℂ)^2 *
        polarizedChiForce infiniteC19Geometry
          (a (n + 1)) (b (n + 1)) (fun _ => 0) i) :
    VectorHistoryEvolves infiniteC19Geometry h
      (fun n => polarizedLayer (a n) (b n) (fun _ => 0)) := by
  apply polarized_scalar_history_live h a b (fun _ _ => 0) ha hb
  intro n i
  simp [polarizedChiForce, spectralRulerForce]

end
end FluidComponents
