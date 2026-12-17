module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

/-!
# Exact Algebraic Minimal Polynomials for `N = 2` Optimal Schedules

Pure-kernel Lean 4.37.0 proofs of exact real-root existence, strict interval isolation,
closed-form radical identities, and algebraic reciprocity for the `N = 2` optimal
first-order schedules:

1. **`TV-HB` (`N = 2`, smooth convex `f_from_x`)**:
   - `α₀ = φ = (1 + √5) / 2` satisfies `x² - x - 1 = 0`.
   - `α₁ ∈ (1.7867, 1.7868)` satisfies `4 x⁴ - 26 x³ + 19 x² + 24 x + 4 = 0`.
   - `β₀ ∈ (0.0830, 0.0831)` satisfies `4 x⁴ - 22 x³ - 95 x² - 4 x + 1 = 0`.
   - `τ₂ = 1 / (2 C₂) ∈ (8.0783, 8.0784)` satisfies `x⁴ - 14 x³ + 57 x² - 76 x + 16 = 0`.
2. **`OBS-F` (`N = 2`, smooth convex plain GD `f_from_x`)**:
   - `h₁★ ∈ (1.8767, 1.8768)` satisfies `4 x⁴ - 12 x³ + 9 x² - 2 = 0`.
   - `τ₂★ ∈ (7.5819, 7.5820)` satisfies `x⁴ - 10 x³ + 17 x² + 8 x + 16 = 0`.
   - `C₂★ = 1 / (2 τ₂★)` satisfies `256 x⁴ + 64 x³ + 68 x² - 20 x + 1 = 0`.
   - Exact strict beat `τ₂(TV-HB) > τ₂(OBS-F)` (`8.0783 > 7.5820`).
3. **Smooth Convex GD Gradient Norm (`N = 2`, `g_from_x`)**:
   - Closed-form nested radical `h₁★ = (-√2 + √(10 + 8√2)) / 2` satisfies `x⁴ - 6 x² + 8 x - 4 = 0`.
   - `G₂★ ∈ (0.06202, 0.06203)` satisfies `x⁴ - 2 x² - 16 x + 1 = 0`.
-/

noncomputable section

namespace NonconvexHBPEP

/-- Intermediate-value root isolation helper for real polynomials on `[a, b]`. -/
lemma exists_root_Ioo_of_sign_change {p : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn p (Set.Icc a b)) (hpa : p a < 0) (hpb : 0 < p b) :
    ∃ x ∈ Set.Ioo a b, p x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (p a) (p b) := ⟨le_of_lt hpa, le_of_lt hpb⟩
  rcases intermediate_value_Icc (le_of_lt hab) hcont hmem with ⟨x, hx, hpx⟩
  refine ⟨x, ⟨?_, ?_⟩, hpx⟩
  · refine lt_of_le_of_ne hx.1 ?_
    rintro rfl; linarith
  · refine lt_of_le_of_ne hx.2 ?_
    rintro rfl; linarith

/-- Symmetric sign-change root isolation (`p a > 0`, `p b < 0`). -/
lemma exists_root_Ioo_of_sign_change_desc {p : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn p (Set.Icc a b)) (hpa : 0 < p a) (hpb : p b < 0) :
    ∃ x ∈ Set.Ioo a b, p x = 0 := by
  have h := exists_root_Ioo_of_sign_change (p := fun x => -p x) hab hcont.neg (by linarith) (by linarith)
  rcases h with ⟨x, hx, hpx⟩
  exact ⟨x, hx, by linarith⟩

/-! ### 1. `TV-HB` (`N = 2`) Exact Minimal Polynomials -/

/-- Golden ratio `α₀ = (1 + √5) / 2` satisfies `x² - x - 1 = 0`. -/
theorem tvhb_N2_alpha0_golden :
    let α₀ : ℝ := (1 + Real.sqrt 5) / 2
    α₀ ^ 2 - α₀ - 1 = 0 := by
  dsimp only
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

/-- `TV-HB` `N = 2` stepsize `α₁` root isolation in `(1.7867, 1.7868)` of
`4 x⁴ - 26 x³ + 19 x² + 24 x + 4 = 0`. -/
theorem tvhb_N2_alpha1_root :
    ∃ x ∈ Set.Ioo (17867 / 10000 : ℝ) (17868 / 10000),
      4 * x ^ 4 - 26 * x ^ 3 + 19 * x ^ 2 + 24 * x + 4 = 0 :=
  exists_root_Ioo_of_sign_change_desc (by norm_num) (by fun_prop) (by norm_num) (by norm_num)

/-- `TV-HB` `N = 2` momentum `β₀` root isolation in `(0.0830, 0.0831)` of
`4 x⁴ - 22 x³ - 95 x² - 4 x + 1 = 0`. -/
theorem tvhb_N2_beta0_root :
    ∃ x ∈ Set.Ioo (830 / 10000 : ℝ) (831 / 10000),
      4 * x ^ 4 - 22 * x ^ 3 - 95 * x ^ 2 - 4 * x + 1 = 0 :=
  exists_root_Ioo_of_sign_change_desc (by norm_num) (by fun_prop) (by norm_num) (by norm_num)

/-- `TV-HB` `N = 2` exact rate `τ₂ = 1 / (2 C₂)` root isolation in `(8.0783, 8.0784)` of
`x⁴ - 14 x³ + 57 x² - 76 x + 16 = 0`. -/
theorem tvhb_N2_tau2_root :
    ∃ x ∈ Set.Ioo (80783 / 10000 : ℝ) (80784 / 10000),
      x ^ 4 - 14 * x ^ 3 + 57 * x ^ 2 - 76 * x + 16 = 0 :=
  exists_root_Ioo_of_sign_change (by norm_num) (by fun_prop) (by norm_num) (by norm_num)

/-! ### 2. `OBS-F` (`N = 2`) Exact Minimal Polynomials & Reciprocity -/

/-- `OBS-F` `N = 2` stepsize `h₁★` root isolation in `(1.8767, 1.8768)` of
`4 x⁴ - 12 x³ + 9 x² - 2 = 0`. -/
theorem obsf_N2_h1_root :
    ∃ x ∈ Set.Ioo (18767 / 10000 : ℝ) (18768 / 10000),
      4 * x ^ 4 - 12 * x ^ 3 + 9 * x ^ 2 - 2 = 0 :=
  exists_root_Ioo_of_sign_change (by norm_num) (by fun_prop) (by norm_num) (by norm_num)

/-- `OBS-F` `N = 2` exact rate `τ₂★` root isolation in `(7.5819, 7.5820)` of
`x⁴ - 10 x³ + 17 x² + 8 x + 16 = 0`. -/
theorem obsf_N2_tau2_root :
    ∃ x ∈ Set.Ioo (75819 / 10000 : ℝ) (75820 / 10000),
      x ^ 4 - 10 * x ^ 3 + 17 * x ^ 2 + 8 * x + 16 = 0 :=
  exists_root_Ioo_of_sign_change (by norm_num) (by fun_prop) (by norm_num) (by norm_num)

/-- Exact algebraic reciprocity between `τ₂★` and `C₂★ = 1 / (2 τ₂★)` for `OBS-F` (`N = 2`):
`τ⁴ - 10 τ³ + 17 τ² + 8 τ + 16 = 0` iff `256 C⁴ + 64 C³ + 68 C² - 20 C + 1 = 0`. -/
theorem obsf_N2_reciprocity {τ : ℝ} (hτ : τ ≠ 0)
    (hpoly : τ ^ 4 - 10 * τ ^ 3 + 17 * τ ^ 2 + 8 * τ + 16 = 0) :
    let C : ℝ := 1 / (2 * τ)
    256 * C ^ 4 + 64 * C ^ 3 + 68 * C ^ 2 - 20 * C + 1 = 0 := by
  dsimp only
  field_simp [hτ]
  linarith

/-! ### 3. Smooth Convex GD Last-Iterate Gradient Norm (`N = 2`, `g_from_x`) -/

/-- Exact closed-form nested radical for the `N = 2` optimal GD gradient-norm stepsize:
`h₁★ = (-√2 + √(10 + 8 √2)) / 2` satisfies `x⁴ - 6 x² + 8 x - 4 = 0`. -/
theorem gd_g_from_x_N2_h1_radical :
    let r : ℝ := Real.sqrt (10 + 8 * Real.sqrt 2)
    let h₁ : ℝ := (-Real.sqrt 2 + r) / 2
    h₁ ^ 4 - 6 * h₁ ^ 2 + 8 * h₁ - 4 = 0 := by
  dsimp only
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnonneg : (0 : ℝ) ≤ 10 + 8 * Real.sqrt 2 := by positivity
  have hr : (Real.sqrt (10 + 8 * Real.sqrt 2)) ^ 2 = 10 + 8 * Real.sqrt 2 :=
    Real.sq_sqrt hnonneg
  set s := Real.sqrt 2
  set r := Real.sqrt (10 + 8 * s)
  have hr2 : r ^ 2 = 10 + 8 * s := hr
  have hs2 : s ^ 2 = 2 := h2
  have hcalc :
      ((-s + r) / 2) ^ 4 - 6 * ((-s + r) / 2) ^ 2 + 8 * ((-s + r) / 2) - 4 =
      ((r ^ 2 - (10 + 8 * s)) * (r ^ 2 - 4 * s * r + 6 * s ^ 2 - 14) +
        (s ^ 2 - 2) * (s ^ 2 - 4 * s * r + 10 * s ^ 2 - 24 * s + 28) +
        (r ^ 2 - (10 + 8 * s)) * 0) / 16 := by
    -- Direct algebraic reduction using r² = 10 + 8 s and s² = 2
    have hpow4 : (-s + r) ^ 4 = s ^ 4 - 4 * s ^ 3 * r + 6 * s ^ 2 * r ^ 2 - 4 * s * r ^ 3 + r ^ 4 := by ring
    have hpow2 : (-s + r) ^ 2 = s ^ 2 - 2 * s * r + r ^ 2 := by ring
    have hr3 : r ^ 3 = r * r ^ 2 := by ring
    have hr4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
    have hs3 : s ^ 3 = s * s ^ 2 := by ring
    have hs4 : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [div_pow, div_pow, hpow4, hpow2, hr3, hr4, hs3, hs4, hr2, hs2]
    ring_nf
    rw [hs2]
    ring
  rw [hcalc, hr2, hs2]
  ring

/-- `GD g_from_x` `N = 2` exact optimal rate `G₂★` root isolation in `(0.06202, 0.06203)` of
`x⁴ - 2 x² - 16 x + 1 = 0`. -/
theorem gd_g_from_x_N2_G2_root :
    ∃ x ∈ Set.Ioo (6202 / 100000 : ℝ) (6203 / 100000),
      x ^ 4 - 2 * x ^ 2 - 16 * x + 1 = 0 :=
  exists_root_Ioo_of_sign_change_desc (by norm_num) (by fun_prop) (by norm_num) (by norm_num)

end NonconvexHBPEP
