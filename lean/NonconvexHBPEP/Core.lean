module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Core Definitions and Universal Hilbert-Space PEP/Lyapunov Verification Engine

This module defines:
1. The exact `(μ, L)`-smooth hypoconvex/nonconvex/convex interpolation inequality
   `SmoothHypoconvexInterp` of Taylor–Hendrickx–Glineur (2017) on an arbitrary real inner
   product space `E`.
2. Constant and time-varying Polyak Heavy-Ball sequences (`IsConstHeavyBall`, `IsTVHeavyBall`)
   with gradient evaluations strictly at the iterates `x k` (zero extrapolation).
3. Exact `L > 0` rescaling lemmas reducing arbitrary smoothness constant `L > 0` to `L = 1`.
4. The universal rational Gram-matrix Sum-of-Squares (`quadForm_nonneg_of_ldlt_rat`) and
   interpolation rewriting (`interp_eq_quadForm_rat`) lemmas.
5. The universal All-`N` shift-invariant `3 × 3` Lyapunov telescoping theorem
   (`all_n_heavy_ball_with_lb` and `all_n_heavy_ball_no_lb`) valid for **all `N ≥ 2`**
   on **any real inner product space `E`**.
6. The exact 1-step constant-GD minimax slope `cGD μ h` and cubic SOS dominance lemma
   `gd_cubic_dominance` proving `cGD μ h < c₁` for all `h ∈ (0, 2 / (1 + μ))`.
-/

section ComputableCerts

open scoped BigOperators

namespace NonconvexHBPEP

/-- Exact rational interpolation matrix `A_{i,j}^{μ, L}` matching `SmoothHypoconvexInterp`. -/
def interpMatQ {d : ℕ} (xi xj gi gj : Fin d → ℚ) (μ L : ℚ) (a b : Fin d) : ℚ :=
  let dx := fun k => xi k - xj k
  let dg := fun k => gi k - gj k
  let c : ℚ := (1 / 2) / (L - μ)
  (-(1 / 2) * (gj a * dx b + dx a * gj b)
    - c * (dg a * dg b)
    - (c * μ * L) * (dx a * dx b)
    + (c * μ) * (dg a * dx b + dx a * dg b))

/-- Exact rational certificate bundle for an All-`N` constant Heavy-Ball Lyapunov proof.
Uses compact rational Cholesky factors `BP`, `BS`, `BI` such that the exact rational
residuals `P - BP BPᵀ`, `S_step - BS BSᵀ`, `S_init - BI BIᵀ` are diagonally dominant. -/
structure AllNLyapCert where
  μ : ℚ
  α : ℚ
  β : ℚ
  c₁ : ℚ
  cf : ℚ
  lam : Fin 6 → ℚ
  P : Fin 3 → Fin 3 → ℚ
  v : Fin 3 → ℚ
  c_g0 : ℚ
  c_g1 : ℚ
  BP : Fin 3 → Fin 3 → ℚ
  BS : Fin 4 → Fin 4 → ℚ
  BI : Fin 2 → Fin 2 → ℚ

/-- Exact `4 × 4` step Gram matrix `S_step` in basis `[d_k, g_{k-1}, g_k, g_{k+1}]`. -/
def lyapSStep (C : AllNLyapCert) (a b : Fin 4) : ℚ :=
  let Uk : Fin 3 → Fin 4 → ℚ := fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0
  let Ukp1 : Fin 3 → Fin 4 → ℚ := fun i j =>
    match i.val, j.val with
    | 0, 0 => C.β | 0, 2 => -C.α | 1, 2 => 1 | 2, 3 => 1 | _, _ => 0
  let X : Fin 3 → Fin 4 → ℚ := fun k j =>
    match k.val, j.val with
    | 0, 0 => -1 | 2, 0 => C.β | 2, 2 => -C.α | _, _ => 0
  let G : Fin 3 → Fin 4 → ℚ := fun k j =>
    match k.val, j.val with
    | 0, 1 => 1 | 1, 2 => 1 | 2, 3 => 1 | _, _ => 0
  let pairs : Fin 6 → Fin 3 × Fin 3 := fun r =>
    match r.val with
    | 0 => (0, 1) | 1 => (1, 0) | 2 => (1, 2) | 3 => (2, 1) | 4 => (0, 2) | _ => (2, 0)
  (∑ i : Fin 3, ∑ j : Fin 3, Uk i a * C.P i j * Uk j b)
  - (∑ i : Fin 3, ∑ j : Fin 3, Ukp1 i a * C.P i j * Ukp1 j b)
  - ∑ r : Fin 6, C.lam r * interpMatQ (X (pairs r).1) (X (pairs r).2) (G (pairs r).1) (G (pairs r).2) C.μ 1 a b
  - ∑ j : Fin 3, C.v j * (G j a * G j b)

/-- Exact `2 × 2` initial boundary matrix `S_init` in basis `[g_0, g_1]`. -/
def lyapSInit (C : AllNLyapCert) (a b : Fin 2) : ℚ :=
  let U1 : Fin 3 → Fin 2 → ℚ := fun i j =>
    match i.val, j.val with
    | 0, 0 => -C.α | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0
  let x0 : Fin 2 → ℚ := fun _ => 0
  let x1 : Fin 2 → ℚ := fun j => if j.val = 0 then -C.α else 0
  let g0 : Fin 2 → ℚ := fun j => if j.val = 0 then 1 else 0
  let g1 : Fin 2 → ℚ := fun j => if j.val = 1 then 1 else 0
  let diagC : ℚ :=
    if a = b then (if a.val = 0 then C.c_g0 else C.c_g1) else 0
  diagC
  - (1 - C.cf) * interpMatQ x0 x1 g0 g1 C.μ 1 a b
  - ∑ i : Fin 3, ∑ j : Fin 3, U1 i a * C.P i j * U1 j b

end NonconvexHBPEP

end ComputableCerts

noncomputable section

open scoped RealInnerProductSpace BigOperators

namespace NonconvexHBPEP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### 1. Function Class and Heavy-Ball Definitions -/

/-- Exact `(μ, L)`-smooth interpolation inequality `Q_{x, y}^{μ, L}(f, g) ≥ 0`
(Taylor–Hendrickx–Glineur, *Math. Program.* 2017). -/
def SmoothHypoconvexInterp (μ L : ℝ) (f : E → ℝ) (g : E → E) (x y : E) : Prop :=
  0 ≤ f x - f y - ⟪g y, x - y⟫ -
    (1 / (2 * (L - μ))) *
      (‖g x - g y‖ ^ 2 + μ * L * ‖x - y‖ ^ 2 - 2 * μ * ⟪g x - g y, x - y⟫)

/-- Constant Heavy-Ball sequence on `E` with smoothness scaling `L > 0`, initial step `α₀ / L`,
constant step `α / L`, and momentum `β`:
  `x 1 = x 0 - (α₀ / L) • g (x 0)`,
  `x (k + 1) = x k - (α / L) • g (x k) + β • (x k - x (k - 1))` for `k ≥ 1`. -/
def IsConstHeavyBall (L α₀ α β : ℝ) (g : E → E) (x : ℕ → E) : Prop :=
  x 1 = x 0 - (α₀ / L) • g (x 0) ∧
  ∀ k : ℕ, 1 ≤ k → x (k + 1) = x k - (α / L) • g (x k) + β • (x k - x (k - 1))

/-! ### 2. Exact `L > 0` Rescaling to `L = 1` -/

/-- Rescaling `(f, g)` by `1 / L` reduces `(μ * L, L)`-interpolation to `(μ, 1)`-interpolation. -/
lemma smoothHypoconvexInterp_rescale {μ L : ℝ} (hL : 0 < L) (hμ : μ < 1)
    {f : E → ℝ} {g : E → E} {x y : E}
    (h : SmoothHypoconvexInterp (μ * L) L f g x y) :
    SmoothHypoconvexInterp μ 1 (fun z => (1 / L) * f z) (fun z => (1 / L) • g z) x y := by
  unfold SmoothHypoconvexInterp at h ⊢
  have hLne : L ≠ 0 := ne_of_gt hL
  have h1m : 1 - μ ≠ 0 := ne_of_gt (sub_pos.mpr hμ)
  have hLm : L - μ * L ≠ 0 := by
    have : L - μ * L = L * (1 - μ) := by ring
    rw [this]; exact mul_ne_zero hLne h1m
  have h_inner1 : ⟪(1 / L) • g y, x - y⟫ = (1 / L) * ⟪g y, x - y⟫ := by
    rw [inner_smul_left]; simp
  have h_sub : (1 / L) • g x - (1 / L) • g y = (1 / L) • (g x - g y) := by
    rw [smul_sub]
  have h_norm : ‖(1 / L) • (g x - g y)‖ ^ 2 = (1 / L) ^ 2 * ‖g x - g y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL), mul_pow]
  have h_inner2 : ⟪(1 / L) • (g x - g y), x - y⟫ = (1 / L) * ⟪g x - g y, x - y⟫ := by
    rw [inner_smul_left]; simp
  rw [h_inner1, h_sub, h_norm, h_inner2]
  have hscale :
      (1 / L) * f x - (1 / L) * f y - (1 / L) * ⟪g y, x - y⟫ -
        (1 / (2 * (1 - μ))) *
          ((1 / L) ^ 2 * ‖g x - g y‖ ^ 2 + μ * 1 * ‖x - y‖ ^ 2 -
            2 * μ * ((1 / L) * ⟪g x - g y, x - y⟫))
      = (1 / L) * (f x - f y - ⟪g y, x - y⟫ -
          (1 / (2 * (L - μ * L))) *
            (‖g x - g y‖ ^ 2 + μ * L * L * ‖x - y‖ ^ 2 -
              2 * (μ * L) * ⟪g x - g y, x - y⟫)) := by
    field_simp [hLne, h1m, hLm]
  rw [hscale]
  exact mul_nonneg (le_of_lt (one_div_pos.mpr hL)) h

/-! ### 3. Universal Hilbert-Space Bilinear Form & Rational `LDLᵀ` SOS Engine -/

/-- Bilinear Gram form `∑ a, ∑ b, A a b * ⟪u a, u b⟫` on an arbitrary real inner product space. -/
def quadForm {d : ℕ} (u : Fin d → E) (A : Fin d → Fin d → ℝ) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, A a b * ⟪u a, u b⟫

lemma inner_linComb_linComb {d : ℕ} (u : Fin d → E) (c e : Fin d → ℝ) :
    ⟪∑ a : Fin d, c a • u a, ∑ b : Fin d, e b • u b⟫ =
      ∑ a : Fin d, ∑ b : Fin d, (c a * e b) * ⟪u a, u b⟫ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_smul_left, inner_smul_right]
  simp [mul_assoc]

lemma norm_sq_linComb {d : ℕ} (u : Fin d → E) (c : Fin d → ℝ) :
    ‖∑ a : Fin d, c a • u a‖ ^ 2 =
      ∑ a : Fin d, ∑ b : Fin d, (c a * c b) * ⟪u a, u b⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_linComb_linComb]

lemma inner_linComb_sym {d : ℕ} (u : Fin d → E) (c e : Fin d → ℝ) :
    ⟪∑ a : Fin d, c a • u a, ∑ b : Fin d, e b • u b⟫ =
      quadForm u (fun a b => (1 / 2 : ℝ) * (c a * e b + e a * c b)) := by
  have h1 : ⟪∑ a : Fin d, c a • u a, ∑ b : Fin d, e b • u b⟫ =
      ∑ a : Fin d, ∑ b : Fin d, (c a * e b) * ⟪u a, u b⟫ := inner_linComb_linComb u c e
  have h2 : ⟪∑ a : Fin d, c a • u a, ∑ b : Fin d, e b • u b⟫ =
      ∑ a : Fin d, ∑ b : Fin d, (e a * c b) * ⟪u a, u b⟫ := by
    rw [real_inner_comm, inner_linComb_linComb]
  unfold quadForm
  have hsum :
      2 * ⟪∑ a : Fin d, c a • u a, ∑ b : Fin d, e b • u b⟫ =
        ∑ a : Fin d, ∑ b : Fin d, (c a * e b + e a * c b) * ⟪u a, u b⟫ := by
    calc
      2 * ⟪∑ a : Fin d, c a • u a, ∑ b : Fin d, e b • u b⟫
          = (∑ a : Fin d, ∑ b : Fin d, (c a * e b) * ⟪u a, u b⟫) +
            (∑ a : Fin d, ∑ b : Fin d, (e a * c b) * ⟪u a, u b⟫) := by linarith [h1, h2]
      _ = ∑ a : Fin d, ∑ b : Fin d, ((c a * e b) * ⟪u a, u b⟫ + (e a * c b) * ⟪u a, u b⟫) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_add_distrib]
      _ = ∑ a : Fin d, ∑ b : Fin d, (c a * e b + e a * c b) * ⟪u a, u b⟫ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hmul :
      ∑ a : Fin d, ∑ b : Fin d, ((1 / 2 : ℝ) * (c a * e b + e a * c b)) * ⟪u a, u b⟫ =
        (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, (c a * e b + e a * c b) * ⟪u a, u b⟫ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hmul, ← hsum]
  ring

/-- Universal Hilbert-space Gershgorin / Symmetric Diagonally Dominant (SDD) positivity lemma:
if `R` is symmetric (`∀ i j, R i j = R j i`) and diagonally dominant
(`∀ i, ∑ j ∈ Finset.univ.erase i, |R i j| ≤ R i i`), then `0 ≤ quadForm u R`. -/
lemma quadForm_nonneg_of_sdd_rat {d : ℕ} (u : Fin d → E) (R : Fin d → Fin d → ℚ)
    (hsym : ∀ a b : Fin d, R a b = R b a)
    (hdom : ∀ i : Fin d, (∑ j ∈ Finset.univ.erase i, |R i j|) ≤ R i i) :
    0 ≤ quadForm u (fun a b => (R a b : ℝ)) := by
  -- Use the exact SOS identity:
  -- 2 * quadForm u R = 2 * ∑ i, (R i i - ∑_{j ≠ i} |R i j|) ‖u i‖²
  --                  + ∑ i, ∑_{j ≠ i} |R i j| ‖u i + sgn(R i j) u j‖² ≥ 0
  let sgn : ℚ → ℝ := fun q => if 0 ≤ q then (1 : ℝ) else -1
  have hsgn_sq : ∀ q : ℚ, (sgn q) ^ 2 = 1 := by
    intro q; simp only [sgn]; split_ifs <;> norm_num
  have hsgn_mul : ∀ q : ℚ, |(q : ℝ)| * sgn q = (q : ℝ) := by
    intro q; simp only [sgn]
    split_ifs with h
    · have hr : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg hr, mul_one]
    · have hr : (q : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h)
      rw [abs_of_neg hr]; ring
  have hterm_id : ∀ i j : Fin d,
      |(R i j : ℝ)| * ‖u i + sgn (R i j) • u j‖ ^ 2 =
        |(R i j : ℝ)| * ‖u i‖ ^ 2 + |(R i j : ℝ)| * ‖u j‖ ^ 2 +
        2 * (R i j : ℝ) * ⟪u i, u j⟫ := by
    intro i j
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsgn_sq, one_mul,
        inner_smul_right]
    have hmul := hsgn_mul (R i j)
    calc
      |(R i j : ℝ)| * (‖u i‖ ^ 2 + 2 * (sgn (R i j) * ⟪u i, u j⟫) + ‖u j‖ ^ 2)
          = |(R i j : ℝ)| * ‖u i‖ ^ 2 + |(R i j : ℝ)| * ‖u j‖ ^ 2 +
            2 * (|(R i j : ℝ)| * sgn (R i j)) * ⟪u i, u j⟫ := by ring
      _ = |(R i j : ℝ)| * ‖u i‖ ^ 2 + |(R i j : ℝ)| * ‖u j‖ ^ 2 +
            2 * (R i j : ℝ) * ⟪u i, u j⟫ := by rw [hmul]
  have hsum_nonneg :
      0 ≤ 2 * (∑ i : Fin d, ((R i i : ℝ) - ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)|) * ‖u i‖ ^ 2) +
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)| * ‖u i + sgn (R i j) • u j‖ ^ 2 := by
    refine add_nonneg ?_ ?_
    · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
      have hi : (∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)|) ≤ (R i i : ℝ) := by
        have h1 := hdom i
        have h2 : ((∑ j ∈ Finset.univ.erase i, |R i j| : ℚ) : ℝ) ≤ (R i i : ℝ) := by
          exact_mod_cast h1
        simpa [Rat.cast_sum, Rat.cast_abs] using h2
      exact mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg _)
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hpair_swap :
      (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)| * ‖u j‖ ^ 2) =
      (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)| * ‖u i‖ ^ 2) := by
    have h1 : ∀ f : Fin d → Fin d → ℝ,
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j =
        ∑ i : Fin d, ∑ j : Fin d, if j ≠ i then f i j else 0 := by
      intro f
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext j; simp [Finset.mem_erase, Finset.mem_filter]
    rw [h1, h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp
    · have hne1 : i ≠ j := h
      have hne2 : j ≠ i := Ne.symm h
      have hsr : (R j i : ℝ) = (R i j : ℝ) := by exact_mod_cast hsym j i
      simp [hne1, hne2, hsr]
  have hid :
      2 * quadForm u (fun a b => (R a b : ℝ)) =
      2 * (∑ i : Fin d, ((R i i : ℝ) - ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)|) * ‖u i‖ ^ 2) +
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)| * ‖u i + sgn (R i j) • u j‖ ^ 2 := by
    have hexp :
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)| * ‖u i + sgn (R i j) • u j‖ ^ 2 =
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)| * ‖u i‖ ^ 2) +
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)| * ‖u j‖ ^ 2) +
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, 2 * (R i j : ℝ) * ⟪u i, u j⟫) := by
      simp_rw [hterm_id, Finset.sum_add_distrib]
    rw [hexp, hpair_swap]
    have hdiag_split :
        2 * (∑ i : Fin d, ((R i i : ℝ) - ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)|) * ‖u i‖ ^ 2) +
        ((∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)| * ‖u i‖ ^ 2) +
         (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)| * ‖u i‖ ^ 2)) =
        ∑ i : Fin d, 2 * (R i i : ℝ) * ‖u i‖ ^ 2 := by
      have hpull : ∀ i : Fin d,
          ∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)| * ‖u i‖ ^ 2 =
          (∑ j ∈ Finset.univ.erase i, |(R i j : ℝ)|) * ‖u i‖ ^ 2 := fun i =>
        (Finset.sum_mul _ _ _).symm
      simp_rw [hpull]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hq_split :
        2 * quadForm u (fun a b => (R a b : ℝ)) =
        (∑ i : Fin d, 2 * (R i i : ℝ) * ‖u i‖ ^ 2) +
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, 2 * (R i j : ℝ) * ⟪u i, u j⟫) := by
      unfold quadForm
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · rw [real_inner_self_eq_norm_sq]; ring
      · refine Finset.sum_congr rfl fun j _ => by ring
    linarith [hdiag_split, hq_split]
  linarith

/-- Universal exact rational `LDLᵀ` positivity lemma on an arbitrary real inner product space `E`:
if `S = U · diag(D) · Uᵀ` entry-by-entry in `ℚ` with `D r ≥ 0`, then `quadForm u S ≥ 0`. -/
lemma quadForm_nonneg_of_ldlt_rat {d : ℕ} (u : Fin d → E)
    (S U : Fin d → Fin d → ℚ) (D : Fin d → ℚ)
    (hD : ∀ r : Fin d, (0 : ℚ) ≤ D r)
    (hfac : ∀ a b : Fin d, S a b = ∑ r : Fin d, U a r * D r * U b r) :
    0 ≤ quadForm u (fun a b => (S a b : ℝ)) := by
  have heq :
      quadForm u (fun a b => (S a b : ℝ)) =
        ∑ r : Fin d, (D r : ℝ) * ‖∑ a : Fin d, (U a r : ℝ) • u a‖ ^ 2 := by
    unfold quadForm
    have hstep1 :
        ∑ a : Fin d, ∑ b : Fin d, ((S a b : ℝ) * ⟪u a, u b⟫) =
          ∑ a : Fin d, ∑ b : Fin d, ∑ r : Fin d,
            ((U a r : ℝ) * (D r : ℝ) * (U b r : ℝ)) * ⟪u a, u b⟫ := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hfac a b]
      push_cast
      rw [Finset.sum_mul]
    rw [hstep1]
    have hswap1 :
        (∑ a : Fin d, ∑ b : Fin d, ∑ r : Fin d,
          ((U a r : ℝ) * (D r : ℝ) * (U b r : ℝ)) * ⟪u a, u b⟫) =
        ∑ r : Fin d, ∑ a : Fin d, ∑ b : Fin d,
          (D r : ℝ) * (((U a r : ℝ) * (U b r : ℝ)) * ⟪u a, u b⟫) := by
      calc
        ∑ a : Fin d, ∑ b : Fin d, ∑ r : Fin d,
            ((U a r : ℝ) * (D r : ℝ) * (U b r : ℝ)) * ⟪u a, u b⟫
            = ∑ a : Fin d, ∑ r : Fin d, ∑ b : Fin d,
                ((U a r : ℝ) * (D r : ℝ) * (U b r : ℝ)) * ⟪u a, u b⟫ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ r : Fin d, ∑ a : Fin d, ∑ b : Fin d,
              ((U a r : ℝ) * (D r : ℝ) * (U b r : ℝ)) * ⟪u a, u b⟫ := Finset.sum_comm
        _ = ∑ r : Fin d, ∑ a : Fin d, ∑ b : Fin d,
              (D r : ℝ) * (((U a r : ℝ) * (U b r : ℝ)) * ⟪u a, u b⟫) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => by ring
    rw [hswap1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [norm_sq_linComb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  rw [heq]
  refine Finset.sum_nonneg fun r _ => ?_
  have hDr : (0 : ℝ) ≤ (D r : ℝ) := by exact_mod_cast hD r
  exact mul_nonneg hDr (sq_nonneg _)

/-- **Fast Universal Cholesky + SDD Residual Positivity Lemma** on any real inner product space `E`:
For any symmetric rational matrix `S` and any compact rational factor `B`, if the exact residual
`R(a, b) = S(a, b) - ∑ r, B(a, r) * B(b, r)` is diagonally dominant (`∀ i, ∑_{j ≠ i} |R i j| ≤ R i i`),
then `0 ≤ quadForm u S`! Only `d` rational inequalities need verification in Lean. -/
lemma quadForm_nonneg_of_cholesky_sdd {d : ℕ} (u : Fin d → E)
    (S B : Fin d → Fin d → ℚ)
    (hsym : ∀ a b : Fin d, S a b = S b a)
    (hdom : ∀ i : Fin d,
      (∑ j ∈ Finset.univ.erase i, |S i j - ∑ r : Fin d, B i r * B j r|) ≤
        S i i - ∑ r : Fin d, B i r * B i r) :
    0 ≤ quadForm u (fun a b => (S a b : ℝ)) := by
  let R : Fin d → Fin d → ℚ := fun a b => S a b - ∑ r : Fin d, B a r * B b r
  let BB : Fin d → Fin d → ℚ := fun a b => ∑ r : Fin d, B a r * (1 : ℚ) * B b r
  have hBB : 0 ≤ quadForm u (fun a b => (BB a b : ℝ)) :=
    quadForm_nonneg_of_ldlt_rat u BB B (fun _ => 1) (fun _ => by norm_num) (fun _ _ => rfl)
  have hR_sym : ∀ a b : Fin d, R a b = R b a := by
    intro a b; dsimp only [R]; rw [hsym a b]
    congr 1; refine Finset.sum_congr rfl fun r _ => by ring
  have hR : 0 ≤ quadForm u (fun a b => (R a b : ℝ)) :=
    quadForm_nonneg_of_sdd_rat u R hR_sym hdom
  have hsplit : quadForm u (fun a b => (S a b : ℝ)) =
      quadForm u (fun a b => (BB a b : ℝ)) + quadForm u (fun a b => (R a b : ℝ)) := by
    unfold quadForm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [R, BB]
    push_cast
    have h1 : ∑ r : Fin d, (B a r : ℝ) * 1 * (B b r : ℝ) = ∑ r : Fin d, (B a r : ℝ) * (B b r : ℝ) :=
      Finset.sum_congr rfl fun r _ => by ring
    rw [h1]; ring
  linarith


/-- Rewrites the `(μ, L)`-smooth interpolation inequality on linear combinations of basis vectors
`u : Fin d → E` directly into `0 ≤ f xᵢ - f xⱼ + quadForm u (interpMatQ ...)`. -/
lemma interp_as_quadForm_rat {d : ℕ} (u : Fin d → E)
    (xi xj gi gj : Fin d → ℚ) (μ L : ℚ) (hμL : μ < L)
    (f : E → ℝ) (g : E → E) (x_i x_j : E)
    (hxi : x_i = ∑ a : Fin d, (xi a : ℝ) • u a)
    (hxj : x_j = ∑ a : Fin d, (xj a : ℝ) • u a)
    (hgi : g x_i = ∑ a : Fin d, (gi a : ℝ) • u a)
    (hgj : g x_j = ∑ a : Fin d, (gj a : ℝ) • u a)
    (hQ : SmoothHypoconvexInterp (μ : ℝ) (L : ℝ) f g x_i x_j) :
    0 ≤ f x_i - f x_j + quadForm u (fun a b => (interpMatQ xi xj gi gj μ L a b : ℝ)) := by
  unfold SmoothHypoconvexInterp at hQ
  have hdx : x_i - x_j = ∑ a : Fin d, ((xi a - xj a : ℚ) : ℝ) • u a := by
    rw [hxi, hxj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast; rw [sub_smul]
  have hdg : g x_i - g x_j = ∑ a : Fin d, ((gi a - gj a : ℚ) : ℝ) • u a := by
    rw [hgi, hgj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast; rw [sub_smul]
  have h1 : ⟪g x_j, x_i - x_j⟫ =
      quadForm u (fun a b => (1 / 2 : ℝ) * ((gj a : ℝ) * ((xi b - xj b : ℚ) : ℝ) +
        ((xi a - xj a : ℚ) : ℝ) * (gj b : ℝ))) := by
    rw [hgj, hdx]; exact inner_linComb_sym u (fun a => (gj a : ℝ)) (fun a => ((xi a - xj a : ℚ) : ℝ))
  have h2 : ‖g x_i - g x_j‖ ^ 2 =
      quadForm u (fun a b => ((gi a - gj a : ℚ) : ℝ) * ((gi b - gj b : ℚ) : ℝ)) := by
    rw [hdg]; exact norm_sq_linComb u (fun a => ((gi a - gj a : ℚ) : ℝ))
  have h3 : ‖x_i - x_j‖ ^ 2 =
      quadForm u (fun a b => ((xi a - xj a : ℚ) : ℝ) * ((xi b - xj b : ℚ) : ℝ)) := by
    rw [hdx]; exact norm_sq_linComb u (fun a => ((xi a - xj a : ℚ) : ℝ))
  have h4 : ⟪g x_i - g x_j, x_i - x_j⟫ =
      quadForm u (fun a b => (1 / 2 : ℝ) * (((gi a - gj a : ℚ) : ℝ) * ((xi b - xj b : ℚ) : ℝ) +
        ((xi a - xj a : ℚ) : ℝ) * ((gi b - gj b : ℚ) : ℝ))) := by
    rw [hdg, hdx]
    exact inner_linComb_sym u (fun a => ((gi a - gj a : ℚ) : ℝ)) (fun a => ((xi a - xj a : ℚ) : ℝ))
  have hLμ_ne : (L : ℝ) - (μ : ℝ) ≠ 0 := by
    have : (μ : ℝ) < (L : ℝ) := by exact_mod_cast hμL
    linarith
  have hcomb :
      -⟪g x_j, x_i - x_j⟫ -
        (1 / (2 * ((L : ℝ) - (μ : ℝ)))) *
          (‖g x_i - g x_j‖ ^ 2 + (μ : ℝ) * (L : ℝ) * ‖x_i - x_j‖ ^ 2 -
            2 * (μ : ℝ) * ⟪g x_i - g x_j, x_i - x_j⟫) =
      quadForm u (fun a b => (interpMatQ xi xj gi gj μ L a b : ℝ)) := by
    rw [h1, h2, h3, h4]
    unfold quadForm interpMatQ
    have pull_sum : ∀ (c : ℝ) (M : Fin d → Fin d → ℝ),
        c * (∑ a : Fin d, ∑ b : Fin d, M a b * ⟪u a, u b⟫) =
          ∑ a : Fin d, ∑ b : Fin d, (c * M a b) * ⟪u a, u b⟫ := by
      intro c M
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    have neg_sum : ∀ (M : Fin d → Fin d → ℝ),
        -(∑ a : Fin d, ∑ b : Fin d, M a b * ⟪u a, u b⟫) =
          ∑ a : Fin d, ∑ b : Fin d, (-M a b) * ⟪u a, u b⟫ := by
      intro M
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    have add_sum : ∀ (M N : Fin d → Fin d → ℝ),
        (∑ a : Fin d, ∑ b : Fin d, M a b * ⟪u a, u b⟫) +
        (∑ a : Fin d, ∑ b : Fin d, N a b * ⟪u a, u b⟫) =
          ∑ a : Fin d, ∑ b : Fin d, (M a b + N a b) * ⟪u a, u b⟫ := by
      intro M N
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    have sub_sum : ∀ (M N : Fin d → Fin d → ℝ),
        (∑ a : Fin d, ∑ b : Fin d, M a b * ⟪u a, u b⟫) -
        (∑ a : Fin d, ∑ b : Fin d, N a b * ⟪u a, u b⟫) =
          ∑ a : Fin d, ∑ b : Fin d, (M a b - N a b) * ⟪u a, u b⟫ := by
      intro M N
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [pull_sum ((μ : ℝ) * (L : ℝ)), pull_sum (2 * (μ : ℝ)), add_sum, sub_sum,
        pull_sum (1 / (2 * ((L : ℝ) - (μ : ℝ)))), neg_sum, sub_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    push_cast
    field_simp [hLμ_ne]
    ring
  linarith [hQ, hcomb]

lemma quadForm_add {d : ℕ} (u : Fin d → E) (A B : Fin d → Fin d → ℝ) :
    quadForm u A + quadForm u B = quadForm u (fun a b => A a b + B a b) := by
  unfold quadForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma quadForm_sub {d : ℕ} (u : Fin d → E) (A B : Fin d → Fin d → ℝ) :
    quadForm u A - quadForm u B = quadForm u (fun a b => A a b - B a b) := by
  unfold quadForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma quadForm_smul {d : ℕ} (u : Fin d → E) (c : ℝ) (A : Fin d → Fin d → ℝ) :
    c * quadForm u A = quadForm u (fun a b => c * A a b) := by
  unfold quadForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma quadForm_pullback_rat {m d : ℕ} (u : Fin d → E)
    (T : Fin m → Fin d → ℚ) (P : Fin m → Fin m → ℚ) :
    quadForm (fun i => ∑ a : Fin d, (T i a : ℝ) • u a) (fun i j => (P i j : ℝ)) =
      quadForm u (fun a b => ((∑ i : Fin m, ∑ j : Fin m, T i a * P i j * T j b : ℚ) : ℝ)) := by
  unfold quadForm
  have h1 :
      ∑ i : Fin m, ∑ j : Fin m,
        (P i j : ℝ) * ⟪∑ a : Fin d, (T i a : ℝ) • u a, ∑ b : Fin d, (T j b : ℝ) • u b⟫ =
      ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
        ((T i a : ℝ) * (P i j : ℝ) * (T j b : ℝ)) * ⟪u a, u b⟫ := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [inner_linComb_linComb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [h1]
  trans ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin m, ∑ j : Fin m,
      ((T i a : ℝ) * (P i j : ℝ) * (T j b : ℝ)) * ⟪u a, u b⟫
  · calc
      ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
          ((T i a : ℝ) * (P i j : ℝ) * (T j b : ℝ)) * ⟪u a, u b⟫
          = ∑ i : Fin m, ∑ a : Fin d, ∑ j : Fin m, ∑ b : Fin d,
              ((T i a : ℝ) * (P i j : ℝ) * (T j b : ℝ)) * ⟪u a, u b⟫ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ i : Fin m, ∑ j : Fin m, ∑ b : Fin d,
            ((T i a : ℝ) * (P i j : ℝ) * (T j b : ℝ)) * ⟪u a, u b⟫ := Finset.sum_comm
      _ = ∑ a : Fin d, ∑ i : Fin m, ∑ b : Fin d, ∑ j : Fin m,
            ((T i a : ℝ) * (P i j : ℝ) * (T j b : ℝ)) * ⟪u a, u b⟫ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin m, ∑ j : Fin m,
            ((T i a : ℝ) * (P i j : ℝ) * (T j b : ℝ)) * ⟪u a, u b⟫ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]

/-! ### 4. Universal All-`N` Shift-Invariant `3 × 3` Lyapunov Telescoping Engine -/


lemma interpMatQ_sym {d : ℕ} (xi xj gi gj : Fin d → ℚ) (μ L : ℚ) (a b : Fin d) :
    interpMatQ xi xj gi gj μ L a b = interpMatQ xi xj gi gj μ L b a := by
  unfold interpMatQ; ring

lemma lyapSStep_sym (C : AllNLyapCert) (hPsym : ∀ i j : Fin 3, C.P i j = C.P j i) (a b : Fin 4) :
    lyapSStep C a b = lyapSStep C b a := by
  dsimp only [lyapSStep]
  have h1 : ∀ (T : Fin 3 → Fin 4 → ℚ),
      ∑ i : Fin 3, ∑ j : Fin 3, T i a * C.P i j * T j b =
      ∑ i : Fin 3, ∑ j : Fin 3, T i b * C.P i j * T j a := by
    intro T
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hPsym j i]; ring
  have hUk := h1 (fun i j => match i.val, j.val with | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0)
  have hUkp1 := h1 (fun i j => match i.val, j.val with | 0, 0 => C.β | 0, 2 => -C.α | 1, 2 => 1 | 2, 3 => 1 | _, _ => 0)
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) hUk hUkp1)
    (Finset.sum_congr rfl fun r _ => ?_)) (Finset.sum_congr rfl fun j _ => by ring)
  rw [interpMatQ_sym]

lemma lyapSInit_sym (C : AllNLyapCert) (hPsym : ∀ i j : Fin 3, C.P i j = C.P j i) (a b : Fin 2) :
    lyapSInit C a b = lyapSInit C b a := by
  dsimp only [lyapSInit]
  have hdiag : (if a = b then (if a.val = 0 then C.c_g0 else C.c_g1) else (0 : ℚ)) =
      (if b = a then (if b.val = 0 then C.c_g0 else C.c_g1) else 0) := by
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  have hP : ∑ i : Fin 3, ∑ j : Fin 3,
      (match i.val, a.val with | 0, 0 => -C.α | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0) * C.P i j *
      (match j.val, b.val with | 0, 0 => -C.α | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0) =
      ∑ i : Fin 3, ∑ j : Fin 3,
      (match i.val, b.val with | 0, 0 => -C.α | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0) * C.P i j *
      (match j.val, a.val with | 0, 0 => -C.α | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hPsym j i]; ring
  rw [hdiag, interpMatQ_sym, hP]

/-- Algebraic validity predicate for an `AllNLyapCert` (purely over `ℚ`). -/
structure ValidAllNLyapCert (C : AllNLyapCert) : Prop where
  hμ : C.μ < 1
  hlam : ∀ r : Fin 6, (0 : ℚ) ≤ C.lam r
  hv : ∀ j : Fin 3, (0 : ℚ) ≤ C.v j
  hcf0 : (0 : ℚ) ≤ C.cf
  hcf1 : C.cf ≤ 1
  hf_sum : (C.lam 0 - C.lam 1) + (C.lam 2 - C.lam 3) + 2 * (C.lam 4 - C.lam 5) = 1
  hcf_eq : (C.lam 0 - C.lam 1) + (C.lam 4 - C.lam 5) = C.cf
  hc1_eq : 2 * (C.v 0 + C.v 1 + C.v 2) = C.c₁
  hPsym : ∀ i j : Fin 3, C.P i j = C.P j i
  hP_sdd : ∀ i : Fin 3,
    (∑ j ∈ Finset.univ.erase i, |C.P i j - ∑ r : Fin 3, C.BP i r * C.BP j r|) ≤
      C.P i i - ∑ r : Fin 3, C.BP i r * C.BP i r
  hS_sdd : ∀ i : Fin 4,
    (∑ j ∈ Finset.univ.erase i, |lyapSStep C i j - ∑ r : Fin 4, C.BS i r * C.BS j r|) ≤
      lyapSStep C i i - ∑ r : Fin 4, C.BS i r * C.BS i r
  hI_sdd : ∀ i : Fin 2,
    (∑ j ∈ Finset.univ.erase i, |lyapSInit C i j - ∑ r : Fin 2, C.BI i r * C.BI j r|) ≤
      lyapSInit C i i - ∑ r : Fin 2, C.BI i r * C.BI i r
  hw0 : (0 : ℚ) ≤ C.v 0 - C.c_g0
  hw1 : (0 : ℚ) ≤ C.v 1 - C.c_g1

/-- Universal All-`N` Heavy-Ball theorem (L = 1 internal version, both `with_lb` and `no_lb`). -/
private lemma all_n_heavy_ball_unit (C : AllNLyapCert) (hC : ValidAllNLyapCert C)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (C.μ : ℝ) 1 f g (x i) (x j))
    (h_hb : IsConstHeavyBall 1 (C.α : ℝ) (C.α : ℝ) (C.β : ℝ) g x)
    (extra : ℝ)
    (h_term : ∀ N : ℕ, 2 ≤ N →
      extra * (Finset.image (fun k => ‖g (x k)‖ ^ 2) (Finset.range (N + 1))).min'
        (by simp) ≤
      (1 - (C.cf : ℝ)) * (f (x N) - f_star) + (C.cf : ℝ) * (f (x (N - 1)) - f_star)) :
    ∀ N : ℕ, 2 ≤ N →
      ((-(C.c₁ : ℝ) - 2 * ((C.c_g0 : ℝ) + (C.c_g1 : ℝ)) + 2 * extra) + (C.c₁ : ℝ) * (N : ℝ)) *
        (Finset.image (fun k => ‖g (x k)‖ ^ 2) (Finset.range (N + 1))).min' (by simp)
      ≤ 2 * (f (x 0) - f_star) := by
  intro N hN
  set m := (Finset.image (fun k => ‖g (x k)‖ ^ 2) (Finset.range (N + 1))).min' (by simp) with hm_def
  have hm_le : ∀ k : ℕ, k ≤ N → m ≤ ‖g (x k)‖ ^ 2 := fun k hk =>
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
  -- State vector u k = [x k - x (k - 1), g (x (k - 1)), g (x k)]
  let uState : ℕ → Fin 3 → E := fun k i =>
    match i.val with
    | 0 => x k - x (k - 1)
    | 1 => g (x (k - 1))
    | _ => g (x k)
  -- Lyapunov potential V k = (1 - cf)(f (x k) - f_star) + cf (f (x (k - 1)) - f_star) + quadForm (uState k) P
  let V : ℕ → ℝ := fun k =>
    (1 - (C.cf : ℝ)) * (f (x k) - f_star) + (C.cf : ℝ) * (f (x (k - 1)) - f_star) +
    quadForm (uState k) (fun i j => (C.P i j : ℝ))
  -- Step 1: One-step telescoping descent V k - V (k + 1) ≥ v0 ‖g (k-1)‖² + v1 ‖g k‖² + v2 ‖g (k+1)‖²
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (C.v 0 : ℝ) * ‖g (x (k - 1))‖ ^ 2 + (C.v 1 : ℝ) * ‖g (x k)‖ ^ 2 +
        (C.v 2 : ℝ) * ‖g (x (k + 1))‖ ^ 2 ≤ V k - V (k + 1) := by
    intro k hk
    let b : Fin 4 → E := fun j =>
      match j.val with
      | 0 => x k - x (k - 1)
      | 1 => g (x (k - 1))
      | 2 => g (x k)
      | _ => g (x (k + 1))
    -- Translate coordinates by subtracting x k (shift-invariance of interpolation!)
    let f' : E → ℝ := fun z => f (z + x k)
    let g' : E → E := fun z => g (z + x k)
    have h_interp' : ∀ i j : ℕ, SmoothHypoconvexInterp (C.μ : ℝ) 1 f' g' (x i - x k) (x j - x k) := by
      intro i j
      have hi : (x i - x k) + x k = x i := sub_add_cancel _ _
      have hj : (x j - x k) + x k = x j := sub_add_cancel _ _
      have hsub : (x i - x k) - (x j - x k) = x i - x j := sub_sub_sub_cancel_right _ _ _
      unfold SmoothHypoconvexInterp f' g'
      rw [hi, hj, hsub]
      exact h_interp i j
    have h_xk1 : x (k + 1) - x k = (C.β : ℝ) • b 0 + (-(C.α : ℝ)) • b 2 := by
      have hhb := h_hb.2 k hk
      simp only [div_one] at hhb
      have : x (k + 1) - x k = -((C.α : ℝ) • g (x k)) + (C.β : ℝ) • (x k - x (k - 1)) := by
        rw [hhb]; abel
      rw [this]; simp [b, neg_smul]; abel
    -- Express the 3 shifted iterates and 3 gradients as rational linear combinations of b
    let X : Fin 3 → Fin 4 → ℚ := fun t j =>
      match t.val, j.val with
      | 0, 0 => -1 | 2, 0 => C.β | 2, 2 => -C.α | _, _ => 0
    let G : Fin 3 → Fin 4 → ℚ := fun t j =>
      match t.val, j.val with
      | 0, 1 => 1 | 1, 2 => 1 | 2, 3 => 1 | _, _ => 0
    let idx3 : Fin 3 → ℕ := fun t => match t.val with | 0 => k - 1 | 1 => k | _ => k + 1
    have hX : ∀ t : Fin 3, x (idx3 t) - x k = ∑ j : Fin 4, (X t j : ℝ) • b j := by
      intro t; fin_cases t
      · simp [idx3, X, b, Fin.sum_univ_four]
      · simp [idx3, X, b]
      · simp [idx3, X, b, Fin.sum_univ_four, h_xk1]
    have hG : ∀ t : Fin 3, g' (x (idx3 t) - x k) = ∑ j : Fin 4, (G t j : ℝ) • b j := by
      intro t; fin_cases t <;> simp [idx3, G, b, g', Fin.sum_univ_four]
    let pairs : Fin 6 → Fin 3 × Fin 3 := fun r =>
      match r.val with
      | 0 => (0, 1) | 1 => (1, 0) | 2 => (1, 2) | 3 => (2, 1) | 4 => (0, 2) | _ => (2, 0)
    have hQpair : ∀ r : Fin 6,
        0 ≤ (C.lam r : ℝ) * (f (x (idx3 (pairs r).1)) - f (x (idx3 (pairs r).2)) +
          quadForm b (fun a c => (interpMatQ (X (pairs r).1) (X (pairs r).2)
            (G (pairs r).1) (G (pairs r).2) C.μ 1 a c : ℝ))) := by
      intro r
      have hlr : (0 : ℝ) ≤ (C.lam r : ℝ) := by exact_mod_cast hC.hlam r
      have hQr := interp_as_quadForm_rat b (X (pairs r).1) (X (pairs r).2)
        (G (pairs r).1) (G (pairs r).2) C.μ 1 hC.hμ f' g'
        (x (idx3 (pairs r).1) - x k) (x (idx3 (pairs r).2) - x k)
        (hX (pairs r).1) (hX (pairs r).2) (hG (pairs r).1) (hG (pairs r).2)
        (by simpa using h_interp' (idx3 (pairs r).1) (idx3 (pairs r).2))
      have hfi : f' (x (idx3 (pairs r).1) - x k) = f (x (idx3 (pairs r).1)) := by
        simp [f']
      have hfj : f' (x (idx3 (pairs r).2) - x k) = f (x (idx3 (pairs r).2)) := by
        simp [f']
      rw [hfi, hfj] at hQr
      exact mul_nonneg hlr hQr
    have hQsum : 0 ≤ ∑ r : Fin 6, (C.lam r : ℝ) *
        (f (x (idx3 (pairs r).1)) - f (x (idx3 (pairs r).2)) +
          quadForm b (fun a c => (interpMatQ (X (pairs r).1) (X (pairs r).2)
            (G (pairs r).1) (G (pairs r).2) C.μ 1 a c : ℝ))) :=
      Finset.sum_nonneg fun r _ => hQpair r
    have hSpos : 0 ≤ quadForm b (fun a c => (lyapSStep C a c : ℝ)) :=
      quadForm_nonneg_of_cholesky_sdd b (lyapSStep C) C.BS (lyapSStep_sym C hC.hPsym) hC.hS_sdd
    -- Pullback of P at step k and k + 1
    let Uk : Fin 3 → Fin 4 → ℚ := fun i j =>
      match i.val, j.val with | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0
    let Ukp1 : Fin 3 → Fin 4 → ℚ := fun i j =>
      match i.val, j.val with | 0, 0 => C.β | 0, 2 => -C.α | 1, 2 => 1 | 2, 3 => 1 | _, _ => 0
    have hUk : uState k = fun i => ∑ a : Fin 4, (Uk i a : ℝ) • b a := by
      ext i; fin_cases i <;> simp [uState, Uk, b, Fin.sum_univ_four]
    have hUkp1 : uState (k + 1) = fun i => ∑ a : Fin 4, (Ukp1 i a : ℝ) • b a := by
      ext i; fin_cases i
      · simp [uState, Ukp1, b, Fin.sum_univ_four, h_xk1]
      · simp [uState, Ukp1, b, Fin.sum_univ_four]
      · simp [uState, Ukp1, b, Fin.sum_univ_four]
    have hPk : quadForm (uState k) (fun i j => (C.P i j : ℝ)) =
        quadForm b (fun a c => ((∑ i : Fin 3, ∑ j : Fin 3, Uk i a * C.P i j * Uk j c : ℚ) : ℝ)) := by
      rw [hUk]; exact quadForm_pullback_rat b Uk C.P
    have hPkp1 : quadForm (uState (k + 1)) (fun i j => (C.P i j : ℝ)) =
        quadForm b (fun a c => ((∑ i : Fin 3, ∑ j : Fin 3, Ukp1 i a * C.P i j * Ukp1 j c : ℚ) : ℝ)) := by
      rw [hUkp1]; exact quadForm_pullback_rat b Ukp1 C.P
    -- Express ‖g (x (idx3 j))‖² as quadForm b (G j a * G j c)
    have hgnorm : ∀ j : Fin 3, ‖g (x (idx3 j))‖ ^ 2 =
        quadForm b (fun a c => ((G j a * G j c : ℚ) : ℝ)) := by
      intro j
      have hgj : g (x (idx3 j)) = ∑ a : Fin 4, (G j a : ℝ) • b a := by
        fin_cases j <;> simp [idx3, G, b, Fin.sum_univ_four]
      rw [hgj, norm_sq_linComb]
      unfold quadForm
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by push_cast; ring
    -- Exact function-value balance
    have hf_bal :
        ((1 - (C.cf : ℝ)) * (f (x k) - f_star) + (C.cf : ℝ) * (f (x (k - 1)) - f_star)) -
        ((1 - (C.cf : ℝ)) * (f (x (k + 1)) - f_star) + (C.cf : ℝ) * (f (x k) - f_star)) =
        ∑ r : Fin 6, (C.lam r : ℝ) * (f (x (idx3 (pairs r).1)) - f (x (idx3 (pairs r).2))) := by
      have hfs : ((C.lam 0 : ℝ) - (C.lam 1 : ℝ)) + ((C.lam 2 : ℝ) - (C.lam 3 : ℝ)) +
          2 * ((C.lam 4 : ℝ) - (C.lam 5 : ℝ)) = 1 := by exact_mod_cast hC.hf_sum
      have hcf : ((C.lam 0 : ℝ) - (C.lam 1 : ℝ)) + ((C.lam 4 : ℝ) - (C.lam 5 : ℝ)) = (C.cf : ℝ) := by
        exact_mod_cast hC.hcf_eq
      rw [Fin.sum_univ_six]
      dsimp only [pairs, idx3]
      change ((1 - (C.cf : ℝ)) * (f (x k) - f_star) + (C.cf : ℝ) * (f (x (k - 1)) - f_star)) -
        ((1 - (C.cf : ℝ)) * (f (x (k + 1)) - f_star) + (C.cf : ℝ) * (f (x k) - f_star)) =
        (C.lam 0 : ℝ) * (f (x (k - 1)) - f (x k)) +
        (C.lam 1 : ℝ) * (f (x k) - f (x (k - 1))) +
        (C.lam 2 : ℝ) * (f (x k) - f (x (k + 1))) +
        (C.lam 3 : ℝ) * (f (x (k + 1)) - f (x k)) +
        (C.lam 4 : ℝ) * (f (x (k - 1)) - f (x (k + 1))) +
        (C.lam 5 : ℝ) * (f (x (k + 1)) - f (x (k - 1)))
      have h23 : ((C.lam 2 : ℝ) - (C.lam 3 : ℝ)) + ((C.lam 4 : ℝ) - (C.lam 5 : ℝ)) = 1 - (C.cf : ℝ) := by
        linarith
      linear_combination (f (x (k - 1)) - f (x k)) * hcf.symm + (f (x k) - f (x (k + 1))) * h23.symm
    -- Exact Gram-form balance
    have hQ_bal :
        quadForm (uState k) (fun i j => (C.P i j : ℝ)) -
        quadForm (uState (k + 1)) (fun i j => (C.P i j : ℝ)) -
        ((C.v 0 : ℝ) * ‖g (x (k - 1))‖ ^ 2 + (C.v 1 : ℝ) * ‖g (x k)‖ ^ 2 +
          (C.v 2 : ℝ) * ‖g (x (k + 1))‖ ^ 2) -
        ∑ r : Fin 6, (C.lam r : ℝ) * quadForm b (fun a c =>
          (interpMatQ (X (pairs r).1) (X (pairs r).2) (G (pairs r).1) (G (pairs r).2) C.μ 1 a c : ℝ)) =
        quadForm b (fun a c => (lyapSStep C a c : ℝ)) := by
      rw [hPk, hPkp1]
      have hvsum :
          (C.v 0 : ℝ) * ‖g (x (k - 1))‖ ^ 2 + (C.v 1 : ℝ) * ‖g (x k)‖ ^ 2 +
            (C.v 2 : ℝ) * ‖g (x (k + 1))‖ ^ 2 =
          ∑ j : Fin 3, (C.v j : ℝ) * quadForm b (fun a c => ((G j a * G j c : ℚ) : ℝ)) := by
        simp only [Fin.sum_univ_three]
        rw [← hgnorm 0, ← hgnorm 1, ← hgnorm 2]
        simp [idx3]
      rw [hvsum]
      unfold quadForm lyapSStep
      have h1 : ∀ (n : ℕ) (w : Fin n → ℝ) (M : Fin n → Fin 4 → Fin 4 → ℝ),
          ∑ r : Fin n, w r * (∑ a : Fin 4, ∑ c : Fin 4, M r a c * ⟪b a, b c⟫) =
          ∑ a : Fin 4, ∑ c : Fin 4, (∑ r : Fin n, w r * M r a c) * ⟪b a, b c⟫ := by
        intro n w M
        calc
          ∑ r : Fin n, w r * (∑ a : Fin 4, ∑ c : Fin 4, M r a c * ⟪b a, b c⟫)
              = ∑ r : Fin n, ∑ a : Fin 4, ∑ c : Fin 4, (w r * M r a c) * ⟪b a, b c⟫ := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => by ring
          _ = ∑ a : Fin 4, ∑ r : Fin n, ∑ c : Fin 4, (w r * M r a c) * ⟪b a, b c⟫ :=
                Finset.sum_comm
          _ = ∑ a : Fin 4, ∑ c : Fin 4, ∑ r : Fin n, (w r * M r a c) * ⟪b a, b c⟫ := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a : Fin 4, ∑ c : Fin 4, (∑ r : Fin n, w r * M r a c) * ⟪b a, b c⟫ := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_mul]
      rw [h1 3, h1 6]
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      dsimp only [Uk, Ukp1, X, G, pairs]
      push_cast
      simp only [Finset.sum_sub_distrib]
      ring
    -- Combine function balance + Gram balance!
    have hsplit :
        ∑ r : Fin 6, (C.lam r : ℝ) *
          (f (x (idx3 (pairs r).1)) - f (x (idx3 (pairs r).2)) +
            quadForm b (fun a c => (interpMatQ (X (pairs r).1) (X (pairs r).2)
              (G (pairs r).1) (G (pairs r).2) C.μ 1 a c : ℝ))) =
        (∑ r : Fin 6, (C.lam r : ℝ) * (f (x (idx3 (pairs r).1)) - f (x (idx3 (pairs r).2)))) +
        (∑ r : Fin 6, (C.lam r : ℝ) * quadForm b (fun a c =>
          (interpMatQ (X (pairs r).1) (X (pairs r).2) (G (pairs r).1) (G (pairs r).2) C.μ 1 a c : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hVk : V k - V (k + 1) -
        ((C.v 0 : ℝ) * ‖g (x (k - 1))‖ ^ 2 + (C.v 1 : ℝ) * ‖g (x k)‖ ^ 2 +
          (C.v 2 : ℝ) * ‖g (x (k + 1))‖ ^ 2) =
        (∑ r : Fin 6, (C.lam r : ℝ) *
          (f (x (idx3 (pairs r).1)) - f (x (idx3 (pairs r).2)) +
            quadForm b (fun a c => (interpMatQ (X (pairs r).1) (X (pairs r).2)
              (G (pairs r).1) (G (pairs r).2) C.μ 1 a c : ℝ)))) +
        quadForm b (fun a c => (lyapSStep C a c : ℝ)) := by
      simp only [V, Nat.add_sub_cancel]
      linarith [hf_bal, hQ_bal, hsplit]
    linarith [hVk, hQsum, hSpos]

  -- Step 2: Initial boundary V 1 ≤ f (x 0) - f_star + c_g0 ‖g 0‖² + c_g1 ‖g 1‖²
  have hinit : V 1 ≤ (f (x 0) - f_star) + (C.c_g0 : ℝ) * ‖g (x 0)‖ ^ 2 + (C.c_g1 : ℝ) * ‖g (x 1)‖ ^ 2 := by
    let b0 : Fin 2 → E := fun j => if j.val = 0 then g (x 0) else g (x 1)
    let f0 : E → ℝ := fun z => f (z + x 0)
    let g0_fn : E → E := fun z => g (z + x 0)
    have h_i01 : SmoothHypoconvexInterp (C.μ : ℝ) 1 f0 g0_fn (0 : E) (x 1 - x 0) := by
      have h0 := h_interp 0 1
      unfold SmoothHypoconvexInterp at h0 ⊢
      have hsub : (0 : E) - (x 1 - x 0) = x 0 - x 1 := by abel
      have h1 : (0 : E) + x 0 = x 0 := zero_add _
      have h2 : (x 1 - x 0) + x 0 = x 1 := sub_add_cancel _ _
      simpa only [f0, g0_fn, h1, h2, hsub] using h0
    have hx1 : x 1 - x 0 = (-(C.α : ℝ)) • b0 0 := by
      have h1 := h_hb.1
      simp only [div_one] at h1
      rw [h1]; simp [b0, neg_smul]
    let x0q : Fin 2 → ℚ := fun _ => 0
    let x1q : Fin 2 → ℚ := fun j => if j.val = 0 then -C.α else 0
    let g0q : Fin 2 → ℚ := fun j => if j.val = 0 then 1 else 0
    let g1q : Fin 2 → ℚ := fun j => if j.val = 1 then 1 else 0
    have hQ01 := interp_as_quadForm_rat b0 x0q x1q g0q g1q C.μ 1 hC.hμ f0 g0_fn (0 : E) (x 1 - x 0)
      (by simp [x0q])
      (by simp [x1q, b0, Fin.sum_univ_two, hx1])
      (by simp [g0q, b0, g0_fn, Fin.sum_univ_two])
      (by simp [g1q, b0, g0_fn, Fin.sum_univ_two])
      (by simpa using h_i01)
    have hQ01' : 0 ≤ f (x 0) - f (x 1) + quadForm b0 (fun a c => (interpMatQ x0q x1q g0q g1q C.μ 1 a c : ℝ)) := by
      simpa [f0] using hQ01
    have h1mcf : 0 ≤ (1 - (C.cf : ℝ)) := by
      have : (C.cf : ℝ) ≤ 1 := by exact_mod_cast hC.hcf1
      linarith
    have hSinit : 0 ≤ quadForm b0 (fun a c => (lyapSInit C a c : ℝ)) :=
      quadForm_nonneg_of_cholesky_sdd b0 (lyapSInit C) C.BI (lyapSInit_sym C hC.hPsym) hC.hI_sdd
    let U1 : Fin 3 → Fin 2 → ℚ := fun i j =>
      match i.val, j.val with | 0, 0 => -C.α | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0
    have hU1 : uState 1 = fun i => ∑ a : Fin 2, (U1 i a : ℝ) • b0 a := by
      ext i; fin_cases i
      · simp [uState, U1, b0, Fin.sum_univ_two, hx1]
      · simp [uState, U1, b0, Fin.sum_univ_two]
      · simp [uState, U1, b0, Fin.sum_univ_two]
    have hP1 : quadForm (uState 1) (fun i j => (C.P i j : ℝ)) =
        quadForm b0 (fun a c => ((∑ i : Fin 3, ∑ j : Fin 3, U1 i a * C.P i j * U1 j c : ℚ) : ℝ)) := by
      rw [hU1]; exact quadForm_pullback_rat b0 U1 C.P
    have hdiag : (C.c_g0 : ℝ) * ‖g (x 0)‖ ^ 2 + (C.c_g1 : ℝ) * ‖g (x 1)‖ ^ 2 =
        quadForm b0 (fun a c => if a = c then (if a.val = 0 then (C.c_g0 : ℝ) else (C.c_g1 : ℝ)) else 0) := by
      unfold quadForm
      simp [Fin.sum_univ_two, b0]
    have hI_eq :
        ((C.c_g0 : ℝ) * ‖g (x 0)‖ ^ 2 + (C.c_g1 : ℝ) * ‖g (x 1)‖ ^ 2) -
        (1 - (C.cf : ℝ)) * quadForm b0 (fun a c => (interpMatQ x0q x1q g0q g1q C.μ 1 a c : ℝ)) -
        quadForm (uState 1) (fun i j => (C.P i j : ℝ)) =
        quadForm b0 (fun a c => (lyapSInit C a c : ℝ)) := by
      rw [hdiag, hP1]
      unfold quadForm lyapSInit
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      dsimp only [U1, x0q, x1q, g0q, g1q]
      fin_cases a <;> fin_cases c <;> simp <;> ring
    have h1mcfQ : 0 ≤ (1 - (C.cf : ℝ)) * (f (x 0) - f (x 1) +
        quadForm b0 (fun a c => (interpMatQ x0q x1q g0q g1q C.μ 1 a c : ℝ))) :=
      mul_nonneg h1mcf hQ01'
    have hV1 : V 1 = (1 - (C.cf : ℝ)) * (f (x 1) - f_star) + (C.cf : ℝ) * (f (x 0) - f_star) +
        quadForm (uState 1) (fun i j => (C.P i j : ℝ)) := rfl
    linarith [hV1, hI_eq, h1mcfQ, hSinit]

  -- Step 3: Terminal lower bound V N ≥ extra * m
  have hVN : extra * m ≤ V N := by
    have hPN : 0 ≤ quadForm (uState N) (fun i j => (C.P i j : ℝ)) :=
      quadForm_nonneg_of_cholesky_sdd (uState N) C.P C.BP hC.hPsym hC.hP_sdd
    have ht := h_term N hN
    linarith [hPN, ht]

  -- Step 4: Telescope ∑_{j=0}^{N-2} (V (j + 1) - V (j + 2)) = V 1 - V N
  have htelesc :
      ∑ j ∈ Finset.range (N - 1),
        ((C.v 0 : ℝ) * ‖g (x j)‖ ^ 2 + (C.v 1 : ℝ) * ‖g (x (j + 1))‖ ^ 2 +
          (C.v 2 : ℝ) * ‖g (x (j + 2))‖ ^ 2) ≤ V 1 - V N := by
    have hsum_le :
        ∑ j ∈ Finset.range (N - 1),
          ((C.v 0 : ℝ) * ‖g (x j)‖ ^ 2 + (C.v 1 : ℝ) * ‖g (x (j + 1))‖ ^ 2 +
            (C.v 2 : ℝ) * ‖g (x (j + 2))‖ ^ 2) ≤
        ∑ j ∈ Finset.range (N - 1), (V (j + 1) - V (j + 2)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa using hstep (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
    have htel : ∑ j ∈ Finset.range (N - 1), (V (j + 1) - V (j + 2)) = V 1 - V N := by
      have hsub := Finset.sum_range_sub' (fun j => V (j + 1)) (N - 1)
      have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
      rw [hN1] at hsub
      simpa using hsub
    linarith [hsum_le, htel]

  -- Step 5: Bound sum of gradient norms from below by m after subtracting c_g0, c_g1
  have hv0 : (0 : ℝ) ≤ (C.v 0 : ℝ) := by exact_mod_cast hC.hv 0
  have hv1 : (0 : ℝ) ≤ (C.v 1 : ℝ) := by exact_mod_cast hC.hv 1
  have hv2 : (0 : ℝ) ≤ (C.v 2 : ℝ) := by exact_mod_cast hC.hv 2
  have hw0 : (0 : ℝ) ≤ (C.v 0 : ℝ) - (C.c_g0 : ℝ) := by exact_mod_cast hC.hw0
  have hw1 : (0 : ℝ) ≤ (C.v 1 : ℝ) - (C.c_g1 : ℝ) := by exact_mod_cast hC.hw1
  have htail_ge :
      (((N - 1 : ℕ) : ℝ) * ((C.v 0 : ℝ) + (C.v 1 : ℝ) + (C.v 2 : ℝ)) -
        ((C.c_g0 : ℝ) + (C.c_g1 : ℝ))) * m ≤
      (∑ j ∈ Finset.range (N - 1),
        ((C.v 0 : ℝ) * ‖g (x j)‖ ^ 2 + (C.v 1 : ℝ) * ‖g (x (j + 1))‖ ^ 2 +
          (C.v 2 : ℝ) * ‖g (x (j + 2))‖ ^ 2)) -
      ((C.c_g0 : ℝ) * ‖g (x 0)‖ ^ 2 + (C.c_g1 : ℝ) * ‖g (x 1)‖ ^ 2) := by
    have hsplit1 : N - 1 = 1 + (N - 2) := by omega
    have hsum_split :
        ∑ j ∈ Finset.range (N - 1),
          ((C.v 0 : ℝ) * ‖g (x j)‖ ^ 2 + (C.v 1 : ℝ) * ‖g (x (j + 1))‖ ^ 2 +
            (C.v 2 : ℝ) * ‖g (x (j + 2))‖ ^ 2) =
        ((C.v 0 : ℝ) * ‖g (x 0)‖ ^ 2 + (C.v 1 : ℝ) * ‖g (x 1)‖ ^ 2 + (C.v 2 : ℝ) * ‖g (x 2)‖ ^ 2) +
        ∑ j ∈ Finset.range (N - 2),
          ((C.v 0 : ℝ) * ‖g (x (j + 1))‖ ^ 2 + (C.v 1 : ℝ) * ‖g (x (j + 2))‖ ^ 2 +
            (C.v 2 : ℝ) * ‖g (x (j + 3))‖ ^ 2) := by
      rw [hsplit1, Finset.sum_range_add, Finset.sum_range_one]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
      simp only [Nat.add_comm 1, add_assoc]
    rw [hsum_split]
    have hrest :
        ((N - 2 : ℕ) : ℝ) * ((C.v 0 : ℝ) + (C.v 1 : ℝ) + (C.v 2 : ℝ)) * m ≤
        ∑ j ∈ Finset.range (N - 2),
          ((C.v 0 : ℝ) * ‖g (x (j + 1))‖ ^ 2 + (C.v 1 : ℝ) * ‖g (x (j + 2))‖ ^ 2 +
            (C.v 2 : ℝ) * ‖g (x (j + 3))‖ ^ 2) := by
      have hconst :
          ((N - 2 : ℕ) : ℝ) * ((C.v 0 : ℝ) + (C.v 1 : ℝ) + (C.v 2 : ℝ)) * m =
          ∑ _j ∈ Finset.range (N - 2), (((C.v 0 : ℝ) + (C.v 1 : ℝ) + (C.v 2 : ℝ)) * m) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [hconst]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j < N - 2 := Finset.mem_range.mp hj
      have ha := hm_le (j + 1) (by omega)
      have hb := hm_le (j + 2) (by omega)
      have hc := hm_le (j + 3) (by omega)
      nlinarith
    have h0 := hm_le 0 (by omega)
    have h1 := hm_le 1 (by omega)
    have h2 := hm_le 2 (by omega)
    have hNcast : ((N - 1 : ℕ) : ℝ) = ((N - 2 : ℕ) : ℝ) + 1 := by
      have : N - 1 = (N - 2) + 1 := by omega
      exact_mod_cast this
    rw [hNcast]
    nlinarith
  have hc1_eq : (C.v 0 : ℝ) + (C.v 1 : ℝ) + (C.v 2 : ℝ) = (C.c₁ : ℝ) / 2 := by
    have : 2 * ((C.v 0 : ℝ) + (C.v 1 : ℝ) + (C.v 2 : ℝ)) = (C.c₁ : ℝ) := by
      exact_mod_cast hC.hc1_eq
    linarith
  have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hc1_eq, hN1_cast] at htail_ge
  linarith [htail_ge, htelesc, hinit, hVN]

/-- **Universal All-`N` Constant Heavy-Ball Theorem (with global descent lower bound)**:
For ANY real inner product space `E`, ANY `L > 0`, and ANY `(μ L, L)`-smooth function `f`
with `f (x k) - f_star ≥ (1 / (2 L)) ‖g (x k)‖²`, constant Heavy-Ball satisfies for ALL `N ≥ 2`:
`∃ k : ℕ, k ≤ N ∧ ‖g (x k)‖ ^ 2 ≤ (2 * L / (c0_with_lb + c₁ * N)) * (f (x 0) - f_star)`. -/
theorem all_n_heavy_ball_with_lb (C : AllNLyapCert) (hC : ValidAllNLyapCert C)
    (hc_pos : ∀ N : ℕ, 2 ≤ N →
      (0 : ℝ) < (-(C.c₁ : ℝ) - 2 * ((C.c_g0 : ℝ) + (C.c_g1 : ℝ)) + 1) + (C.c₁ : ℝ) * (N : ℝ))
    {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp ((C.μ : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : ℕ, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star)
    (h_hb : IsConstHeavyBall L (C.α : ℝ) (C.α : ℝ) (C.β : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / ((-(C.c₁ : ℝ) - 2 * ((C.c_g0 : ℝ) + (C.c_g1 : ℝ)) + 1) + (C.c₁ : ℝ) * (N : ℝ))) *
          (f (x 0) - f_star) := by
  intro N hN
  let f' : E → ℝ := fun z => (1 / L) * f z
  let g' : E → E := fun z => (1 / L) • g z
  let fs' : ℝ := (1 / L) * f_star
  have hμr : (C.μ : ℝ) < 1 := by exact_mod_cast hC.hμ
  have h_interp' : ∀ i j : ℕ, SmoothHypoconvexInterp (C.μ : ℝ) 1 f' g' (x i) (x j) :=
    fun i j => smoothHypoconvexInterp_rescale hL hμr (h_interp i j)
  have h_hb' : IsConstHeavyBall 1 (C.α : ℝ) (C.α : ℝ) (C.β : ℝ) g' x := by
    refine ⟨?_, ?_⟩
    · have h1 := h_hb.1
      simp only [div_one, g']
      rw [h1, smul_smul]; congr 2; ring
    · intro k hk
      have h2 := h_hb.2 k hk
      simp only [div_one, g']
      rw [h2, smul_smul]; congr 3; ring
  have h_lb' : ∀ k : ℕ, (1 / 2 : ℝ) * ‖g' (x k)‖ ^ 2 ≤ f' (x k) - fs' := by
    intro k
    have hk := h_lb k
    have hgn : ‖g' (x k)‖ ^ 2 = (1 / L) ^ 2 * ‖g (x k)‖ ^ 2 := by
      simp only [g', norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL), mul_pow]
    rw [hgn]
    have hmul : (1 / L) * ((1 / (2 * L)) * ‖g (x k)‖ ^ 2) ≤ (1 / L) * (f (x k) - f_star) :=
      mul_le_mul_of_nonneg_left hk (le_of_lt (one_div_pos.mpr hL))
    have hLne : L ≠ 0 := ne_of_gt hL
    have hlhs : (1 / 2 : ℝ) * ((1 / L) ^ 2 * ‖g (x k)‖ ^ 2) =
        (1 / L) * ((1 / (2 * L)) * ‖g (x k)‖ ^ 2) := by field_simp [hLne]
    have hrhs : f' (x k) - fs' = (1 / L) * (f (x k) - f_star) := by simp [f', fs']; ring
    linarith
  have h_term : ∀ M : ℕ, 2 ≤ M →
      (1 / 2 : ℝ) * (Finset.image (fun k => ‖g' (x k)‖ ^ 2) (Finset.range (M + 1))).min'
        (by simp) ≤
      (1 - (C.cf : ℝ)) * (f' (x M) - fs') + (C.cf : ℝ) * (f' (x (M - 1)) - fs') := by
    intro M hM
    set m' := (Finset.image (fun k => ‖g' (x k)‖ ^ 2) (Finset.range (M + 1))).min' (by simp)
    have hM0 : m' ≤ ‖g' (x M)‖ ^ 2 :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨M, Finset.mem_range.mpr (Nat.lt_succ_self M), rfl⟩)
    have hM1 : m' ≤ ‖g' (x (M - 1))‖ ^ 2 :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨M - 1, Finset.mem_range.mpr (by omega), rfl⟩)
    have hcf0 : (0 : ℝ) ≤ (C.cf : ℝ) := by exact_mod_cast hC.hcf0
    have hcf1 : (C.cf : ℝ) ≤ 1 := by exact_mod_cast hC.hcf1
    have hlbM := h_lb' M
    have hlbM1 := h_lb' (M - 1)
    nlinarith
  have hbound := all_n_heavy_ball_unit C hC f' g' x fs' h_interp' h_hb' (1 / 2 : ℝ) h_term N hN
  set S := Finset.image (fun k => ‖g' (x k)‖ ^ 2) (Finset.range (N + 1))
  have hmem : S.min' (by simp [S]) ∈ S := Finset.min'_mem S (by simp [S])
  rcases Finset.mem_image.mp hmem with ⟨k, hk_range, hk_eq⟩
  refine ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range), ?_⟩
  rw [← hk_eq] at hbound
  have hgn : ‖g' (x k)‖ ^ 2 = (1 / L) ^ 2 * ‖g (x k)‖ ^ 2 := by
    simp only [g', norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL), mul_pow]
  rw [hgn] at hbound
  set denom := (-(C.c₁ : ℝ) - 2 * ((C.c_g0 : ℝ) + (C.c_g1 : ℝ)) + 1) + (C.c₁ : ℝ) * (N : ℝ)
  have hden : 0 < denom := hc_pos N hN
  have hbound' : denom * ((1 / L) ^ 2 * ‖g (x k)‖ ^ 2) ≤ 2 * ((1 / L) * (f (x 0) - f_star)) := by
    have hf0 : f' (x 0) - fs' = (1 / L) * (f (x 0) - f_star) := by simp [f', fs']; ring
    have hd_eq : -(C.c₁ : ℝ) - 2 * ((C.c_g0 : ℝ) + (C.c_g1 : ℝ)) + 2 * (1 / 2 : ℝ) +
        (C.c₁ : ℝ) * (N : ℝ) = denom := by simp [denom]
    linarith [hbound, hf0, hd_eq]
  have hLne : L ≠ 0 := ne_of_gt hL
  have hden_ne : denom ≠ 0 := ne_of_gt hden
  have hmul : denom * ‖g (x k)‖ ^ 2 ≤ 2 * L * (f (x 0) - f_star) := by
    have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
    have h1 := mul_le_mul_of_nonneg_left hbound' (le_of_lt hL2)
    have hlhs : L ^ 2 * (denom * ((1 / L) ^ 2 * ‖g (x k)‖ ^ 2)) = denom * ‖g (x k)‖ ^ 2 := by
      field_simp [hLne]
    have hrhs : L ^ 2 * (2 * ((1 / L) * (f (x 0) - f_star))) = 2 * L * (f (x 0) - f_star) := by
      field_simp [hLne]
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith

/-- **Universal All-`N` Constant Heavy-Ball Theorem (assuming ONLY `f (x k) ≥ f_star`)**:
Matches the Abbaszadehpeivasti–de Klerk–Zamani (2022) & Rotaru–Glineur–Patrinos (2026)
convention without requiring the extra descent lower bound `f (x k) - f_star ≥ ‖g k‖² / (2 L)`. -/
theorem all_n_heavy_ball_no_lb (C : AllNLyapCert) (hC : ValidAllNLyapCert C)
    (hc_pos : ∀ N : ℕ, 2 ≤ N →
      (0 : ℝ) < (-(C.c₁ : ℝ) - 2 * ((C.c_g0 : ℝ) + (C.c_g1 : ℝ))) + (C.c₁ : ℝ) * (N : ℝ))
    {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp ((C.μ : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : ℕ, f_star ≤ f (x k))
    (h_hb : IsConstHeavyBall L (C.α : ℝ) (C.α : ℝ) (C.β : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / ((-(C.c₁ : ℝ) - 2 * ((C.c_g0 : ℝ) + (C.c_g1 : ℝ))) + (C.c₁ : ℝ) * (N : ℝ))) *
          (f (x 0) - f_star) := by
  intro N hN
  let f' : E → ℝ := fun z => (1 / L) * f z
  let g' : E → E := fun z => (1 / L) • g z
  let fs' : ℝ := (1 / L) * f_star
  have hμr : (C.μ : ℝ) < 1 := by exact_mod_cast hC.hμ
  have h_interp' : ∀ i j : ℕ, SmoothHypoconvexInterp (C.μ : ℝ) 1 f' g' (x i) (x j) :=
    fun i j => smoothHypoconvexInterp_rescale hL hμr (h_interp i j)
  have h_hb' : IsConstHeavyBall 1 (C.α : ℝ) (C.α : ℝ) (C.β : ℝ) g' x := by
    refine ⟨?_, ?_⟩
    · have h1 := h_hb.1; simp only [div_one, g']; rw [h1, smul_smul]; congr 2; ring
    · intro k hk; have h2 := h_hb.2 k hk; simp only [div_one, g']; rw [h2, smul_smul]; congr 3; ring
  have h_term : ∀ M : ℕ, 2 ≤ M →
      (0 : ℝ) * (Finset.image (fun k => ‖g' (x k)‖ ^ 2) (Finset.range (M + 1))).min' (by simp) ≤
      (1 - (C.cf : ℝ)) * (f' (x M) - fs') + (C.cf : ℝ) * (f' (x (M - 1)) - fs') := by
    intro M _
    have hcf0 : (0 : ℝ) ≤ (C.cf : ℝ) := by exact_mod_cast hC.hcf0
    have hcf1 : (C.cf : ℝ) ≤ 1 := by exact_mod_cast hC.hcf1
    have hM0 : 0 ≤ f' (x M) - fs' := by
      have : f' (x M) - fs' = (1 / L) * (f (x M) - f_star) := by simp [f', fs']; ring
      rw [this]; exact mul_nonneg (le_of_lt (one_div_pos.mpr hL)) (sub_nonneg.mpr (h_lb M))
    have hM1 : 0 ≤ f' (x (M - 1)) - fs' := by
      have : f' (x (M - 1)) - fs' = (1 / L) * (f (x (M - 1)) - f_star) := by simp [f', fs']; ring
      rw [this]; exact mul_nonneg (le_of_lt (one_div_pos.mpr hL)) (sub_nonneg.mpr (h_lb (M - 1)))
    nlinarith
  have hbound := all_n_heavy_ball_unit C hC f' g' x fs' h_interp' h_hb' 0 h_term N hN
  set S := Finset.image (fun k => ‖g' (x k)‖ ^ 2) (Finset.range (N + 1))
  have hmem : S.min' (by simp [S]) ∈ S := Finset.min'_mem S (by simp [S])
  rcases Finset.mem_image.mp hmem with ⟨k, hk_range, hk_eq⟩
  refine ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range), ?_⟩
  rw [← hk_eq] at hbound
  have hgn : ‖g' (x k)‖ ^ 2 = (1 / L) ^ 2 * ‖g (x k)‖ ^ 2 := by
    simp only [g', norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL), mul_pow]
  rw [hgn] at hbound
  set denom := (-(C.c₁ : ℝ) - 2 * ((C.c_g0 : ℝ) + (C.c_g1 : ℝ))) + (C.c₁ : ℝ) * (N : ℝ)
  have hden : 0 < denom := hc_pos N hN
  have hbound' : denom * ((1 / L) ^ 2 * ‖g (x k)‖ ^ 2) ≤ 2 * ((1 / L) * (f (x 0) - f_star)) := by
    have hf0 : f' (x 0) - fs' = (1 / L) * (f (x 0) - f_star) := by simp [f', fs']; ring
    have hd_eq : -(C.c₁ : ℝ) - 2 * ((C.c_g0 : ℝ) + (C.c_g1 : ℝ)) + 2 * (0 : ℝ) +
        (C.c₁ : ℝ) * (N : ℝ) = denom := by simp [denom]
    linarith [hbound, hf0, hd_eq]
  have hLne : L ≠ 0 := ne_of_gt hL
  have hmul : denom * ‖g (x k)‖ ^ 2 ≤ 2 * L * (f (x 0) - f_star) := by
    have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
    have h1 := mul_le_mul_of_nonneg_left hbound' (le_of_lt hL2)
    have hlhs : L ^ 2 * (denom * ((1 / L) ^ 2 * ‖g (x k)‖ ^ 2)) = denom * ‖g (x k)‖ ^ 2 := by
      field_simp [hLne]
    have hrhs : L ^ 2 * (2 * ((1 / L) * (f (x 0) - f_star))) = 2 * L * (f (x 0) - f_star) := by
      field_simp [hLne]
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith

/-! ### 5. Exact Constant-GD Minimax Slope & Universal Cubic SOS Dominance -/

/-- Exact 1-step minimax gradient descent asymptotic slope `c_GD(h; μ)` for `h ∈ (0, 2 / (1 + μ))`
on `(μ, 1)`-smooth hypoconvex/nonconvex functions (Abbaszadehpeivasti–de Klerk–Zamani 2022;
Rotaru–Glineur–Patrinos 2026). For `μ = -1`, `cGD (-1) h = 2 h - h³ / 2`, maximized at
`h* = 2 / √3` with exact value `8 / (3 √3)`. -/
def cGD (μ h : ℝ) : ℝ :=
  h * (4 - 2 * (1 + μ) * h + μ * h ^ 2) / (2 - (1 + μ) * h)

/-- Universal cubic SOS dominance lemma: if `(-μ h + r)(h - h₀)² + s h + t` equals
`c₁ (2 - (1 + μ) h) - h (4 - 2 (1 + μ) h + μ h²)` with `μ < 0, r > 0, s ≥ 0, t > 0`,
then `cGD μ h < c₁` for EVERY stepsize `h ≥ 0` with `(1 + μ) h < 2`. -/
lemma gd_cubic_dominance {μ c₁ h₀ r s t : ℝ} (hμ : μ < 0)
    (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 < t)
    (hid : ∀ h : ℝ,
      c₁ * (2 - (1 + μ) * h) - h * (4 - 2 * (1 + μ) * h + μ * h ^ 2) =
      (-μ * h + r) * (h - h₀) ^ 2 + s * h + t) :
    ∀ h : ℝ, 0 ≤ h → (1 + μ) * h < 2 → cGD μ h < c₁ := by
  intro h hh hdom
  unfold cGD
  have hden : 0 < 2 - (1 + μ) * h := sub_pos.mpr hdom
  rw [div_lt_iff₀ hden]
  have hpoly : 0 < (-μ * h + r) * (h - h₀) ^ 2 + s * h + t := by
    have h1 : 0 < -μ * h + r := by nlinarith
    have h2 : 0 ≤ (-μ * h + r) * (h - h₀) ^ 2 := mul_nonneg (le_of_lt h1) (sq_nonneg _)
    have h3 : 0 ≤ s * h := mul_nonneg hs hh
    linarith
  linarith [hid h]

/-- At `μ = -1`, `cGD (-1) (2 / √3) = 8 / (3 √3)`. -/
lemma cGD_m1_peak : cGD (-1) (2 / Real.sqrt 3) = 8 / (3 * Real.sqrt 3) := by
  unfold cGD
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  nlinarith [h3]

/-- At `μ = -1`, `cGD (-1) h ≤ 8 / (3 √3)` for every stepsize `h ≥ 0`. -/
lemma cGD_m1_le_peak {h : ℝ} (hh : 0 ≤ h) : cGD (-1) h ≤ 8 / (3 * Real.sqrt 3) := by
  unfold cGD
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt h3pos
  have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff :
      8 / (3 * Real.sqrt 3) - h * (4 - 2 * (1 + (-1 : ℝ)) * h + (-1 : ℝ) * h ^ 2) /
          (2 - (1 + (-1 : ℝ)) * h) =
        (1 / 2 : ℝ) * (h + 4 / Real.sqrt 3) * (h - 2 / Real.sqrt 3) ^ 2 := by
    have h3cu : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3sq]
    field_simp [h3ne]
    ring_nf
    rw [h3cu, h3sq]
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (h + 4 / Real.sqrt 3) * (h - 2 / Real.sqrt 3) ^ 2 := by
    have h1 : 0 ≤ h + 4 / Real.sqrt 3 := by positivity
    exact mul_nonneg (mul_nonneg (by norm_num) h1) (sq_nonneg _)
  linarith

/-- Generic exact crossover lemma: if `c₀ ≤ 1` and at integer `N₀ ≥ 1` the effective slope
`c₁ - (1 - c₀) / N₀` strictly dominates `cGD μ h`, then for every `N ≥ N₀`, the Heavy-Ball
denominator strictly exceeds the constant-GD denominator under BOTH `with_lb` and `no_lb`. -/
lemma crossover_from_eff_slope {μ c₀ c₁ : ℝ} {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hc₀ : c₀ ≤ 1)
    (heff : ∀ h : ℝ, 0 ≤ h → (1 + μ) * h < 2 → cGD μ h < c₁ - (1 - c₀) / (N₀ : ℝ)) :
    ∀ N : ℕ, N₀ ≤ N → ∀ h : ℝ, 0 ≤ h → (1 + μ) * h < 2 →
      (1 : ℝ) + cGD μ h * (N : ℝ) < c₀ + c₁ * (N : ℝ) ∧
      cGD μ h * (N : ℝ) < (c₀ - 1) + c₁ * (N : ℝ) := by
  intro N hN h hh hdom
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN₀)
  have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hN0_pos hN_ge
  have hlt := heff h hh hdom
  have h1 : cGD μ h * (N : ℝ) < (c₁ - (1 - c₀) / (N₀ : ℝ)) * (N : ℝ) :=
    mul_lt_mul_of_pos_right hlt hN_pos
  have h2 : (1 - c₀) / (N : ℝ) ≤ (1 - c₀) / (N₀ : ℝ) :=
    div_le_div_of_nonneg_left (by linarith) hN0_pos hN_ge
  have h3 : 1 - c₀ ≤ ((1 - c₀) / (N₀ : ℝ)) * (N : ℝ) := by
    have := mul_le_mul_of_nonneg_right h2 (le_of_lt hN_pos)
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    rw [div_mul_cancel₀ _ hNne] at this
    exact this
  constructor <;> nlinarith

end NonconvexHBPEP

