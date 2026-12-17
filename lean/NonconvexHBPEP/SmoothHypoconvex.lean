module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import NonconvexHBPEP.Core

@[expose] public section

/-!
# First-Principles Derivation of `SmoothHypoconvexInterp` and the Global Descent Lower Bound

Proves **from first principles** on any real inner product space `E` (using only Mathlib's
Fréchet derivative `HasFDerivAt` and convexity `ConvexOn`) that:

1. **Descent Lemma (`lipschitzGrad_descent_lemma`)**: Any differentiable function `f : E → ℝ`
   with `L`-Lipschitz gradient satisfies
   `f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2`.
2. **Global Descent Lower Bound (`lipschitzGrad_global_lb`, `smoothHypoconvex_global_lb`)**:
   If additionally `∀ z, f_star ≤ f z` and `0 < L`, then
   `(1 / (2 * L)) * ‖g x‖ ^ 2 ≤ f x - f_star` for all `x : E`.
3. **Baillon–Haddad Cocoercivity (`convex_descent_cocoercive`)**: Any differentiable convex
   function satisfying an `M`-descent lemma (`M > 0`) satisfies
   `0 ≤ h x - h y - ⟪gh y, x - y⟫ - (1 / (2 * M)) * ‖gh x - gh y‖ ^ 2`.
4. **Taylor–Hendrickx–Glineur Interpolation (`lipschitzGrad_imp_smoothNonconvexInterp`,
   `smoothHypoconvex_imp_interp`)**:
   - Every `L`-Lipschitz-gradient function (`L > 0`) satisfies `SmoothHypoconvexInterp (-L) L f g x y`.
   - Every `(μ, L)`-smooth (hypo)convex function (`μ < L`, i.e. `f - (μ/2)‖·‖²` convex and
     `(L/2)‖·‖² - f` convex) satisfies `SmoothHypoconvexInterp μ L f g x y`.
-/

noncomputable section

open scoped RealInnerProductSpace
open Filter

namespace NonconvexHBPEP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `f` is Fréchet differentiable at `x` with Riesz gradient `g : E`, i.e.,
`HasFDerivAt f (innerSL ℝ g) x`. -/
def HasGradAt (f : E → ℝ) (g : E) (x : E) : Prop :=
  HasFDerivAt f (innerSL ℝ g) x

/-- Directional derivative along a line segment `t ↦ x + t • d`. -/
lemma hasDerivAt_line {f : E → ℝ} {g : E → E}
    (hgrad : ∀ z, HasGradAt f (g z) z) (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • d)) ⟪g (x + t • d), d⟫ t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have hg : HasFDerivAt f (innerSL ℝ (g (x + t • d))) (x + t • d) := hgrad (x + t • d)
  exact hg.comp_hasDerivAt t hline

/-- The quadratic `z ↦ (1 / 2) * ‖z‖ ^ 2` has exact Riesz gradient `z` everywhere. -/
lemma hasGradAt_half_norm_sq (x : E) :
    HasGradAt (fun z : E => (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  unfold HasGradAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : E,
      (1 / 2 : ℝ) * ‖x + h‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - (innerSL ℝ x) h =
        (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    intro h
    rw [norm_add_sq_real]
    simp only [innerSL_apply_apply]
    ring
  simp_rw [hrem]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : 0 < 2 * c)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

/-- The scaled quadratic `z ↦ (c / 2) * ‖z‖ ^ 2` has exact Riesz gradient `c • z` everywhere. -/
lemma hasGradAt_scaled_half_norm_sq (c : ℝ) (x : E) :
    HasGradAt (fun z : E => (c / 2) * ‖z‖ ^ 2) (c • x) x := by
  unfold HasGradAt
  have h1 : HasFDerivAt (fun z : E => c * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) (c • innerSL ℝ x) x :=
    (hasGradAt_half_norm_sq x).const_mul c
  convert h1 using 1
  · ext w; ring
  · ext v; simp

lemma hasGradAt_sub {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (h₁ : HasGradAt f₁ g₁ x) (h₂ : HasGradAt f₂ g₂ x) :
    HasGradAt (fun z => f₁ z - f₂ z) (g₁ - g₂) x := by
  unfold HasGradAt at h₁ h₂ ⊢
  convert h₁.sub h₂ using 1
  ext v; simp

lemma hasGradAt_neg {f : E → ℝ} {g x : E} (hf : HasGradAt f g x) :
    HasGradAt (fun z => -f z) (-g) x := by
  unfold HasGradAt at hf ⊢
  convert hf.neg using 1
  ext v; simp

private lemma norm_sq_quad_id (u v : E) :
    ‖v‖ ^ 2 - ‖u‖ ^ 2 - 2 * ⟪u, v - u⟫ = ‖v - u‖ ^ 2 := by
  have h1 : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real v u
  have h2 : ⟪u, v - u⟫ = ⟪v, u⟫ - ‖u‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  linarith

/-- Supporting hyperplane inequality for a differentiable convex function on `E`. -/
lemma convexOn_grad_le {h : E → ℝ} {gh : E → E}
    (hconv : ConvexOn ℝ Set.univ h)
    (hgrad : ∀ z, HasGradAt h (gh z) z) (x y : E) :
    h x + ⟪gh x, y - x⟫ ≤ h y := by
  have hd : HasDerivAt (fun t : ℝ => h (x + t • (y - x))) ⟪gh x, y - x⟫ 0 := by
    simpa using hasDerivAt_line hgrad x (y - x) 0
  have htend := hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      t⁻¹ • (h (x + (0 + t) • (y - x)) - h (x + (0 : ℝ) • (y - x))) ≤ h y - h x := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := le_of_lt ht.2
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
      (by linarith : (0 : ℝ) ≤ 1 - t) (le_of_lt ht0) (by ring : (1 - t) + t = 1)
    rw [← hcomb] at hle
    have hdiff : h (x + t • (y - x)) - h x ≤ t * (h y - h x) := by
      simp only [smul_eq_mul] at hle
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (le_of_lt (inv_pos.mpr ht0))
    have hrhs : t⁻¹ * (t * (h y - h x)) = h y - h x := by
      field_simp [ne_of_gt ht0]
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    linarith
  have hlim : ⟪gh x, y - x⟫ ≤ h y - h x := le_of_tendsto htend hev
  linarith

/-- **Descent Lemma** for any Fréchet-differentiable function with `L`-Lipschitz gradient
on an arbitrary real inner product space `E`. -/
theorem lipschitzGrad_descent_lemma {L : ℝ} {f : E → ℝ} {g : E → E}
    (hgrad : ∀ z, HasGradAt f (g z) z)
    (hlip : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (x y : E) :
    f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 := by
  let d : E := y - x
  let ψ : ℝ → ℝ := fun t => f (x + t • d) - f x - t * ⟪g x, d⟫ - (L / 2) * t ^ 2 * ‖d‖ ^ 2
  let ψ' : ℝ → ℝ := fun t => ⟪g (x + t • d) - g x, d⟫ - L * t * ‖d‖ ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have h1 := hasDerivAt_line hgrad x d t
    have h2 : HasDerivAt (fun _ : ℝ => f x) 0 t := hasDerivAt_const t (f x)
    have h3 : HasDerivAt (fun s : ℝ => s * ⟪g x, d⟫) (1 * ⟪g x, d⟫) t :=
      (hasDerivAt_id t).mul_const ⟪g x, d⟫
    have h4 : HasDerivAt (fun s : ℝ => (L / 2) * s ^ 2 * ‖d‖ ^ 2)
        ((L / 2) * (2 * t ^ (2 - 1)) * ‖d‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      exact (hsq.const_mul (L / 2)).mul_const (‖d‖ ^ 2)
    have hcomb := ((h1.sub h2).sub h3).sub h4
    convert hcomb using 1
    simp only [ψ', inner_sub_left]
    ring
  have hcont : ContinuousOn ψ (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  have hderiv_open : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t _ => hderiv t
  rcases exists_hasDerivAt_eq_slope ψ ψ' (by norm_num : (0 : ℝ) < 1) hcont hderiv_open with
    ⟨c, hc, hslope⟩
  have hc0 : 0 ≤ c := le_of_lt hc.1
  have hcs : ⟪g (x + c • d) - g x, d⟫ ≤ ‖g (x + c • d) - g x‖ * ‖d‖ :=
    real_inner_le_norm _ _
  have hlip_c : ‖g (x + c • d) - g x‖ ≤ L * (c * ‖d‖) := by
    have h := hlip (x + c • d) x
    have hsub : (x + c • d) - x = c • d := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0] at h
    exact h
  have hnonpos : ψ' c ≤ 0 := by
    dsimp only [ψ']
    have hmul := mul_le_mul_of_nonneg_right hlip_c (norm_nonneg d)
    nlinarith
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = f y - f x - ⟪g x, y - x⟫ - (L / 2) * ‖y - x‖ ^ 2 := by
    simp [ψ, d]
  have hle : ψ 1 ≤ 0 := by
    have : ψ 1 - ψ 0 = ψ' c := by linarith
    linarith
  linarith

/-- **Global Descent Lower Bound** derived from the `L`-descent lemma and `f_star ≤ f`. -/
theorem descent_lemma_global_lb {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E} {f_star : ℝ}
    (hdesc : ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2)
    (hinf : ∀ z : E, f_star ≤ f z) (x : E) :
    (1 / (2 * L)) * ‖g x‖ ^ 2 ≤ f x - f_star := by
  let y : E := x - (1 / L) • g x
  have h1 := hdesc x y
  have h2 := hinf y
  have hsub : y - x = (-(1 / L)) • g x := by
    dsimp only [y]; rw [neg_smul]; abel
  rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos (one_div_pos.mpr hL), mul_pow] at h1
  have hLne : L ≠ 0 := ne_of_gt hL
  have hid : -(1 / L) * ‖g x‖ ^ 2 + (L / 2) * ((1 / L) ^ 2 * ‖g x‖ ^ 2) =
      -(1 / (2 * L)) * ‖g x‖ ^ 2 := by
    field_simp [hLne]
    ring
  linarith

/-- **Global Descent Lower Bound** for any `L`-Lipschitz-gradient function bounded below by `f_star`. -/
theorem lipschitzGrad_global_lb {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E} {f_star : ℝ}
    (hgrad : ∀ z, HasGradAt f (g z) z)
    (hlip : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hinf : ∀ z : E, f_star ≤ f z) (x : E) :
    (1 / (2 * L)) * ‖g x‖ ^ 2 ≤ f x - f_star :=
  descent_lemma_global_lb hL (lipschitzGrad_descent_lemma hgrad hlip) hinf x

/-- **Baillon–Haddad Cocoercivity** from first principles: if `h` is convex (supports its
linearization) and satisfies an `M`-descent lemma (`M > 0`), then
`0 ≤ h x - h y - ⟪gh y, x - y⟫ - (1 / (2 * M)) * ‖gh x - gh y‖ ^ 2`. -/
theorem convex_descent_cocoercive {M : ℝ} (hM : 0 < M) {h : E → ℝ} {gh : E → E}
    (hconv : ∀ u v : E, h u + ⟪gh u, v - u⟫ ≤ h v)
    (hdesc : ∀ u v : E, h v ≤ h u + ⟪gh u, v - u⟫ + (M / 2) * ‖v - u‖ ^ 2)
    (x y : E) :
    0 ≤ h x - h y - ⟪gh y, x - y⟫ - (1 / (2 * M)) * ‖gh x - gh y‖ ^ 2 := by
  let φ : E → ℝ := fun z => h z - ⟪gh y, z⟫
  let gφ : E → E := fun z => gh z - gh y
  have hφ_inf : ∀ z : E, φ y ≤ φ z := by
    intro z
    have hc := hconv y z
    dsimp only [φ]
    rw [inner_sub_right] at hc
    linarith
  have hφ_desc : ∀ u v : E, φ v ≤ φ u + ⟪gφ u, v - u⟫ + (M / 2) * ‖v - u‖ ^ 2 := by
    intro u v
    have hd := hdesc u v
    dsimp only [φ, gφ]
    simp only [inner_sub_left, inner_sub_right] at hd ⊢
    linarith
  have hlb := descent_lemma_global_lb hM hφ_desc hφ_inf x
  dsimp only [φ, gφ] at hlb
  rw [inner_sub_right]
  linarith

/-- **First-Principles `(μ, L)`-Smooth (Hypo)Convex Interpolation**:
If `f : E → ℝ` has gradient `g`, `z ↦ f z - (μ / 2) * ‖z‖ ^ 2` is convex, and
`z ↦ (L / 2) * ‖z‖ ^ 2 - f z` is convex with `μ < L`, then `f` satisfies
`SmoothHypoconvexInterp μ L f g x y` for ALL `x, y : E`. -/
theorem smoothHypoconvex_imp_interp {μ L : ℝ} (hμL : μ < L)
    {f : E → ℝ} {g : E → E}
    (hgrad : ∀ z, HasGradAt f (g z) z)
    (hlower : ConvexOn ℝ Set.univ (fun z => f z - (μ / 2) * ‖z‖ ^ 2))
    (hupper : ConvexOn ℝ Set.univ (fun z => (L / 2) * ‖z‖ ^ 2 - f z))
    (x y : E) :
    SmoothHypoconvexInterp μ L f g x y := by
  let h : E → ℝ := fun z => f z - (μ / 2) * ‖z‖ ^ 2
  let gh : E → E := fun z => g z - μ • z
  let k : E → ℝ := fun z => (L / 2) * ‖z‖ ^ 2 - f z
  let gk : E → E := fun z => L • z - g z
  have hgrad_h : ∀ z, HasGradAt h (gh z) z := fun z =>
    hasGradAt_sub (hgrad z) (hasGradAt_scaled_half_norm_sq μ z)
  have hgrad_k : ∀ z, HasGradAt k (gk z) z := fun z =>
    hasGradAt_sub (hasGradAt_scaled_half_norm_sq L z) (hgrad z)
  have hconv_h : ∀ u v : E, h u + ⟪gh u, v - u⟫ ≤ h v := convexOn_grad_le hlower hgrad_h
  have hconv_k : ∀ u v : E, k u + ⟪gk u, v - u⟫ ≤ k v := convexOn_grad_le hupper hgrad_k
  have hdesc_h : ∀ u v : E, h v ≤ h u + ⟪gh u, v - u⟫ + ((L - μ) / 2) * ‖v - u‖ ^ 2 := by
    intro u v
    have hk := hconv_k u v
    dsimp only [h, gh, k, gk] at hk ⊢
    rw [inner_sub_left, inner_smul_left] at hk ⊢
    simp only [RCLike.conj_to_real] at hk ⊢
    have hq := norm_sq_quad_id u v
    nlinarith
  have hM : 0 < L - μ := sub_pos.mpr hμL
  have hcoc := convex_descent_cocoercive hM hconv_h hdesc_h x y
  unfold SmoothHypoconvexInterp
  have hnorm_gh : ‖gh x - gh y‖ ^ 2 =
      ‖g x - g y‖ ^ 2 - 2 * μ * ⟪g x - g y, x - y⟫ + μ ^ 2 * ‖x - y‖ ^ 2 := by
    have hdiff : gh x - gh y = (g x - g y) - μ • (x - y) := by
      dsimp only [gh]; module
    rw [hdiff, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hdiff_h : h x - h y - ⟪gh y, x - y⟫ =
      f x - f y - ⟪g y, x - y⟫ - (μ / 2) * ‖x - y‖ ^ 2 := by
    dsimp only [h, gh]
    rw [inner_sub_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have hq := norm_sq_quad_id y x
    linear_combination -(μ / 2) * hq
  rw [hdiff_h, hnorm_gh] at hcoc
  have hLμ_ne : L - μ ≠ 0 := ne_of_gt hM
  have halg :
      f x - f y - ⟪g y, x - y⟫ - (μ / 2) * ‖x - y‖ ^ 2 -
        (1 / (2 * (L - μ))) * (‖g x - g y‖ ^ 2 - 2 * μ * ⟪g x - g y, x - y⟫ + μ ^ 2 * ‖x - y‖ ^ 2) =
      f x - f y - ⟪g y, x - y⟫ -
        (1 / (2 * (L - μ))) * (‖g x - g y‖ ^ 2 + μ * L * ‖x - y‖ ^ 2 - 2 * μ * ⟪g x - g y, x - y⟫) := by
    field_simp [hLμ_ne]
    ring
  linarith

/-- **Global Descent Lower Bound** for any `(μ, L)`-smooth function (`(L/2)‖·‖² - f` convex)
bounded below by `f_star`. -/
theorem smoothHypoconvex_global_lb {L : ℝ} (hL : 0 < L)
    {f : E → ℝ} {g : E → E} {f_star : ℝ}
    (hgrad : ∀ z, HasGradAt f (g z) z)
    (hupper : ConvexOn ℝ Set.univ (fun z => (L / 2) * ‖z‖ ^ 2 - f z))
    (hinf : ∀ z : E, f_star ≤ f z) (x : E) :
    (1 / (2 * L)) * ‖g x‖ ^ 2 ≤ f x - f_star := by
  let k : E → ℝ := fun z => (L / 2) * ‖z‖ ^ 2 - f z
  let gk : E → E := fun z => L • z - g z
  have hgrad_k : ∀ z, HasGradAt k (gk z) z := fun z =>
    hasGradAt_sub (hasGradAt_scaled_half_norm_sq L z) (hgrad z)
  have hconv_k := convexOn_grad_le hupper hgrad_k
  have hdesc : ∀ u v : E, f v ≤ f u + ⟪g u, v - u⟫ + (L / 2) * ‖v - u‖ ^ 2 := by
    intro u v
    have hk := hconv_k u v
    dsimp only [k, gk] at hk
    rw [inner_sub_left, inner_smul_left] at hk
    simp only [RCLike.conj_to_real] at hk
    have hq := norm_sq_quad_id u v
    nlinarith
  exact descent_lemma_global_lb hL hdesc hinf x

/-- **First-Principles `L`-Smooth Nonconvex Interpolation (`μ = -L`)**:
Every Fréchet-differentiable function `f : E → ℝ` with `L`-Lipschitz gradient (`L > 0`)
automatically satisfies `SmoothHypoconvexInterp (-L) L f g x y` for ALL `x, y : E`. -/
theorem lipschitzGrad_imp_smoothNonconvexInterp {L : ℝ} (hL : 0 < L)
    {f : E → ℝ} {g : E → E}
    (hgrad : ∀ z, HasGradAt f (g z) z)
    (hlip : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (x y : E) :
    SmoothHypoconvexInterp (-L) L f g x y := by
  let h : E → ℝ := fun z => f z + (L / 2) * ‖z‖ ^ 2
  let gh : E → E := fun z => g z + L • z
  have hdesc_f := lipschitzGrad_descent_lemma hgrad hlip
  have hdesc_neg_f : ∀ u v : E, -f v ≤ -f u + ⟪-g u, v - u⟫ + (L / 2) * ‖v - u‖ ^ 2 := by
    refine lipschitzGrad_descent_lemma (f := fun z => -f z) (g := fun z => -g z)
      (fun z => hasGradAt_neg (hgrad z)) ?_
    intro u v
    have h1 : -g u - -g v = -(g u - g v) := by abel
    rw [h1, norm_neg]
    exact hlip u v
  have hconv_h : ∀ u v : E, h u + ⟪gh u, v - u⟫ ≤ h v := by
    intro u v
    have hn := hdesc_neg_f u v
    dsimp only [h, gh]
    rw [inner_add_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    rw [inner_neg_left] at hn
    have hq := norm_sq_quad_id u v
    nlinarith
  have hdesc_h : ∀ u v : E, h v ≤ h u + ⟪gh u, v - u⟫ + ((2 * L) / 2) * ‖v - u‖ ^ 2 := by
    intro u v
    have hp := hdesc_f u v
    dsimp only [h, gh]
    rw [inner_add_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have hq := norm_sq_quad_id u v
    nlinarith
  have hM : 0 < 2 * L := by linarith
  have hcoc := convex_descent_cocoercive hM hconv_h hdesc_h x y
  unfold SmoothHypoconvexInterp
  have hnorm_gh : ‖gh x - gh y‖ ^ 2 =
      ‖g x - g y‖ ^ 2 + 2 * L * ⟪g x - g y, x - y⟫ + L ^ 2 * ‖x - y‖ ^ 2 := by
    have hdiff : gh x - gh y = (g x - g y) + L • (x - y) := by
      dsimp only [gh]; module
    rw [hdiff, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hL, mul_pow]
    ring
  have hdiff_h : h x - h y - ⟪gh y, x - y⟫ =
      f x - f y - ⟪g y, x - y⟫ + (L / 2) * ‖x - y‖ ^ 2 := by
    dsimp only [h, gh]
    rw [inner_add_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have hq := norm_sq_quad_id y x
    linear_combination (L / 2) * hq
  rw [hdiff_h, hnorm_gh] at hcoc
  have hLne : L ≠ 0 := ne_of_gt hL
  have halg :
      f x - f y - ⟪g y, x - y⟫ + (L / 2) * ‖x - y‖ ^ 2 -
        (1 / (2 * (2 * L))) * (‖g x - g y‖ ^ 2 + 2 * L * ⟪g x - g y, x - y⟫ + L ^ 2 * ‖x - y‖ ^ 2) =
      f x - f y - ⟪g y, x - y⟫ -
        (1 / (2 * (L - -L))) * (‖g x - g y‖ ^ 2 + -L * L * ‖x - y‖ ^ 2 - 2 * -L * ⟪g x - g y, x - y⟫) := by
    field_simp [hLne]
    ring
  linarith

end NonconvexHBPEP
