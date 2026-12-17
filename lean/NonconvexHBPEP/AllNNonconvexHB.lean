module

public import NonconvexHBPEP.Core
public import NonconvexHBPEP.SmoothHypoconvex

@[expose] public section

/-!
# Flagship Theorem 1: All-`N` Nonconvex & Hypoconvex Constant Heavy-Ball Strictly Beats Optimal GD

Proves **100% end-to-end inside the pure Lean 4.37.0 kernel** (`0 sorry`, `0 axiom`,
`0 native_decide`) that for **every real inner product space `E`**, **every `L > 0`**,
and **every `N ≥ 2`**, constant Polyak Heavy-Ball strictly beats the exact minimax optimal
gradient descent asymptotic slope across all five benchmark regimes:

1. `μ = -L` (clean rational `α = 23/20, β = 1/50`): `c₁ = 77007 / 50000 = 1.54014 > 8 / (3 √3)` (`+0.03503%`).
2. `μ = -L` (refined `α = 2877/2500, β = 793/50000`): `c₁ = 308037 / 200000 = 1.540185 > 8 / (3 √3)` (`+0.03795%`).
3. `μ = -L/2` (`α = 5/4, β = 7/200`): `c₁ = 8971 / 5000 = 1.7942 > cGD (-1/2) h` (`+0.238%`).
4. `μ = -L/4` (`α = 34/25, β = 31/500`): `c₁ = 20979 / 10000 = 2.0979 > cGD (-1/4) h` (`+0.901%`).
5. `μ = -L/10` (`α = 38/25, β = 1/10`): `c₁ = 2561 / 1000 = 2.5610 > cGD (-1/10) h` (`+3.049%`).
-/

open scoped RealInnerProductSpace BigOperators

namespace NonconvexHBPEP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Smooth Nonconvex (μ = -L), Clean Rational (α = 23/20, β = 1/50) -/

def cert_mu_m1_clean : AllNLyapCert where
  μ := (-1 : ℚ)
  α := (23 / 20)
  β := (1 / 50)
  c₁ := (77007 / 50000)
  cf := (71305655593 / 260723808420)
  lam := fun i => match i.val with | 0 => (2915 / 9332) | 1 => (263 / 9330) | 2 => (48004180239793 / 62938727352588) | 3 => (154 / 6035) | 4 => 0 | _ => (64 / 5989)
  P := fun a b => match a.val, b.val with
      | 0, 0 => (1698 / 9053) | 0, 1 => (1731 / 9428) | 0, 2 => (191 / 2841)
      | 1, 0 => (1731 / 9428) | 1, 1 => (3270 / 8501) | 1, 2 => (561 / 6293)
      | 2, 0 => (191 / 2841) | 2, 1 => (561 / 6293) | 2, 2 => (299 / 3228)
      | _, _ => 0
  v := fun i => match i.val with | 0 => (117412683571 / 346465300000) | 1 => (1985 / 6124) | _ => (969 / 9052)
  c_g0 := (-1503014718340125736863043087169587 / 11273804838178176787810156408800000)
  c_g1 := (-307532756295756816677567 / 4179657373526188255800000)
  BP := fun a b => match a.val, b.val with
      | 0, 0 => (39 / 98) | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => (41 / 89) | 1, 1 => (11 / 29) | 1, 2 => 0
      | 2, 0 => (14 / 83) | 2, 1 => (1 / 33) | 2, 2 => (8 / 43)
      | _, _ => 0
  BS := fun a b => match a.val, b.val with
      | 0, 0 => (1438 / 4559) | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
      | 1, 0 => (2080 / 5691) | 1, 1 => (6 / 6725) | 1, 2 => 0 | 1, 3 => 0
      | 2, 0 => (8 / 3125) | 2, 1 => 0 | 2, 2 => (3 / 5120) | 2, 3 => 0
      | 3, 0 => (-26 / 3557) | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => (5 / 8699)
      | _, _ => 0
  BI := fun a b => match a.val, b.val with
      | 0, 0 => (12 / 97) | 0, 1 => 0
      | 1, 0 => (12 / 97) | 1, 1 => 0
      | _, _ => 0

private lemma hS_sdd_mu_m1_clean : ∀ i : Fin 4,
    (∑ j ∈ Finset.univ.erase i, |lyapSStep cert_mu_m1_clean i j - ∑ r : Fin 4, cert_mu_m1_clean.BS i r * cert_mu_m1_clean.BS j r|) ≤
      lyapSStep cert_mu_m1_clean i i - ∑ r : Fin 4, cert_mu_m1_clean.BS i r * cert_mu_m1_clean.BS i r := by
  intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
    norm_num [Fin.sum_univ_four, cert_mu_m1_clean, lyapSStep, interpMatQ, Fin.sum_univ_three, Fin.sum_univ_six]

private lemma hI_sdd_mu_m1_clean : ∀ i : Fin 2,
    (∑ j ∈ Finset.univ.erase i, |lyapSInit cert_mu_m1_clean i j - ∑ r : Fin 2, cert_mu_m1_clean.BI i r * cert_mu_m1_clean.BI j r|) ≤
      lyapSInit cert_mu_m1_clean i i - ∑ r : Fin 2, cert_mu_m1_clean.BI i r * cert_mu_m1_clean.BI i r := by
  intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three, cert_mu_m1_clean, lyapSInit, interpMatQ]

lemma valid_mu_m1_clean : ValidAllNLyapCert cert_mu_m1_clean where
  hμ := by norm_num [cert_mu_m1_clean]
  hlam := by intro r; fin_cases r <;> norm_num [cert_mu_m1_clean]
  hv := by intro j; fin_cases j <;> norm_num [cert_mu_m1_clean]
  hcf0 := by norm_num [cert_mu_m1_clean]
  hcf1 := by norm_num [cert_mu_m1_clean]
  hf_sum := by norm_num [cert_mu_m1_clean]
  hcf_eq := by norm_num [cert_mu_m1_clean]
  hc1_eq := by norm_num [cert_mu_m1_clean]
  hPsym := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [cert_mu_m1_clean]
  hP_sdd := by
    intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
      norm_num [Fin.sum_univ_three, cert_mu_m1_clean]
  hS_sdd := hS_sdd_mu_m1_clean
  hI_sdd := hI_sdd_mu_m1_clean
  hw0 := by norm_num [cert_mu_m1_clean]
  hw1 := by norm_num [cert_mu_m1_clean]

/-- **All-`N` Constant Heavy-Ball Theorem (`mu_m1_clean`, with global descent lower bound)**:
For every real inner product space `E`, every `L > 0`, and every `N ≥ 2`:
`∃ k ≤ N, ‖g (x k)‖² ≤ (2 L / (c0 + c₁ N)) (f (x 0) - f_star)`. -/
theorem all_n_hb_mu_m1_clean_with_lb {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (((-1 : ℚ) : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : ℕ, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star)
    (h_hb : IsConstHeavyBall L ((23 / 20) : ℝ) ((23 / 20) : ℝ) ((1 / 50) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-63859931690772417820939261040063991 / 505442250244988259320155345661200000) : ℝ) + ((77007 / 50000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) := by
  have hmain := all_n_heavy_ball_with_lb cert_mu_m1_clean valid_mu_m1_clean
    (by
      intro N hN
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [cert_mu_m1_clean]
      push_cast
      linarith)
    hL f g x f_star
    (by simpa [cert_mu_m1_clean] using h_interp)
    h_lb
    (by simpa [cert_mu_m1_clean] using h_hb)
  intro N hN
  rcases hmain N hN with ⟨k, hk, hle⟩
  refine ⟨k, hk, ?_⟩
  have heq : (-(cert_mu_m1_clean.c₁ : ℝ) - 2 * ((cert_mu_m1_clean.c_g0 : ℝ) + (cert_mu_m1_clean.c_g1 : ℝ)) + 1) +
      (cert_mu_m1_clean.c₁ : ℝ) * (N : ℝ) =
      ((-63859931690772417820939261040063991 / 505442250244988259320155345661200000) : ℝ) + ((77007 / 50000) : ℝ) * (N : ℝ) := by
    dsimp only [cert_mu_m1_clean]; push_cast; ring
  rw [heq] at hle
  exact hle

/-- **All-`N` Constant Heavy-Ball Theorem (`mu_m1_clean`, assuming only `f (x k) ≥ f_star`)**. -/
theorem all_n_hb_mu_m1_clean_no_lb {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (((-1 : ℚ) : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : ℕ, f_star ≤ f (x k))
    (h_hb : IsConstHeavyBall L ((23 / 20) : ℝ) ((23 / 20) : ℝ) ((1 / 50) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-569302181935760677141094606701263991 / 505442250244988259320155345661200000) : ℝ) + ((77007 / 50000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) := by
  have hmain := all_n_heavy_ball_no_lb cert_mu_m1_clean valid_mu_m1_clean
    (by
      intro N hN
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [cert_mu_m1_clean]
      push_cast
      linarith)
    hL f g x f_star
    (by simpa [cert_mu_m1_clean] using h_interp)
    h_lb
    (by simpa [cert_mu_m1_clean] using h_hb)
  intro N hN
  rcases hmain N hN with ⟨k, hk, hle⟩
  refine ⟨k, hk, ?_⟩
  have heq : (-(cert_mu_m1_clean.c₁ : ℝ) - 2 * ((cert_mu_m1_clean.c_g0 : ℝ) + (cert_mu_m1_clean.c_g1 : ℝ))) +
      (cert_mu_m1_clean.c₁ : ℝ) * (N : ℝ) =
      ((-569302181935760677141094606701263991 / 505442250244988259320155345661200000) : ℝ) + ((77007 / 50000) : ℝ) * (N : ℝ) := by
    dsimp only [cert_mu_m1_clean]; push_cast; ring
  rw [heq] at hle
  exact hle

/-- Universal strict dominance over ALL constant Gradient Descent stepsizes `h ∈ [0, 2/(1+μ))`. -/
theorem slope_mu_m1_clean_beats_all_gd :
    ∀ h : ℝ, 0 ≤ h → (1 + ((-1 : ℚ) : ℝ)) * h < 2 → cGD ((-1 : ℚ) : ℝ) h < ((77007 / 50000) : ℝ) :=
  gd_cubic_dominance (h₀ := ((2887 / 2500) : ℝ)) (r := ((2887 / 1250) : ℝ))
    (s := ((4307 / 6250000) : ℝ)) (t := ((2209397 / 7812500000) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h => by ring)

/-- Explicit closed-form strict beat over optimal `L`-smooth nonconvex GD `8 / (3 √3)`. -/
theorem slope_mu_m1_clean_gt_eight_over_three_sqrt_three :
    8 / (3 * Real.sqrt 3) < ((77007 / 50000) : ℝ) := by
  have hsq : (8 / (3 * Real.sqrt 3)) ^ 2 < (((77007 / 50000) : ℝ)) ^ 2 := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlhs : (8 / (3 * Real.sqrt 3)) ^ 2 = 64 / 27 := by
      rw [div_pow, mul_pow, h3]; norm_num
    rw [hlhs]; norm_num
  have hpos : (0 : ℝ) ≤ ((77007 / 50000) : ℝ) := by norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-! ### Smooth Nonconvex (μ = -L), Refined (α = 2877/2500, β = 793/50000) -/

def cert_mu_m1_opt : AllNLyapCert where
  μ := (-1 : ℚ)
  α := (2877 / 2500)
  β := (793 / 50000)
  c₁ := (308037 / 200000)
  cf := (47114681959 / 170031138675)
  lam := fun i => match i.val with | 0 => (1120 / 3543) | 1 => (239 / 7825) | 2 => (1086928190247929 / 1431492156504825) | 3 => (235 / 8419) | 4 => 0 | _ => (52 / 6133)
  P := fun a b => match a.val, b.val with
      | 0, 0 => (722 / 3827) | 0, 1 => (1649 / 8929) | 0, 2 => (629 / 9201)
      | 1, 0 => (1649 / 8929) | 1, 1 => (2696 / 7055) | 1, 2 => (483 / 5375)
      | 2, 0 => (629 / 9201) | 2, 1 => (483 / 5375) | 2, 2 => (869 / 9751)
      | _, _ => 0
  v := fun i => match i.val with | 0 => (1027593692227 / 3046748400000) | 1 => (2701 / 8361) | _ => (100 / 911)
  c_g0 := (-42221566734816305708549058834253 / 314297228344291570412230312500000)
  c_g1 := (-330314167349363255783831 / 4373104414453538578500000)
  BP := fun a b => match a.val, b.val with
      | 0, 0 => (39 / 97) | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => (17 / 37) | 1, 1 => (11 / 29) | 1, 2 => 0
      | 2, 0 => (17 / 100) | 2, 1 => (3 / 97) | 2, 2 => (7 / 39)
      | _, _ => 0
  BS := fun a b => match a.val, b.val with
      | 0, 0 => (2469 / 7819) | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
      | 1, 0 => (3299 / 9024) | 1, 1 => (1 / 3872) | 1, 2 => 0 | 1, 3 => 0
      | 2, 0 => (13 / 6284) | 2, 1 => 0 | 2, 2 => (1 / 3449) | 2, 3 => 0
      | 3, 0 => (-17 / 2932) | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => (1 / 3443)
      | _, _ => 0
  BI := fun a b => match a.val, b.val with
      | 0, 0 => (9 / 71) | 0, 1 => 0
      | 1, 0 => (9 / 71) | 1, 1 => 0
      | _, _ => 0

private lemma hS_sdd_mu_m1_opt : ∀ i : Fin 4,
    (∑ j ∈ Finset.univ.erase i, |lyapSStep cert_mu_m1_opt i j - ∑ r : Fin 4, cert_mu_m1_opt.BS i r * cert_mu_m1_opt.BS j r|) ≤
      lyapSStep cert_mu_m1_opt i i - ∑ r : Fin 4, cert_mu_m1_opt.BS i r * cert_mu_m1_opt.BS i r := by
  intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
    norm_num [Fin.sum_univ_four, cert_mu_m1_opt, lyapSStep, interpMatQ, Fin.sum_univ_three, Fin.sum_univ_six]

private lemma hI_sdd_mu_m1_opt : ∀ i : Fin 2,
    (∑ j ∈ Finset.univ.erase i, |lyapSInit cert_mu_m1_opt i j - ∑ r : Fin 2, cert_mu_m1_opt.BI i r * cert_mu_m1_opt.BI j r|) ≤
      lyapSInit cert_mu_m1_opt i i - ∑ r : Fin 2, cert_mu_m1_opt.BI i r * cert_mu_m1_opt.BI i r := by
  intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three, cert_mu_m1_opt, lyapSInit, interpMatQ]

lemma valid_mu_m1_opt : ValidAllNLyapCert cert_mu_m1_opt where
  hμ := by norm_num [cert_mu_m1_opt]
  hlam := by intro r; fin_cases r <;> norm_num [cert_mu_m1_opt]
  hv := by intro j; fin_cases j <;> norm_num [cert_mu_m1_opt]
  hcf0 := by norm_num [cert_mu_m1_opt]
  hcf1 := by norm_num [cert_mu_m1_opt]
  hf_sum := by norm_num [cert_mu_m1_opt]
  hcf_eq := by norm_num [cert_mu_m1_opt]
  hc1_eq := by norm_num [cert_mu_m1_opt]
  hPsym := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [cert_mu_m1_opt]
  hP_sdd := by
    intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
      norm_num [Fin.sum_univ_three, cert_mu_m1_opt]
  hS_sdd := hS_sdd_mu_m1_opt
  hI_sdd := hI_sdd_mu_m1_opt
  hw0 := by norm_num [cert_mu_m1_opt]
  hw1 := by norm_num [cert_mu_m1_opt]

/-- **All-`N` Constant Heavy-Ball Theorem (`mu_m1_opt`, with global descent lower bound)**:
For every real inner product space `E`, every `L > 0`, and every `N ≥ 2`:
`∃ k ≤ N, ‖g (x k)‖² ≤ (2 L / (c0 + c₁ N)) (f (x 0) - f_star)`. -/
theorem all_n_hb_mu_m1_opt_with_lb {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (((-1 : ℚ) : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : ℕ, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star)
    (h_hb : IsConstHeavyBall L ((2877 / 2500) : ℝ) ((2877 / 2500) : ℝ) ((793 / 50000) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-738264239404053325674886330200302863 / 6129424547170374206179315554375000000) : ℝ) + ((308037 / 200000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) := by
  have hmain := all_n_heavy_ball_with_lb cert_mu_m1_opt valid_mu_m1_opt
    (by
      intro N hN
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [cert_mu_m1_opt]
      push_cast
      linarith)
    hL f g x f_star
    (by simpa [cert_mu_m1_opt] using h_interp)
    h_lb
    (by simpa [cert_mu_m1_opt] using h_hb)
  intro N hN
  rcases hmain N hN with ⟨k, hk, hle⟩
  refine ⟨k, hk, ?_⟩
  have heq : (-(cert_mu_m1_opt.c₁ : ℝ) - 2 * ((cert_mu_m1_opt.c_g0 : ℝ) + (cert_mu_m1_opt.c_g1 : ℝ)) + 1) +
      (cert_mu_m1_opt.c₁ : ℝ) * (N : ℝ) =
      ((-738264239404053325674886330200302863 / 6129424547170374206179315554375000000) : ℝ) + ((308037 / 200000) : ℝ) * (N : ℝ) := by
    dsimp only [cert_mu_m1_opt]; push_cast; ring
  rw [heq] at hle
  exact hle

/-- **All-`N` Constant Heavy-Ball Theorem (`mu_m1_opt`, assuming only `f (x k) ≥ f_star`)**. -/
theorem all_n_hb_mu_m1_opt_no_lb {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (((-1 : ℚ) : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : ℕ, f_star ≤ f (x k))
    (h_hb : IsConstHeavyBall L ((2877 / 2500) : ℝ) ((2877 / 2500) : ℝ) ((793 / 50000) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-6867688786574427531854201884575302863 / 6129424547170374206179315554375000000) : ℝ) + ((308037 / 200000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) := by
  have hmain := all_n_heavy_ball_no_lb cert_mu_m1_opt valid_mu_m1_opt
    (by
      intro N hN
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [cert_mu_m1_opt]
      push_cast
      linarith)
    hL f g x f_star
    (by simpa [cert_mu_m1_opt] using h_interp)
    h_lb
    (by simpa [cert_mu_m1_opt] using h_hb)
  intro N hN
  rcases hmain N hN with ⟨k, hk, hle⟩
  refine ⟨k, hk, ?_⟩
  have heq : (-(cert_mu_m1_opt.c₁ : ℝ) - 2 * ((cert_mu_m1_opt.c_g0 : ℝ) + (cert_mu_m1_opt.c_g1 : ℝ))) +
      (cert_mu_m1_opt.c₁ : ℝ) * (N : ℝ) =
      ((-6867688786574427531854201884575302863 / 6129424547170374206179315554375000000) : ℝ) + ((308037 / 200000) : ℝ) * (N : ℝ) := by
    dsimp only [cert_mu_m1_opt]; push_cast; ring
  rw [heq] at hle
  exact hle

/-- Universal strict dominance over ALL constant Gradient Descent stepsizes `h ∈ [0, 2/(1+μ))`. -/
theorem slope_mu_m1_opt_beats_all_gd :
    ∀ h : ℝ, 0 ≤ h → (1 + ((-1 : ℚ) : ℝ)) * h < 2 → cGD ((-1 : ℚ) : ℝ) h < ((308037 / 200000) : ℝ) :=
  gd_cubic_dominance (h₀ := ((2887 / 2500) : ℝ)) (r := ((2887 / 1250) : ℝ))
    (s := ((4307 / 6250000) : ℝ)) (t := ((1456261 / 3906250000) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h => by ring)

/-- Explicit closed-form strict beat over optimal `L`-smooth nonconvex GD `8 / (3 √3)`. -/
theorem slope_mu_m1_opt_gt_eight_over_three_sqrt_three :
    8 / (3 * Real.sqrt 3) < ((308037 / 200000) : ℝ) := by
  have hsq : (8 / (3 * Real.sqrt 3)) ^ 2 < (((308037 / 200000) : ℝ)) ^ 2 := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlhs : (8 / (3 * Real.sqrt 3)) ^ 2 = 64 / 27 := by
      rw [div_pow, mul_pow, h3]; norm_num
    rw [hlhs]; norm_num
  have hpos : (0 : ℝ) ≤ ((308037 / 200000) : ℝ) := by norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-! ### Hypoconvex (μ = -L/2, α = 5/4, β = 7/200) -/

def cert_mu_m1_2 : AllNLyapCert where
  μ := (-1 / 2)
  α := (5 / 4)
  β := (7 / 200)
  c₁ := (8971 / 5000)
  cf := (16540550802 / 60921935165)
  lam := fun i => match i.val with | 0 => (2319 / 6409) | 1 => (533 / 8761) | 2 => (286135789359543 / 348960844625120) | 3 => (355 / 5728) | 4 => 0 | _ => (32 / 1085)
  P := fun a b => match a.val, b.val with
      | 0, 0 => (1666 / 6673) | 0, 1 => (1832 / 7311) | 0, 2 => (675 / 6547)
      | 1, 0 => (1832 / 7311) | 1, 1 => (5115 / 9971) | 1, 2 => (504 / 3197)
      | 2, 0 => (675 / 6547) | 2, 1 => (504 / 3197) | 2, 2 => (1487 / 9670)
      | _, _ => 0
  v := fun i => match i.val with | 0 => (88361672861 / 230815910000) | 1 => (3095 / 8489) | _ => (407 / 2719)
  c_g0 := (-22941658355986174960115633289139 / 477146716981583755076954242350000)
  c_g1 := (-1408438834220196466218551 / 24661252908828326144900000)
  BP := fun a b => match a.val, b.val with
      | 0, 0 => (39 / 86) | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => (21 / 38) | 1, 1 => (17 / 42) | 1, 2 => 0
      | 2, 0 => (5 / 22) | 2, 1 => (5 / 63) | 2, 2 => (18 / 79)
      | _, _ => 0
  BS := fun a b => match a.val, b.val with
      | 0, 0 => (389 / 934) | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
      | 1, 0 => (495 / 934) | 1, 1 => (2 / 735) | 1, 2 => 0 | 1, 3 => 0
      | 2, 0 => (8 / 949) | 2, 1 => 0 | 2, 2 => (1 / 604) | 2, 3 => 0
      | 3, 0 => (-11 / 593) | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => (1 / 600)
      | _, _ => 0
  BI := fun a b => match a.val, b.val with
      | 0, 0 => (5 / 28) | 0, 1 => 0
      | 1, 0 => (5 / 28) | 1, 1 => 0
      | _, _ => 0

private lemma hS_sdd_mu_m1_2 : ∀ i : Fin 4,
    (∑ j ∈ Finset.univ.erase i, |lyapSStep cert_mu_m1_2 i j - ∑ r : Fin 4, cert_mu_m1_2.BS i r * cert_mu_m1_2.BS j r|) ≤
      lyapSStep cert_mu_m1_2 i i - ∑ r : Fin 4, cert_mu_m1_2.BS i r * cert_mu_m1_2.BS i r := by
  intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
    norm_num [Fin.sum_univ_four, cert_mu_m1_2, lyapSStep, interpMatQ, Fin.sum_univ_three, Fin.sum_univ_six]

private lemma hI_sdd_mu_m1_2 : ∀ i : Fin 2,
    (∑ j ∈ Finset.univ.erase i, |lyapSInit cert_mu_m1_2 i j - ∑ r : Fin 2, cert_mu_m1_2.BI i r * cert_mu_m1_2.BI j r|) ≤
      lyapSInit cert_mu_m1_2 i i - ∑ r : Fin 2, cert_mu_m1_2.BI i r * cert_mu_m1_2.BI i r := by
  intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three, cert_mu_m1_2, lyapSInit, interpMatQ]

lemma valid_mu_m1_2 : ValidAllNLyapCert cert_mu_m1_2 where
  hμ := by norm_num [cert_mu_m1_2]
  hlam := by intro r; fin_cases r <;> norm_num [cert_mu_m1_2]
  hv := by intro j; fin_cases j <;> norm_num [cert_mu_m1_2]
  hcf0 := by norm_num [cert_mu_m1_2]
  hcf1 := by norm_num [cert_mu_m1_2]
  hf_sum := by norm_num [cert_mu_m1_2]
  hcf_eq := by norm_num [cert_mu_m1_2]
  hc1_eq := by norm_num [cert_mu_m1_2]
  hPsym := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [cert_mu_m1_2]
  hP_sdd := by
    intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
      norm_num [Fin.sum_univ_three, cert_mu_m1_2]
  hS_sdd := hS_sdd_mu_m1_2
  hI_sdd := hI_sdd_mu_m1_2
  hw0 := by norm_num [cert_mu_m1_2]
  hw1 := by norm_num [cert_mu_m1_2]

/-- **All-`N` Constant Heavy-Ball Theorem (`mu_m1_2`, with global descent lower bound)**:
For every real inner product space `E`, every `L > 0`, and every `N ≥ 2`:
`∃ k ≤ N, ‖g (x k)‖² ≤ (2 L / (c0 + c₁ N)) (f (x 0) - f_star)`. -/
theorem all_n_hb_mu_m1_2_with_lb {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (((-1 / 2) : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : ℕ, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star)
    (h_hb : IsConstHeavyBall L ((5 / 4) : ℝ) ((5 / 4) : ℝ) ((7 / 200) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-38481843174841871302249284881526859 / 65914410760170213022773536050350000) : ℝ) + ((8971 / 5000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) := by
  have hmain := all_n_heavy_ball_with_lb cert_mu_m1_2 valid_mu_m1_2
    (by
      intro N hN
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [cert_mu_m1_2]
      push_cast
      linarith)
    hL f g x f_star
    (by simpa [cert_mu_m1_2] using h_interp)
    h_lb
    (by simpa [cert_mu_m1_2] using h_hb)
  intro N hN
  rcases hmain N hN with ⟨k, hk, hle⟩
  refine ⟨k, hk, ?_⟩
  have heq : (-(cert_mu_m1_2.c₁ : ℝ) - 2 * ((cert_mu_m1_2.c_g0 : ℝ) + (cert_mu_m1_2.c_g1 : ℝ)) + 1) +
      (cert_mu_m1_2.c₁ : ℝ) * (N : ℝ) =
      ((-38481843174841871302249284881526859 / 65914410760170213022773536050350000) : ℝ) + ((8971 / 5000) : ℝ) * (N : ℝ) := by
    dsimp only [cert_mu_m1_2]; push_cast; ring
  rw [heq] at hle
  exact hle

/-- **All-`N` Constant Heavy-Ball Theorem (`mu_m1_2`, assuming only `f (x k) ≥ f_star`)**. -/
theorem all_n_hb_mu_m1_2_no_lb {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (((-1 / 2) : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : ℕ, f_star ≤ f (x k))
    (h_hb : IsConstHeavyBall L ((5 / 4) : ℝ) ((5 / 4) : ℝ) ((7 / 200) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-104396253935012084325022820931876859 / 65914410760170213022773536050350000) : ℝ) + ((8971 / 5000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) := by
  have hmain := all_n_heavy_ball_no_lb cert_mu_m1_2 valid_mu_m1_2
    (by
      intro N hN
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [cert_mu_m1_2]
      push_cast
      linarith)
    hL f g x f_star
    (by simpa [cert_mu_m1_2] using h_interp)
    h_lb
    (by simpa [cert_mu_m1_2] using h_hb)
  intro N hN
  rcases hmain N hN with ⟨k, hk, hle⟩
  refine ⟨k, hk, ?_⟩
  have heq : (-(cert_mu_m1_2.c₁ : ℝ) - 2 * ((cert_mu_m1_2.c_g0 : ℝ) + (cert_mu_m1_2.c_g1 : ℝ))) +
      (cert_mu_m1_2.c₁ : ℝ) * (N : ℝ) =
      ((-104396253935012084325022820931876859 / 65914410760170213022773536050350000) : ℝ) + ((8971 / 5000) : ℝ) * (N : ℝ) := by
    dsimp only [cert_mu_m1_2]; push_cast; ring
  rw [heq] at hle
  exact hle

/-- Universal strict dominance over ALL constant Gradient Descent stepsizes `h ∈ [0, 2/(1+μ))`. -/
theorem slope_mu_m1_2_beats_all_gd :
    ∀ h : ℝ, 0 ≤ h → (1 + ((-1 / 2) : ℝ)) * h < 2 → cGD ((-1 / 2) : ℝ) h < ((8971 / 5000) : ℝ) :=
  gd_cubic_dominance (h₀ := ((63 / 50) : ℝ)) (r := ((113 / 50) : ℝ))
    (s := ((43 / 10000) : ℝ)) (t := ((53 / 125000) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h => by ring)

/-! ### Hypoconvex (μ = -L/4, α = 34/25, β = 31/500) -/

def cert_mu_m1_4 : AllNLyapCert where
  μ := (-1 / 4)
  α := (34 / 25)
  β := (31 / 500)
  c₁ := (20979 / 10000)
  cf := (129212387 / 495023074)
  lam := fun i => match i.val with | 0 => (305 / 703) | 1 => (86 / 949) | 2 => (186548984756 / 199741810359) | 3 => (91 / 807) | 4 => 0 | _ => (61 / 742)
  P := fun a b => match a.val, b.val with
      | 0, 0 => (144 / 439) | 0, 1 => (248 / 715) | 0, 2 => (17 / 111)
      | 1, 0 => (248 / 715) | 1, 1 => (562 / 757) | 1, 2 => (52 / 191)
      | 2, 0 => (17 / 111) | 2, 1 => (52 / 191) | 2, 2 => (172 / 659)
      | _, _ => 0
  v := fun i => match i.val with | 0 => (2627152121 / 5777980000) | 1 => (127 / 313) | _ => (174 / 923)
  c_g0 := (4573439884627578106477 / 51844555334537265300000)
  c_g1 := (73558160035564759 / 9346208895195900000)
  BP := fun a b => match a.val, b.val with
      | 0, 0 => (21 / 41) | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => (44 / 65) | 1, 1 => (36 / 77) | 1, 2 => 0
      | 2, 0 => (29 / 97) | 2, 1 => (13 / 87) | 2, 2 => (11 / 38)
      | _, _ => 0
  BS := fun a b => match a.val, b.val with
      | 0, 0 => (1801 / 3501) | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
      | 1, 0 => (7046 / 9675) | 1, 1 => (39 / 9356) | 1, 2 => 0 | 1, 3 => 0
      | 2, 0 => (193 / 7922) | 2, 1 => (-1 / 998) | 2, 2 => (23 / 9605) | 2, 3 => 0
      | 3, 0 => (-435 / 9634) | 3, 1 => (-1 / 4858) | 3, 2 => (16 / 9677) | 3, 3 => (25 / 8753)
      | _, _ => 0
  BI := fun a b => match a.val, b.val with
      | 0, 0 => (75 / 364) | 0, 1 => 0
      | 1, 0 => (130 / 631) | 1, 1 => (3 / 949)
      | _, _ => 0

private lemma hS_sdd_mu_m1_4 : ∀ i : Fin 4,
    (∑ j ∈ Finset.univ.erase i, |lyapSStep cert_mu_m1_4 i j - ∑ r : Fin 4, cert_mu_m1_4.BS i r * cert_mu_m1_4.BS j r|) ≤
      lyapSStep cert_mu_m1_4 i i - ∑ r : Fin 4, cert_mu_m1_4.BS i r * cert_mu_m1_4.BS i r := by
  intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
    norm_num [Fin.sum_univ_four, cert_mu_m1_4, lyapSStep, interpMatQ, Fin.sum_univ_three, Fin.sum_univ_six]

private lemma hI_sdd_mu_m1_4 : ∀ i : Fin 2,
    (∑ j ∈ Finset.univ.erase i, |lyapSInit cert_mu_m1_4 i j - ∑ r : Fin 2, cert_mu_m1_4.BI i r * cert_mu_m1_4.BI j r|) ≤
      lyapSInit cert_mu_m1_4 i i - ∑ r : Fin 2, cert_mu_m1_4.BI i r * cert_mu_m1_4.BI i r := by
  intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three, cert_mu_m1_4, lyapSInit, interpMatQ]

lemma valid_mu_m1_4 : ValidAllNLyapCert cert_mu_m1_4 where
  hμ := by norm_num [cert_mu_m1_4]
  hlam := by intro r; fin_cases r <;> norm_num [cert_mu_m1_4]
  hv := by intro j; fin_cases j <;> norm_num [cert_mu_m1_4]
  hcf0 := by norm_num [cert_mu_m1_4]
  hcf1 := by norm_num [cert_mu_m1_4]
  hf_sum := by norm_num [cert_mu_m1_4]
  hcf_eq := by norm_num [cert_mu_m1_4]
  hc1_eq := by norm_num [cert_mu_m1_4]
  hPsym := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [cert_mu_m1_4]
  hP_sdd := by
    intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
      norm_num [Fin.sum_univ_three, cert_mu_m1_4]
  hS_sdd := hS_sdd_mu_m1_4
  hI_sdd := hI_sdd_mu_m1_4
  hw0 := by norm_num [cert_mu_m1_4]
  hw1 := by norm_num [cert_mu_m1_4]

/-- **All-`N` Constant Heavy-Ball Theorem (`mu_m1_4`, with global descent lower bound)**:
For every real inner product space `E`, every `L > 0`, and every `N ≥ 2`:
`∃ k ≤ N, ‖g (x k)‖² ≤ (2 L / (c0 + c₁ N)) (f (x 0) - f_star)`. -/
theorem all_n_hb_mu_m1_4_with_lb {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (((-1 / 4) : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : ℕ, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star)
    (h_hb : IsConstHeavyBall L ((34 / 25) : ℝ) ((34 / 25) : ℝ) ((31 / 500) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-4407595575500272316177147 / 3416556196546005783270000) : ℝ) + ((20979 / 10000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) := by
  have hmain := all_n_heavy_ball_with_lb cert_mu_m1_4 valid_mu_m1_4
    (by
      intro N hN
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [cert_mu_m1_4]
      push_cast
      linarith)
    hL f g x f_star
    (by simpa [cert_mu_m1_4] using h_interp)
    h_lb
    (by simpa [cert_mu_m1_4] using h_hb)
  intro N hN
  rcases hmain N hN with ⟨k, hk, hle⟩
  refine ⟨k, hk, ?_⟩
  have heq : (-(cert_mu_m1_4.c₁ : ℝ) - 2 * ((cert_mu_m1_4.c_g0 : ℝ) + (cert_mu_m1_4.c_g1 : ℝ)) + 1) +
      (cert_mu_m1_4.c₁ : ℝ) * (N : ℝ) =
      ((-4407595575500272316177147 / 3416556196546005783270000) : ℝ) + ((20979 / 10000) : ℝ) * (N : ℝ) := by
    dsimp only [cert_mu_m1_4]; push_cast; ring
  rw [heq] at hle
  exact hle

/-- **All-`N` Constant Heavy-Ball Theorem (`mu_m1_4`, assuming only `f (x k) ≥ f_star`)**. -/
theorem all_n_hb_mu_m1_4_no_lb {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (((-1 / 4) : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : ℕ, f_star ≤ f (x k))
    (h_hb : IsConstHeavyBall L ((34 / 25) : ℝ) ((34 / 25) : ℝ) ((31 / 500) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-7824151772046278099447147 / 3416556196546005783270000) : ℝ) + ((20979 / 10000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) := by
  have hmain := all_n_heavy_ball_no_lb cert_mu_m1_4 valid_mu_m1_4
    (by
      intro N hN
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [cert_mu_m1_4]
      push_cast
      linarith)
    hL f g x f_star
    (by simpa [cert_mu_m1_4] using h_interp)
    h_lb
    (by simpa [cert_mu_m1_4] using h_hb)
  intro N hN
  rcases hmain N hN with ⟨k, hk, hle⟩
  refine ⟨k, hk, ?_⟩
  have heq : (-(cert_mu_m1_4.c₁ : ℝ) - 2 * ((cert_mu_m1_4.c_g0 : ℝ) + (cert_mu_m1_4.c_g1 : ℝ))) +
      (cert_mu_m1_4.c₁ : ℝ) * (N : ℝ) =
      ((-7824151772046278099447147 / 3416556196546005783270000) : ℝ) + ((20979 / 10000) : ℝ) * (N : ℝ) := by
    dsimp only [cert_mu_m1_4]; push_cast; ring
  rw [heq] at hle
  exact hle

/-- Universal strict dominance over ALL constant Gradient Descent stepsizes `h ∈ [0, 2/(1+μ))`. -/
theorem slope_mu_m1_4_beats_all_gd :
    ∀ h : ℝ, 0 ≤ h → (1 + ((-1 / 4) : ℝ)) * h < 2 → cGD ((-1 / 4) : ℝ) h < ((20979 / 10000) : ℝ) :=
  gd_cubic_dominance (h₀ := ((691 / 500) : ℝ)) (r := ((2191 / 1000) : ℝ))
    (s := ((2509 / 500000) : ℝ)) (t := ((2789129 / 250000000) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h => by ring)

/-! ### Hypoconvex (μ = -L/10, α = 38/25, β = 1/10) -/

def cert_mu_m1_10 : AllNLyapCert where
  μ := (-1 / 10)
  α := (38 / 25)
  β := (1 / 10)
  c₁ := (2561 / 1000)
  cf := (42029675 / 157696308)
  lam := fun i => match i.val with | 0 => (601 / 946) | 1 => (119 / 972) | 2 => (6866022799 / 5834763396) | 3 => (51 / 259) | 4 => 0 | _ => (169 / 686)
  P := fun a b => match a.val, b.val with
      | 0, 0 => (79 / 170) | 0, 1 => (156 / 295) | 0, 2 => (199 / 721)
      | 1, 0 => (156 / 295) | 1, 1 => (556 / 467) | 1, 2 => (529 / 905)
      | 2, 0 => (199 / 721) | 2, 1 => (529 / 905) | 2, 2 => (339 / 704)
      | _, _ => 0
  v := fun i => match i.val with | 0 => (364366307 / 691174000) | 1 => (499 / 979) | _ => (86 / 353)
  c_g0 := (4309999128222461579287 / 14025684599471922300000)
  c_g1 := (84357359675002289 / 538987582841400000)
  BP := fun a b => match a.val, b.val with
      | 0, 0 => (62 / 99) | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => (60 / 71) | 1, 1 => (40 / 63) | 1, 2 => 0
      | 2, 0 => (15 / 34) | 2, 1 => (1 / 3) | 2, 2 => (8 / 25)
      | _, _ => 0
  BS := fun a b => match a.val, b.val with
      | 0, 0 => (161 / 251) | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
      | 1, 0 => (891 / 842) | 1, 1 => (4 / 721) | 1, 2 => 0 | 1, 3 => 0
      | 2, 0 => (64 / 969) | 2, 1 => (1 / 820) | 2, 2 => (3 / 829) | 2, 3 => 0
      | 3, 0 => (-20 / 189) | 3, 1 => 0 | 3, 2 => (-1 / 951) | 3, 3 => (2 / 887)
      | _, _ => 0
  BI := fun a b => match a.val, b.val with
      | 0, 0 => (43 / 470) | 0, 1 => 0
      | 1, 0 => (79 / 864) | 1, 1 => (3 / 949)
      | _, _ => 0

private lemma hS_sdd_mu_m1_10 : ∀ i : Fin 4,
    (∑ j ∈ Finset.univ.erase i, |lyapSStep cert_mu_m1_10 i j - ∑ r : Fin 4, cert_mu_m1_10.BS i r * cert_mu_m1_10.BS j r|) ≤
      lyapSStep cert_mu_m1_10 i i - ∑ r : Fin 4, cert_mu_m1_10.BS i r * cert_mu_m1_10.BS i r := by
  intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
    norm_num [Fin.sum_univ_four, cert_mu_m1_10, lyapSStep, interpMatQ, Fin.sum_univ_three, Fin.sum_univ_six]

private lemma hI_sdd_mu_m1_10 : ∀ i : Fin 2,
    (∑ j ∈ Finset.univ.erase i, |lyapSInit cert_mu_m1_10 i j - ∑ r : Fin 2, cert_mu_m1_10.BI i r * cert_mu_m1_10.BI j r|) ≤
      lyapSInit cert_mu_m1_10 i i - ∑ r : Fin 2, cert_mu_m1_10.BI i r * cert_mu_m1_10.BI i r := by
  intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three, cert_mu_m1_10, lyapSInit, interpMatQ]

lemma valid_mu_m1_10 : ValidAllNLyapCert cert_mu_m1_10 where
  hμ := by norm_num [cert_mu_m1_10]
  hlam := by intro r; fin_cases r <;> norm_num [cert_mu_m1_10]
  hv := by intro j; fin_cases j <;> norm_num [cert_mu_m1_10]
  hcf0 := by norm_num [cert_mu_m1_10]
  hcf1 := by norm_num [cert_mu_m1_10]
  hf_sum := by norm_num [cert_mu_m1_10]
  hcf_eq := by norm_num [cert_mu_m1_10]
  hc1_eq := by norm_num [cert_mu_m1_10]
  hPsym := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [cert_mu_m1_10]
  hP_sdd := by
    intro i; rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; fin_cases i <;>
      norm_num [Fin.sum_univ_three, cert_mu_m1_10]
  hS_sdd := hS_sdd_mu_m1_10
  hI_sdd := hI_sdd_mu_m1_10
  hw0 := by norm_num [cert_mu_m1_10]
  hw1 := by norm_num [cert_mu_m1_10]

/-- **All-`N` Constant Heavy-Ball Theorem (`mu_m1_10`, with global descent lower bound)**:
For every real inner product space `E`, every `L > 0`, and every `N ≥ 2`:
`∃ k ≤ N, ‖g (x k)‖² ≤ (2 L / (c0 + c₁ N)) (f (x 0) - f_star)`. -/
theorem all_n_hb_mu_m1_10_with_lb {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (((-1 / 10) : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : ℕ, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star)
    (h_hb : IsConstHeavyBall L ((38 / 25) : ℝ) ((38 / 25) : ℝ) ((1 / 10) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-62827979775023218397951 / 25246232279049460140000) : ℝ) + ((2561 / 1000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) := by
  have hmain := all_n_heavy_ball_with_lb cert_mu_m1_10 valid_mu_m1_10
    (by
      intro N hN
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [cert_mu_m1_10]
      push_cast
      linarith)
    hL f g x f_star
    (by simpa [cert_mu_m1_10] using h_interp)
    h_lb
    (by simpa [cert_mu_m1_10] using h_hb)
  intro N hN
  rcases hmain N hN with ⟨k, hk, hle⟩
  refine ⟨k, hk, ?_⟩
  have heq : (-(cert_mu_m1_10.c₁ : ℝ) - 2 * ((cert_mu_m1_10.c_g0 : ℝ) + (cert_mu_m1_10.c_g1 : ℝ)) + 1) +
      (cert_mu_m1_10.c₁ : ℝ) * (N : ℝ) =
      ((-62827979775023218397951 / 25246232279049460140000) : ℝ) + ((2561 / 1000) : ℝ) * (N : ℝ) := by
    dsimp only [cert_mu_m1_10]; push_cast; ring
  rw [heq] at hle
  exact hle

/-- **All-`N` Constant Heavy-Ball Theorem (`mu_m1_10`, assuming only `f (x k) ≥ f_star`)**. -/
theorem all_n_hb_mu_m1_10_no_lb {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (((-1 / 10) : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : ℕ, f_star ≤ f (x k))
    (h_hb : IsConstHeavyBall L ((38 / 25) : ℝ) ((38 / 25) : ℝ) ((1 / 10) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-88074212054072678537951 / 25246232279049460140000) : ℝ) + ((2561 / 1000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) := by
  have hmain := all_n_heavy_ball_no_lb cert_mu_m1_10 valid_mu_m1_10
    (by
      intro N hN
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [cert_mu_m1_10]
      push_cast
      linarith)
    hL f g x f_star
    (by simpa [cert_mu_m1_10] using h_interp)
    h_lb
    (by simpa [cert_mu_m1_10] using h_hb)
  intro N hN
  rcases hmain N hN with ⟨k, hk, hle⟩
  refine ⟨k, hk, ?_⟩
  have heq : (-(cert_mu_m1_10.c₁ : ℝ) - 2 * ((cert_mu_m1_10.c_g0 : ℝ) + (cert_mu_m1_10.c_g1 : ℝ))) +
      (cert_mu_m1_10.c₁ : ℝ) * (N : ℝ) =
      ((-88074212054072678537951 / 25246232279049460140000) : ℝ) + ((2561 / 1000) : ℝ) * (N : ℝ) := by
    dsimp only [cert_mu_m1_10]; push_cast; ring
  rw [heq] at hle
  exact hle

/-- Universal strict dominance over ALL constant Gradient Descent stepsizes `h ∈ [0, 2/(1+μ))`. -/
theorem slope_mu_m1_10_beats_all_gd :
    ∀ h : ℝ, 0 ≤ h → (1 + ((-1 / 10) : ℝ)) * h < 2 → cGD ((-1 / 10) : ℝ) h < ((2561 / 1000) : ℝ) :=
  gd_cubic_dominance (h₀ := ((194 / 125) : ℝ)) (r := ((1319 / 625) : ℝ))
    (s := ((6139 / 1250000) : ℝ)) (t := ((1510589 / 39062500) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h => by ring)

/-! ### Exact Crossover Threshold Theorems (`with_lb` and `no_lb`) Across All 5 Regimes -/

/-- Exact crossover threshold (`N₀ = 2089`) for smooth nonconvex clean Heavy-Ball (`μ = -L`):
for ALL `N ≥ 2089`, the certified Heavy-Ball denominator strictly exceeds optimal constant-GD
`1 + (8 / (3 √3)) N` (`with_lb`) and `(8 / (3 √3)) N` (`no_lb`), as well as `cGD (-1) h`
for every `h ≥ 0`. -/
theorem hb_mu_m1_clean_beats_gd_from_2089 :
    ∀ N : ℕ, 2089 ≤ N →
      (1 : ℝ) + (8 / (3 * Real.sqrt 3)) * (N : ℝ) <
        ((-63859931690772417820939261040063991 / 505442250244988259320155345661200000) : ℝ) +
          ((77007 / 50000) : ℝ) * (N : ℝ) ∧
      (8 / (3 * Real.sqrt 3)) * (N : ℝ) <
        ((-569302181935760677141094606701263991 / 505442250244988259320155345661200000) : ℝ) +
          ((77007 / 50000) : ℝ) * (N : ℝ) := by
  have heff : 8 / (3 * Real.sqrt 3) <
      ((77007 / 50000) : ℝ) -
        (1 - ((-63859931690772417820939261040063991 / 505442250244988259320155345661200000) : ℝ)) /
          (2089 : ℝ) := by
    have hsq : (8 / (3 * Real.sqrt 3)) ^ 2 <
        (((77007 / 50000) : ℝ) -
          (1 - ((-63859931690772417820939261040063991 / 505442250244988259320155345661200000) : ℝ)) /
            (2089 : ℝ)) ^ 2 := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hlhs : (8 / (3 * Real.sqrt 3)) ^ 2 = 64 / 27 := by
        rw [div_pow, mul_pow, h3]; norm_num
      rw [hlhs]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  intro N hN
  have hcross := crossover_from_eff_slope (μ := -1)
    (c₀ := ((-63859931690772417820939261040063991 / 505442250244988259320155345661200000) : ℝ))
    (c₁ := ((77007 / 50000) : ℝ)) (N₀ := 2089) (by omega) (by norm_num)
    (fun h hh _ => lt_of_le_of_lt (cGD_m1_le_peak hh) heff)
    N hN (2 / Real.sqrt 3) (by positivity) (by norm_num)
  rw [cGD_m1_peak] at hcross
  refine ⟨hcross.1, ?_⟩
  have hsub : ((-63859931690772417820939261040063991 / 505442250244988259320155345661200000) : ℝ) - 1 =
      ((-569302181935760677141094606701263991 / 505442250244988259320155345661200000) : ℝ) := by norm_num
  linarith [hcross.2, hsub]

/-- Exact crossover threshold (`N₀ = 1918`, `with_lb`) for smooth nonconvex refined Heavy-Ball (`μ = -L`):
for ALL `N ≥ 1918`, `1 + (8 / (3 √3)) N < c₀_lb + c₁ N`. -/
theorem hb_mu_m1_opt_beats_gd_with_lb_from_1918 :
    ∀ N : ℕ, 1918 ≤ N →
      (1 : ℝ) + (8 / (3 * Real.sqrt 3)) * (N : ℝ) <
        ((-738264239404053325674886330200302863 / 6129424547170374206179315554375000000) : ℝ) +
          ((308037 / 200000) : ℝ) * (N : ℝ) := by
  have heff : 8 / (3 * Real.sqrt 3) <
      ((308037 / 200000) : ℝ) -
        (1 - ((-738264239404053325674886330200302863 / 6129424547170374206179315554375000000) : ℝ)) /
          (1918 : ℝ) := by
    have hsq : (8 / (3 * Real.sqrt 3)) ^ 2 <
        (((308037 / 200000) : ℝ) -
          (1 - ((-738264239404053325674886330200302863 / 6129424547170374206179315554375000000) : ℝ)) /
            (1918 : ℝ)) ^ 2 := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hlhs : (8 / (3 * Real.sqrt 3)) ^ 2 = 64 / 27 := by
        rw [div_pow, mul_pow, h3]; norm_num
      rw [hlhs]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  intro N hN
  have hcross := crossover_from_eff_slope (μ := -1)
    (c₀ := ((-738264239404053325674886330200302863 / 6129424547170374206179315554375000000) : ℝ))
    (c₁ := ((308037 / 200000) : ℝ)) (N₀ := 1918) (by omega) (by norm_num)
    (fun h hh _ => lt_of_le_of_lt (cGD_m1_le_peak hh) heff)
    N hN (2 / Real.sqrt 3) (by positivity) (by norm_num)
  rw [cGD_m1_peak] at hcross
  exact hcross.1

/-- Exact crossover threshold (`N₀ = 1918`, `no_lb`) for smooth nonconvex refined Heavy-Ball (`μ = -L`):
for ALL `N ≥ 1918`, `(8 / (3 √3)) N < c₀_no + c₁ N`. -/
theorem hb_mu_m1_opt_beats_gd_no_lb_from_1918 :
    ∀ N : ℕ, 1918 ≤ N →
      (8 / (3 * Real.sqrt 3)) * (N : ℝ) <
        ((-6867688786574427531854201884575302863 / 6129424547170374206179315554375000000) : ℝ) +
          ((308037 / 200000) : ℝ) * (N : ℝ) := by
  intro N hN
  have h1 := hb_mu_m1_opt_beats_gd_with_lb_from_1918 N hN
  have hsub : ((-738264239404053325674886330200302863 / 6129424547170374206179315554375000000) : ℝ) - 1 =
      ((-6867688786574427531854201884575302863 / 6129424547170374206179315554375000000) : ℝ) := by norm_num
  linarith

/-- Exact crossover threshold (`N₀ = 372`) for hypoconvex `μ = -L/2` Heavy-Ball (`with_lb` and `no_lb`),
strictly beating EVERY constant-GD stepsize `h ∈ [0, 4)` for all `N ≥ 372`. -/
theorem hb_mu_m1_2_beats_gd_from_372 :
    ∀ N : ℕ, 372 ≤ N → ∀ h : ℝ, 0 ≤ h → (1 + ((-1 / 2) : ℝ)) * h < 2 →
      (1 : ℝ) + cGD ((-1 / 2) : ℝ) h * (N : ℝ) <
        ((-38481843174841871302249284881526859 / 65914410760170213022773536050350000) : ℝ) +
          ((8971 / 5000) : ℝ) * (N : ℝ) ∧
      cGD ((-1 / 2) : ℝ) h * (N : ℝ) <
        ((-104396253935012084325022820931876859 / 65914410760170213022773536050350000) : ℝ) +
          ((8971 / 5000) : ℝ) * (N : ℝ) := by
  have heff : ∀ h : ℝ, 0 ≤ h → (1 + ((-1 / 2) : ℝ)) * h < 2 →
      cGD ((-1 / 2) : ℝ) h <
        ((8971 / 5000) : ℝ) -
          (1 - ((-38481843174841871302249284881526859 / 65914410760170213022773536050350000) : ℝ)) /
            (372 : ℝ) :=
    gd_cubic_dominance (h₀ := ((157361 / 125000) : ℝ)) (r := ((282361 / 125000) : ℝ))
      (s := ((785137389418901168552060535657618893 / 239454695339680851996794486432912109375000) : ℝ))
      (t := ((341973864041149318783268145244672368972469 / 239454695339680851996794486432912109375000000000) : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h => by ring)
  intro N hN h hh hdom
  have hcross := crossover_from_eff_slope (μ := (-1 / 2 : ℝ))
    (c₀ := ((-38481843174841871302249284881526859 / 65914410760170213022773536050350000) : ℝ))
    (c₁ := ((8971 / 5000) : ℝ)) (N₀ := 372) (by omega) (by norm_num) heff N hN h hh hdom
  have hsub : ((-38481843174841871302249284881526859 / 65914410760170213022773536050350000) : ℝ) - 1 =
      ((-104396253935012084325022820931876859 / 65914410760170213022773536050350000) : ℝ) := by norm_num
  exact ⟨hcross.1, by linarith [hcross.2, hsub]⟩

/-- Exact crossover threshold (`N₀ = 123`) for hypoconvex `μ = -L/4` Heavy-Ball (`with_lb` and `no_lb`),
strictly beating EVERY constant-GD stepsize `h ∈ [0, 8/3)` for all `N ≥ 123`. -/
theorem hb_mu_m1_4_beats_gd_from_123 :
    ∀ N : ℕ, 123 ≤ N → ∀ h : ℝ, 0 ≤ h → (1 + ((-1 / 4) : ℝ)) * h < 2 →
      (1 : ℝ) + cGD ((-1 / 4) : ℝ) h * (N : ℝ) <
        ((-4407595575500272316177147 / 3416556196546005783270000) : ℝ) +
          ((20979 / 10000) : ℝ) * (N : ℝ) ∧
      cGD ((-1 / 4) : ℝ) h * (N : ℝ) <
        ((-7824151772046278099447147 / 3416556196546005783270000) : ℝ) +
          ((20979 / 10000) : ℝ) * (N : ℝ) := by
  have heff : ∀ h : ℝ, 0 ≤ h → (1 + ((-1 / 4) : ℝ)) * h < 2 →
      cGD ((-1 / 4) : ℝ) h <
        ((20979 / 10000) : ℝ) -
          (1 - ((-4407595575500272316177147 / 3416556196546005783270000) : ℝ)) /
            (123 : ℝ) :=
    gd_cubic_dominance (h₀ := ((68913 / 50000) : ℝ)) (r := ((218913 / 100000) : ℝ))
      (s := ((2704955510443730707890192749 / 140078804058386237114070000000000) : ℝ))
      (t := ((949447044033364807760556645538163 / 10505910304378967783555250000000000000) : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h => by ring)
  intro N hN h hh hdom
  have hcross := crossover_from_eff_slope (μ := (-1 / 4 : ℝ))
    (c₀ := ((-4407595575500272316177147 / 3416556196546005783270000) : ℝ))
    (c₁ := ((20979 / 10000) : ℝ)) (N₀ := 123) (by omega) (by norm_num) heff N hN h hh hdom
  have hsub : ((-4407595575500272316177147 / 3416556196546005783270000) : ℝ) - 1 =
      ((-7824151772046278099447147 / 3416556196546005783270000) : ℝ) := by norm_num
  exact ⟨hcross.1, by linarith [hcross.2, hsub]⟩

/-- Exact crossover threshold (`N₀ = 47`) for hypoconvex `μ = -L/10` Heavy-Ball (`with_lb` and `no_lb`),
strictly beating EVERY constant-GD stepsize `h ∈ [0, 20/9)` for all `N ≥ 47`. -/
theorem hb_mu_m1_10_beats_gd_from_47 :
    ∀ N : ℕ, 47 ≤ N → ∀ h : ℝ, 0 ≤ h → (1 + ((-1 / 10) : ℝ)) * h < 2 →
      (1 : ℝ) + cGD ((-1 / 10) : ℝ) h * (N : ℝ) <
        ((-62827979775023218397951 / 25246232279049460140000) : ℝ) +
          ((2561 / 1000) : ℝ) * (N : ℝ) ∧
      cGD ((-1 / 10) : ℝ) h * (N : ℝ) <
        ((-88074212054072678537951 / 25246232279049460140000) : ℝ) +
          ((2561 / 1000) : ℝ) * (N : ℝ) := by
  have heff : ∀ h : ℝ, 0 ≤ h → (1 + ((-1 / 10) : ℝ)) * h < 2 →
      cGD ((-1 / 10) : ℝ) h <
        ((2561 / 1000) : ℝ) -
          (1 - ((-62827979775023218397951 / 25246232279049460140000) : ℝ)) /
            (47 : ℝ) :=
    gd_cubic_dominance (h₀ := ((7681 / 5000) : ℝ)) (r := ((52681 / 25000) : ℝ))
      (s := ((323451647208392367211873 / 1648017940437950870250000000) : ℝ))
      (t := ((24136122528898050443709286711 / 37080403659853894580625000000000) : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h => by ring)
  intro N hN h hh hdom
  have hcross := crossover_from_eff_slope (μ := (-1 / 10 : ℝ))
    (c₀ := ((-62827979775023218397951 / 25246232279049460140000) : ℝ))
    (c₁ := ((2561 / 1000) : ℝ)) (N₀ := 47) (by omega) (by norm_num) heff N hN h hh hdom
  have hsub : ((-62827979775023218397951 / 25246232279049460140000) : ℝ) - 1 =
      ((-88074212054072678537951 / 25246232279049460140000) : ℝ) := by norm_num
  exact ⟨hcross.1, by linarith [hcross.2, hsub]⟩

/-! ### End-to-End First-Principles Master Theorems (Zero Interpolation or `h_lb` Hypotheses) -/

/-- **End-to-End First-Principles Smooth Nonconvex Heavy-Ball Theorem (Refined `μ = -L`)**:
Assumes ONLY Fréchet differentiability `HasGradAt`, `L`-Lipschitz gradient `‖g x - g y‖ ≤ L ‖x - y‖`,
lower boundedness `∀ z, f_star ≤ f z`, and the Heavy-Ball recursion (NO `SmoothHypoconvexInterp`
hypothesis and NO `h_lb` hypothesis). Proves BOTH the universal `N ≥ 2` convergence bound AND
strict domination over optimal constant-stepsize GD `1 + (8 / (3 √3)) N` for all `N ≥ 1918`. -/
theorem all_n_hb_mu_m1_opt_from_lipschitzGrad {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (hgrad : ∀ z : E, HasGradAt f (g z) z)
    (hlip : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hinf : ∀ z : E, f_star ≤ f z)
    (h_hb : IsConstHeavyBall L ((2877 / 2500) : ℝ) ((2877 / 2500) : ℝ) ((793 / 50000) : ℝ) g x) :
    (∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-738264239404053325674886330200302863 / 6129424547170374206179315554375000000) : ℝ) +
          ((308037 / 200000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star)) ∧
    (∀ N : ℕ, 1918 ≤ N →
      (1 : ℝ) + (8 / (3 * Real.sqrt 3)) * (N : ℝ) <
        ((-738264239404053325674886330200302863 / 6129424547170374206179315554375000000) : ℝ) +
          ((308037 / 200000) : ℝ) * (N : ℝ)) := by
  have h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (((-1 : ℚ) : ℝ) * L) L f g (x i) (x j) := by
    intro i j
    simpa using lipschitzGrad_imp_smoothNonconvexInterp hL hgrad hlip (x i) (x j)
  have h_lb : ∀ k : ℕ, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star :=
    fun k => lipschitzGrad_global_lb hL hgrad hlip hinf (x k)
  exact ⟨all_n_hb_mu_m1_opt_with_lb hL f g x f_star h_interp h_lb h_hb,
         hb_mu_m1_opt_beats_gd_with_lb_from_1918⟩

/-- **End-to-End First-Principles Smooth Nonconvex Heavy-Ball Theorem (Clean Rational `μ = -L`)**:
Assumes ONLY `HasGradAt`, `L`-Lipschitz gradient, `∀ z, f_star ≤ f z`, and constant Heavy-Ball
`(α, β) = (23/20, 1/50)`. Proves the universal `N ≥ 2` convergence bound AND strict domination
over optimal constant-stepsize GD for all `N ≥ 2089`. -/
theorem all_n_hb_mu_m1_clean_from_lipschitzGrad {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (hgrad : ∀ z : E, HasGradAt f (g z) z)
    (hlip : ∀ u v : E, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hinf : ∀ z : E, f_star ≤ f z)
    (h_hb : IsConstHeavyBall L ((23 / 20) : ℝ) ((23 / 20) : ℝ) ((1 / 50) : ℝ) g x) :
    (∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-63859931690772417820939261040063991 / 505442250244988259320155345661200000) : ℝ) +
          ((77007 / 50000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star)) ∧
    (∀ N : ℕ, 2089 ≤ N →
      (1 : ℝ) + (8 / (3 * Real.sqrt 3)) * (N : ℝ) <
        ((-63859931690772417820939261040063991 / 505442250244988259320155345661200000) : ℝ) +
          ((77007 / 50000) : ℝ) * (N : ℝ)) := by
  have h_interp : ∀ i j : ℕ, SmoothHypoconvexInterp (((-1 : ℚ) : ℝ) * L) L f g (x i) (x j) := by
    intro i j
    simpa using lipschitzGrad_imp_smoothNonconvexInterp hL hgrad hlip (x i) (x j)
  have h_lb : ∀ k : ℕ, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star :=
    fun k => lipschitzGrad_global_lb hL hgrad hlip hinf (x k)
  exact ⟨all_n_hb_mu_m1_clean_with_lb hL f g x f_star h_interp h_lb h_hb,
         fun N hN => (hb_mu_m1_clean_beats_gd_from_2089 N hN).1⟩

/-- **End-to-End First-Principles Hypoconvex Heavy-Ball Theorem (`μ = -L/2`)**:
Assumes ONLY `HasGradAt`, convexity of `f + (L/4)‖·‖²` and `(L/2)‖·‖² - f`, `∀ z, f_star ≤ f z`,
and constant Heavy-Ball `(α, β) = (5/4, 7/200)`. -/
theorem all_n_hb_mu_m1_2_from_differentiable {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (hgrad : ∀ z : E, HasGradAt f (g z) z)
    (hlower : ConvexOn ℝ Set.univ (fun z => f z - (((-1 / 2 : ℝ) * L) / 2) * ‖z‖ ^ 2))
    (hupper : ConvexOn ℝ Set.univ (fun z => (L / 2) * ‖z‖ ^ 2 - f z))
    (hinf : ∀ z : E, f_star ≤ f z)
    (h_hb : IsConstHeavyBall L ((5 / 4) : ℝ) ((5 / 4) : ℝ) ((7 / 200) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-38481843174841871302249284881526859 / 65914410760170213022773536050350000) : ℝ) +
          ((8971 / 5000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) :=
  all_n_hb_mu_m1_2_with_lb hL f g x f_star
    (fun i j => smoothHypoconvex_imp_interp (by linarith) hgrad hlower hupper (x i) (x j))
    (fun k => smoothHypoconvex_global_lb hL hgrad hupper hinf (x k))
    h_hb

/-- **End-to-End First-Principles Hypoconvex Heavy-Ball Theorem (`μ = -L/4`)**:
Assumes ONLY `HasGradAt`, convexity of `f + (L/8)‖·‖²` and `(L/2)‖·‖² - f`, `∀ z, f_star ≤ f z`,
and constant Heavy-Ball `(α, β) = (34/25, 31/500)`. -/
theorem all_n_hb_mu_m1_4_from_differentiable {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (hgrad : ∀ z : E, HasGradAt f (g z) z)
    (hlower : ConvexOn ℝ Set.univ (fun z => f z - (((-1 / 4 : ℝ) * L) / 2) * ‖z‖ ^ 2))
    (hupper : ConvexOn ℝ Set.univ (fun z => (L / 2) * ‖z‖ ^ 2 - f z))
    (hinf : ∀ z : E, f_star ≤ f z)
    (h_hb : IsConstHeavyBall L ((34 / 25) : ℝ) ((34 / 25) : ℝ) ((31 / 500) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-4407595575500272316177147 / 3416556196546005783270000) : ℝ) +
          ((20979 / 10000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) :=
  all_n_hb_mu_m1_4_with_lb hL f g x f_star
    (fun i j => smoothHypoconvex_imp_interp (by linarith) hgrad hlower hupper (x i) (x j))
    (fun k => smoothHypoconvex_global_lb hL hgrad hupper hinf (x k))
    h_hb

/-- **End-to-End First-Principles Hypoconvex Heavy-Ball Theorem (`μ = -L/10`)**:
Assumes ONLY `HasGradAt`, convexity of `f + (L/20)‖·‖²` and `(L/2)‖·‖² - f`, `∀ z, f_star ≤ f z`,
and constant Heavy-Ball `(α, β) = (38/25, 1/10)`. -/
theorem all_n_hb_mu_m1_10_from_differentiable {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : ℕ → E) (f_star : ℝ)
    (hgrad : ∀ z : E, HasGradAt f (g z) z)
    (hlower : ConvexOn ℝ Set.univ (fun z => f z - (((-1 / 10 : ℝ) * L) / 2) * ‖z‖ ^ 2))
    (hupper : ConvexOn ℝ Set.univ (fun z => (L / 2) * ‖z‖ ^ 2 - f z))
    (hinf : ∀ z : E, f_star ≤ f z)
    (h_hb : IsConstHeavyBall L ((38 / 25) : ℝ) ((38 / 25) : ℝ) ((1 / 10) : ℝ) g x) :
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, k ≤ N ∧
      ‖g (x k)‖ ^ 2 ≤
        (2 * L / (((-62827979775023218397951 / 25246232279049460140000) : ℝ) +
          ((2561 / 1000) : ℝ) * (N : ℝ))) * (f (x 0) - f_star) :=
  all_n_hb_mu_m1_10_with_lb hL f g x f_star
    (fun i j => smoothHypoconvex_imp_interp (by linarith) hgrad hlower hupper (x i) (x j))
    (fun k => smoothHypoconvex_global_lb hL hgrad hupper hinf (x k))
    h_hb

end NonconvexHBPEP
