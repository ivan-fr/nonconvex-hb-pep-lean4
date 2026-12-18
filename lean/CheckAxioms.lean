import NonconvexHBPEP

/-!
# Strict Kernel Axiom Audit (`#print axioms`)

Every master theorem MUST depend strictly on the standard Lean 4 / Mathlib foundation:
  `[propext, Classical.choice, Quot.sound]`
with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/

-- Section 0: First-Principles Derivation of SmoothHypoconvexInterp & Global Descent Lower Bound (6)
#print axioms NonconvexHBPEP.lipschitzGrad_descent_lemma
#print axioms NonconvexHBPEP.lipschitzGrad_global_lb
#print axioms NonconvexHBPEP.convex_descent_cocoercive
#print axioms NonconvexHBPEP.smoothHypoconvex_imp_interp
#print axioms NonconvexHBPEP.smoothHypoconvex_global_lb
#print axioms NonconvexHBPEP.lipschitzGrad_imp_smoothNonconvexInterp

-- Flagship Theorem 1: All-N Nonconvex & Hypoconvex Heavy-Ball (5 regimes × with_lb / no_lb / GD slope / crossover / first-principles = 28)
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_clean_with_lb
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_clean_no_lb
#print axioms NonconvexHBPEP.slope_mu_m1_clean_gt_eight_over_three_sqrt_three
#print axioms NonconvexHBPEP.slope_mu_m1_clean_beats_all_gd
#print axioms NonconvexHBPEP.hb_mu_m1_clean_beats_gd_from_2089
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_clean_from_lipschitzGrad

#print axioms NonconvexHBPEP.all_n_hb_mu_m1_opt_with_lb
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_opt_no_lb
#print axioms NonconvexHBPEP.slope_mu_m1_opt_gt_eight_over_three_sqrt_three
#print axioms NonconvexHBPEP.slope_mu_m1_opt_beats_all_gd
#print axioms NonconvexHBPEP.hb_mu_m1_opt_beats_gd_with_lb_from_1918
#print axioms NonconvexHBPEP.hb_mu_m1_opt_beats_gd_no_lb_from_1918
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_opt_from_lipschitzGrad

#print axioms NonconvexHBPEP.all_n_hb_mu_m1_2_with_lb
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_2_no_lb
#print axioms NonconvexHBPEP.slope_mu_m1_2_beats_all_gd
#print axioms NonconvexHBPEP.hb_mu_m1_2_beats_gd_from_372
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_2_from_differentiable

#print axioms NonconvexHBPEP.all_n_hb_mu_m1_4_with_lb
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_4_no_lb
#print axioms NonconvexHBPEP.slope_mu_m1_4_beats_all_gd
#print axioms NonconvexHBPEP.hb_mu_m1_4_beats_gd_from_123
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_4_from_differentiable

#print axioms NonconvexHBPEP.all_n_hb_mu_m1_10_with_lb
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_10_no_lb
#print axioms NonconvexHBPEP.slope_mu_m1_10_beats_all_gd
#print axioms NonconvexHBPEP.hb_mu_m1_10_beats_gd_from_47
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_10_from_differentiable

-- Theorem 2A: All 10 Finite-N Smooth Nonconvex Heavy-Ball Theorems (N = 2..6, with_lb & no_lb)
#print axioms NonconvexHBPEP.nc_hb_N2_with_lb_bound
#print axioms NonconvexHBPEP.nc_hb_N2_no_lb_bound
#print axioms NonconvexHBPEP.nc_hb_N3_with_lb_bound
#print axioms NonconvexHBPEP.nc_hb_N3_no_lb_bound
#print axioms NonconvexHBPEP.nc_hb_N4_with_lb_bound
#print axioms NonconvexHBPEP.nc_hb_N4_no_lb_bound
#print axioms NonconvexHBPEP.nc_hb_N5_with_lb_bound
#print axioms NonconvexHBPEP.nc_hb_N5_no_lb_bound
#print axioms NonconvexHBPEP.nc_hb_N6_with_lb_bound
#print axioms NonconvexHBPEP.nc_hb_N6_no_lb_bound

-- Theorem 2B: Finite-Horizon Time-Varying Heavy-Ball (Smooth Convex N = 2, 3, 4, 8 & Strongly Convex κ = 10, N = 5)
#print axioms NonconvexHBPEP.conv_tvhb_f_N2_bound
#print axioms NonconvexHBPEP.conv_tvhb_f_N3_bound
#print axioms NonconvexHBPEP.conv_tvhb_f_N4_bound
#print axioms NonconvexHBPEP.conv_tvhb_f_N8_bound
#print axioms NonconvexHBPEP.sc10_tvhb_f_N5_bound

-- Theorem 3: Exact N = 2 Algebraic Minimal Polynomials, Radicals, Unique Root Isolation (∃!), and Q[X] Irreducibility (9 + 6 + 9 = 24)
#print axioms NonconvexHBPEP.tvhb_N2_alpha0_golden
#print axioms NonconvexHBPEP.tvhb_N2_alpha1_root_unique
#print axioms NonconvexHBPEP.tvhb_N2_alpha1_root
#print axioms NonconvexHBPEP.tvhb_N2_beta0_root_unique
#print axioms NonconvexHBPEP.tvhb_N2_beta0_root
#print axioms NonconvexHBPEP.tvhb_N2_tau2_root_unique
#print axioms NonconvexHBPEP.tvhb_N2_tau2_root
#print axioms NonconvexHBPEP.obsf_N2_h1_root_unique
#print axioms NonconvexHBPEP.obsf_N2_h1_root
#print axioms NonconvexHBPEP.obsf_N2_tau2_root_unique
#print axioms NonconvexHBPEP.obsf_N2_tau2_root
#print axioms NonconvexHBPEP.obsf_N2_reciprocity
#print axioms NonconvexHBPEP.gd_g_from_x_N2_h1_radical
#print axioms NonconvexHBPEP.gd_g_from_x_N2_G2_root_unique
#print axioms NonconvexHBPEP.gd_g_from_x_N2_G2_root

#print axioms NonconvexHBPEP.tvhb_N2_alpha0_poly_irreducible
#print axioms NonconvexHBPEP.tvhb_N2_alpha1_poly_irreducible
#print axioms NonconvexHBPEP.tvhb_N2_beta0_poly_irreducible
#print axioms NonconvexHBPEP.tvhb_N2_tau2_poly_irreducible
#print axioms NonconvexHBPEP.obsf_N2_h1_poly_irreducible
#print axioms NonconvexHBPEP.obsf_N2_tau2_poly_irreducible
#print axioms NonconvexHBPEP.obsf_N2_C2_poly_irreducible
#print axioms NonconvexHBPEP.gd_g_from_x_N2_h1_poly_irreducible
#print axioms NonconvexHBPEP.gd_g_from_x_N2_G2_poly_irreducible
