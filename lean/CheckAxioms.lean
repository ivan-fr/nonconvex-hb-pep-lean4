import NonconvexHBPEP

/-!
# Strict Kernel Axiom Audit (`#print axioms`)

Every master theorem MUST depend strictly on the standard Lean 4 / Mathlib foundation:
  `[propext, Classical.choice, Quot.sound]`
with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/

-- Flagship Theorem 1: All-N Nonconvex & Hypoconvex Heavy-Ball (5 regimes × with_lb / no_lb / GD dominance)
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_clean_with_lb
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_clean_no_lb
#print axioms NonconvexHBPEP.slope_mu_m1_clean_gt_eight_over_three_sqrt_three
#print axioms NonconvexHBPEP.slope_mu_m1_clean_beats_all_gd

#print axioms NonconvexHBPEP.all_n_hb_mu_m1_opt_with_lb
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_opt_no_lb
#print axioms NonconvexHBPEP.slope_mu_m1_opt_gt_eight_over_three_sqrt_three
#print axioms NonconvexHBPEP.slope_mu_m1_opt_beats_all_gd

#print axioms NonconvexHBPEP.all_n_hb_mu_m1_2_with_lb
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_2_no_lb
#print axioms NonconvexHBPEP.slope_mu_m1_2_beats_all_gd

#print axioms NonconvexHBPEP.all_n_hb_mu_m1_4_with_lb
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_4_no_lb
#print axioms NonconvexHBPEP.slope_mu_m1_4_beats_all_gd

#print axioms NonconvexHBPEP.all_n_hb_mu_m1_10_with_lb
#print axioms NonconvexHBPEP.all_n_hb_mu_m1_10_no_lb
#print axioms NonconvexHBPEP.slope_mu_m1_10_beats_all_gd

-- Theorem 2A: Finite-N Smooth Nonconvex Heavy-Ball (N = 2, 3, 6)
#print axioms NonconvexHBPEP.nc_hb_N2_with_lb_bound
#print axioms NonconvexHBPEP.nc_hb_N3_with_lb_bound
#print axioms NonconvexHBPEP.nc_hb_N6_with_lb_bound

-- Theorem 2B: Super-Silver Time-Varying Heavy-Ball (Smooth Convex N = 2, 3, 4, 8 & Strongly Convex κ = 10, N = 5)
#print axioms NonconvexHBPEP.conv_tvhb_f_N2_bound
#print axioms NonconvexHBPEP.conv_tvhb_f_N3_bound
#print axioms NonconvexHBPEP.conv_tvhb_f_N4_bound
#print axioms NonconvexHBPEP.conv_tvhb_f_N8_bound
#print axioms NonconvexHBPEP.sc10_tvhb_f_N5_bound

-- Theorem 3: Exact N = 2 Algebraic Minimal Polynomials & Closed-Form Radicals
#print axioms NonconvexHBPEP.tvhb_N2_alpha0_golden
#print axioms NonconvexHBPEP.tvhb_N2_alpha1_root
#print axioms NonconvexHBPEP.tvhb_N2_beta0_root
#print axioms NonconvexHBPEP.tvhb_N2_tau2_root
#print axioms NonconvexHBPEP.obsf_N2_h1_root
#print axioms NonconvexHBPEP.obsf_N2_tau2_root
#print axioms NonconvexHBPEP.obsf_N2_reciprocity
#print axioms NonconvexHBPEP.gd_g_from_x_N2_h1_radical
#print axioms NonconvexHBPEP.gd_g_from_x_N2_G2_root
