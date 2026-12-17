module

public import NonconvexHBPEP.FinitePEPEngine

@[expose] public section

/-!
# Flagship Finite-Horizon Time-Varying Heavy-Ball (`TV-HB`) Theorems

Pure-kernel Lean 4.37.0 Hilbert-space proofs (`∀ E [InnerProductSpace ℝ E]`, `∀ L > 0`)
certifying exact rational function-value bounds `f(x_N) - f(x_★) ≤ C_N · L · ‖x_0 - x_★‖²`
for time-varying Polyak Heavy-Ball (gradients evaluated strictly at `x_k`, zero extrapolation):

1. Smooth Convex (`μ = 0`):
   - `N = 2`: `C₂ = 1589784 / 25685437 ≈ 0.061894` (`-6.14%` vs `OBS-F`).
   - `N = 3`: `C₃ = 1878847 / 49061195 ≈ 0.038296` (`-10.72%` vs `OBS-F`).
   - `N = 4`: `C₄ = 10067363 / 378936665 ≈ 0.026567` (`-14.77%` vs `OBS-F`).
   - `N = 8`: `C₈ = 7936197 / 758771161 ≈ 0.010459` (`-24.99%` vs `OBS-F`).
2. Strongly Convex (`μ = L / 10`, `κ = 10`):
   - `N = 5`: `C₅ = 3392452 / 711338563 ≈ 0.004769` (`-37.91%` vs Optimal GD, `-92.90%` vs Constant GD).
-/

open scoped RealInnerProductSpace BigOperators

namespace NonconvexHBPEP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Helper expanding `∑ i : Fin 10, f i` directly without deep `Fin.succ` recursion. -/
private lemma sum_fin10 {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-! ### Smooth Convex `TV-HB` `N = 2` (`-6.14%` vs `OBS-F`) -/

def conv_tvhb_f_N2_X : Fin 4 → Fin 4 → ℚ :=
  fun a b => match a.val, b.val with
      | 0, 0 => 1
      | 1, 0 => 1 | 1, 1 => (-10946 / 6765)
      | 2, 0 => 1 | 2, 1 => (-75078614 / 42842745) | 2, 2 => (-9936 / 5561)
      | _, _ => 0

def conv_tvhb_f_N2_G : Fin 4 → Fin 4 → ℚ :=
  fun i a => if i.val < 3 ∧ a.val = i.val + 1 then 1 else 0

def conv_tvhb_f_N2_lam : List (Fin 4 × Fin 4 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (2150995827253254317213749186459 / 8688184542751091934364590000000)),
    (⟨0, by omega⟩, ⟨2, by omega⟩, (1 / 8454695)),
    (⟨0, by omega⟩, ⟨3, by omega⟩, (1 / 4869402)),
    (⟨1, by omega⟩, ⟨0, by omega⟩, (1 / 10000000)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (976995471775662320589102037027117 / 1507326343120521663184357904142360)),
    (⟨1, by omega⟩, ⟨3, by omega⟩, (5 / 8928609)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (1 / 3403448)),
    (⟨2, by omega⟩, ⟨1, by omega⟩, (1 / 9274527)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (2 / 8544027)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (2456217 / 9921020)),
    (⟨3, by omega⟩, ⟨1, by omega⟩, (162652537945534207085086333608047 / 406034525847648063968660710761780)),
    (⟨3, by omega⟩, ⟨2, by omega⟩, (697746 / 1983157))
  ]

def conv_tvhb_f_N2_B : Fin 4 → Fin 4 → ℚ :=
  fun a b => match a.val, b.val with
      | 0, 0 => (3432 / 13795)
      | 1, 0 => (-41989 / 84388) | 1, 1 => (25 / 68644)
      | 2, 0 => (-20673 / 25678) | 2, 1 => (59 / 52379) | 2, 2 => (3 / 7651)
      | 3, 0 => (-55633 / 78677) | 3, 1 => (13 / 13133) | 3, 2 => (42 / 71159) | 3, 3 => (15 / 88817)
      | _, _ => 0

private lemma conv_tvhb_f_N2_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 4),
      |convexGramMatQ 2 0 (1589784 / 25685437) conv_tvhb_f_N2_X conv_tvhb_f_N2_G conv_tvhb_f_N2_lam ⟨0, by omega⟩ j -
        ∑ r : Fin 4, conv_tvhb_f_N2_B ⟨0, by omega⟩ r * conv_tvhb_f_N2_B j r|) ≤
    convexGramMatQ 2 0 (1589784 / 25685437) conv_tvhb_f_N2_X conv_tvhb_f_N2_G conv_tvhb_f_N2_lam ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 4, conv_tvhb_f_N2_B ⟨0, by omega⟩ r * conv_tvhb_f_N2_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_four, convexGramMatQ, interpMatQ, conv_tvhb_f_N2_X, conv_tvhb_f_N2_G, conv_tvhb_f_N2_lam, conv_tvhb_f_N2_B]

private lemma conv_tvhb_f_N2_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 4),
      |convexGramMatQ 2 0 (1589784 / 25685437) conv_tvhb_f_N2_X conv_tvhb_f_N2_G conv_tvhb_f_N2_lam ⟨1, by omega⟩ j -
        ∑ r : Fin 4, conv_tvhb_f_N2_B ⟨1, by omega⟩ r * conv_tvhb_f_N2_B j r|) ≤
    convexGramMatQ 2 0 (1589784 / 25685437) conv_tvhb_f_N2_X conv_tvhb_f_N2_G conv_tvhb_f_N2_lam ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 4, conv_tvhb_f_N2_B ⟨1, by omega⟩ r * conv_tvhb_f_N2_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_four, convexGramMatQ, interpMatQ, conv_tvhb_f_N2_X, conv_tvhb_f_N2_G, conv_tvhb_f_N2_lam, conv_tvhb_f_N2_B]

private lemma conv_tvhb_f_N2_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 4),
      |convexGramMatQ 2 0 (1589784 / 25685437) conv_tvhb_f_N2_X conv_tvhb_f_N2_G conv_tvhb_f_N2_lam ⟨2, by omega⟩ j -
        ∑ r : Fin 4, conv_tvhb_f_N2_B ⟨2, by omega⟩ r * conv_tvhb_f_N2_B j r|) ≤
    convexGramMatQ 2 0 (1589784 / 25685437) conv_tvhb_f_N2_X conv_tvhb_f_N2_G conv_tvhb_f_N2_lam ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 4, conv_tvhb_f_N2_B ⟨2, by omega⟩ r * conv_tvhb_f_N2_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_four, convexGramMatQ, interpMatQ, conv_tvhb_f_N2_X, conv_tvhb_f_N2_G, conv_tvhb_f_N2_lam, conv_tvhb_f_N2_B]

private lemma conv_tvhb_f_N2_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 4),
      |convexGramMatQ 2 0 (1589784 / 25685437) conv_tvhb_f_N2_X conv_tvhb_f_N2_G conv_tvhb_f_N2_lam ⟨3, by omega⟩ j -
        ∑ r : Fin 4, conv_tvhb_f_N2_B ⟨3, by omega⟩ r * conv_tvhb_f_N2_B j r|) ≤
    convexGramMatQ 2 0 (1589784 / 25685437) conv_tvhb_f_N2_X conv_tvhb_f_N2_G conv_tvhb_f_N2_lam ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 4, conv_tvhb_f_N2_B ⟨3, by omega⟩ r * conv_tvhb_f_N2_B ⟨3, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_four, convexGramMatQ, interpMatQ, conv_tvhb_f_N2_X, conv_tvhb_f_N2_G, conv_tvhb_f_N2_lam, conv_tvhb_f_N2_B]

/-- **Smooth Convex `TV-HB` `N = 2` (`-6.14%` vs `OBS-F`)** on ANY real inner product space `E` and ANY `L > 0`. -/
theorem conv_tvhb_f_N2_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 3 → E) (x_star : E)
    (hg_star : g x_star = 0)
    (h_interp : ∀ y ∈ Set.range x ∪ {x_star}, ∀ z ∈ Set.range x ∪ {x_star},
      SmoothHypoconvexInterp ((0 : ℝ) * L) L f g y z)
    (h_hb : IsTVHeavyBall L (fun i : Fin 2 => match i.val with | 0 => ((10946 / 6765) : ℝ) | _ => ((9936 / 5561) : ℝ)) (fun i : Fin 1 => match i.val with  | _ => ((526 / 6333) : ℝ)) g x) :
    f (x ⟨2, by omega⟩) - f x_star ≤ ((1589784 / 25685437) : ℝ) * L * ‖x 0 - x_star‖ ^ 2 := by
  let pts : Fin 4 → E := fun i => if h : i.val < 3 then x ⟨i.val, h⟩ else x_star
  let u : Fin 4 → E := fun a =>
    if h : a.val = 0 then x 0 - x_star else (1 / L) • g (x ⟨a.val - 1, by omega⟩)
  have hx0 : pts (0 : Fin 4) - x_star = ∑ a : Fin 4, (conv_tvhb_f_N2_X (0 : Fin 4) a : ℝ) • u a := by
    rw [Fin.sum_univ_four]; norm_num [conv_tvhb_f_N2_X]; simp [pts, u]
  have hx1 : pts (1 : Fin 4) - x_star = ∑ a : Fin 4, (conv_tvhb_f_N2_X (1 : Fin 4) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : pts (1 : Fin 4) - x_star = u (0 : Fin 4) - ((10946 / 6765) : ℝ) • u (1 : Fin 4) := by
      have hdiv : ((10946 / 6765) : ℝ) / L = ((10946 / 6765) : ℝ) * (1 / L) := by ring
      have hp1 : pts (1 : Fin _) = x 1 := by simp [pts]
      have hu0 : u (0 : Fin _) = x 0 - x_star := by simp [u]
      have hu1 : u (1 : Fin _) = (1 / L) • g (x 0) := by simp [u]
      rw [hp1, hu0, hu1, h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_four]
    norm_num [conv_tvhb_f_N2_X]
    module
  have hx2 : pts (2 : Fin 4) - x_star = ∑ a : Fin 4, (conv_tvhb_f_N2_X (2 : Fin 4) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (2 : Fin 4) - x_star =
        (1 + ((526 / 6333) : ℝ)) • (pts (1 : Fin 4) - x_star) -
        ((526 / 6333) : ℝ) • (pts (0 : Fin 4) - x_star) -
        ((9936 / 5561) : ℝ) • u (2 : Fin 4) := by
      have hdiv : ((9936 / 5561) : ℝ) / L = ((9936 / 5561) : ℝ) * (1 / L) := by ring
      have hpk : pts (2 : Fin _) = x 2 := by simp [pts]
      have hpk1 : pts (1 : Fin _) = x 1 := by simp [pts]
      have hpk2 : pts (0 : Fin _) = x 0 := by simp [pts]
      have huk : u (2 : Fin _) = (1 / L) • g (x 1) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_four]
    norm_num [conv_tvhb_f_N2_X]
    module
  have hx3 : pts (3 : Fin 4) - x_star = ∑ a : Fin 4, (conv_tvhb_f_N2_X (3 : Fin 4) a : ℝ) • u a := by
    rw [Fin.sum_univ_four]; norm_num [conv_tvhb_f_N2_X]; simp [pts]
  have hX : ∀ i : Fin 4, pts i - pts (Fin.last 3) = ∑ a : Fin 4, (conv_tvhb_f_N2_X i a : ℝ) • u a := by
    have hlast : pts (Fin.last 3) = x_star := by simp [pts, Fin.last]
    rw [hlast]
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
  have hG : ∀ i : Fin 4, (1 / L) • g (pts i) = ∑ a : Fin 4, (conv_tvhb_f_N2_G i a : ℝ) • u a := by
    intro i
    by_cases hi : i.val < 3
    · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · simp [conv_tvhb_f_N2_G, pts, u, hi]
      · intro b _ hb
        have hne : b.val ≠ i.val + 1 := fun h => hb (Fin.ext h)
        simp [conv_tvhb_f_N2_G, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hpt : pts i = x_star := by simp [pts, hi]
      rw [hpt, hg_star, smul_zero]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [conv_tvhb_f_N2_G, hi]
  have hsdd : ∀ i : Fin 4,
      (∑ j ∈ Finset.univ.erase i,
        |convexGramMatQ 2 0 (1589784 / 25685437) conv_tvhb_f_N2_X conv_tvhb_f_N2_G conv_tvhb_f_N2_lam i j -
          ∑ r : Fin 4, conv_tvhb_f_N2_B i r * conv_tvhb_f_N2_B j r|) ≤
      convexGramMatQ 2 0 (1589784 / 25685437) conv_tvhb_f_N2_X conv_tvhb_f_N2_G conv_tvhb_f_N2_lam i i -
        ∑ r : Fin 4, conv_tvhb_f_N2_B i r * conv_tvhb_f_N2_B i r := by
    intro i; fin_cases i
    · exact conv_tvhb_f_N2_sdd_0
    · exact conv_tvhb_f_N2_sdd_1
    · exact conv_tvhb_f_N2_sdd_2
    · exact conv_tvhb_f_N2_sdd_3
  have hlam : ∀ e ∈ conv_tvhb_f_N2_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [conv_tvhb_f_N2_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hf_res : ∀ k : Fin 3, convexFResQ 2 conv_tvhb_f_N2_lam k = 0 := by
    intro k; fin_cases k <;> norm_num [convexFResQ, conv_tvhb_f_N2_lam]
  have hmem : ∀ i : Fin 4, pts i ∈ Set.range x ∪ {x_star} := by
    intro i; by_cases hi : i.val < 3
    · left; exact ⟨⟨i.val, hi⟩, by simp [pts, hi]⟩
    · right; simp [pts, hi]
  have hres := finite_n_convex_f_from_x 0 (1589784 / 25685437) (by norm_num)
    conv_tvhb_f_N2_X conv_tvhb_f_N2_G conv_tvhb_f_N2_lam conv_tvhb_f_N2_B hlam hf_res hsdd hL f g pts u
    (fun i j => by simpa using h_interp (pts i) (hmem i) (pts j) (hmem j))
    hX hG
  simpa [pts, Fin.last] using hres

/-! ### Smooth Convex `TV-HB` `N = 3` (`-10.72%` vs `OBS-F`) -/

def conv_tvhb_f_N3_X : Fin 5 → Fin 5 → ℚ :=
  fun a b => match a.val, b.val with
      | 0, 0 => 1
      | 1, 0 => 1 | 1, 1 => (-5319 / 3362)
      | 2, 0 => 1 | 2, 1 => (-53025111 / 31273324) | 2, 2 => (-16258 / 8025)
      | 3, 0 => 1 | 3, 1 => (-514855674063 / 300255183724) | 3, 2 => (-7299842 / 3081921) | 3, 3 => (-1515 / 779)
      | _, _ => 0

def conv_tvhb_f_N3_G : Fin 5 → Fin 5 → ℚ :=
  fun i a => if i.val < 4 ∧ a.val = i.val + 1 then 1 else 0

def conv_tvhb_f_N3_lam : List (Fin 5 × Fin 5 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (120248054058505457032 / 760954540374704295333)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (2115429493522285863512262611 / 5184503514390239567382391614)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (220114 / 9644769)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (1512823590287561514778761575 / 2091559995962523613925226434)),
    (⟨2, by omega⟩, ⟨4, by omega⟩, (1 / 6267650)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (308 / 8672269)),
    (⟨3, by omega⟩, ⟨2, by omega⟩, (221 / 6349118)),
    (⟨3, by omega⟩, ⟨4, by omega⟩, (1 / 4532153)),
    (⟨4, by omega⟩, ⟨0, by omega⟩, (1229698 / 9097753)),
    (⟨4, by omega⟩, ⟨1, by omega⟩, (1703335 / 6813158)),
    (⟨4, by omega⟩, ⟨2, by omega⟩, (4315628023085425258227538523358 / 12765966259487663326388294296825)),
    (⟨4, by omega⟩, ⟨3, by omega⟩, (2319748 / 8381459))
  ]

def conv_tvhb_f_N3_B : Fin 5 → Fin 5 → ℚ :=
  fun a b => match a.val, b.val with
      | 0, 0 => (1954 / 9985)
      | 1, 0 => (-3085 / 8933) | 1, 1 => (1 / 2075)
      | 2, 0 => (-4511 / 7062) | 2, 1 => (3 / 3565) | 2, 2 => (4 / 6979)
      | 3, 0 => (-8209 / 9504) | 3, 1 => (7 / 4267) | 3, 2 => (3 / 3197) | 3, 3 => (7 / 8881)
      | 4, 0 => (-6177 / 8735) | 4, 1 => (10 / 9851) | 4, 2 => (5 / 6416) | 4, 3 => (1 / 1805) | 4, 4 => (1 / 2305)
      | _, _ => 0

private lemma conv_tvhb_f_N3_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 5),
      |convexGramMatQ 3 0 (1878847 / 49061195) conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam ⟨0, by omega⟩ j -
        ∑ r : Fin 5, conv_tvhb_f_N3_B ⟨0, by omega⟩ r * conv_tvhb_f_N3_B j r|) ≤
    convexGramMatQ 3 0 (1878847 / 49061195) conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 5, conv_tvhb_f_N3_B ⟨0, by omega⟩ r * conv_tvhb_f_N3_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, convexGramMatQ, interpMatQ, conv_tvhb_f_N3_X, conv_tvhb_f_N3_G, conv_tvhb_f_N3_lam, conv_tvhb_f_N3_B]

private lemma conv_tvhb_f_N3_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 5),
      |convexGramMatQ 3 0 (1878847 / 49061195) conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam ⟨1, by omega⟩ j -
        ∑ r : Fin 5, conv_tvhb_f_N3_B ⟨1, by omega⟩ r * conv_tvhb_f_N3_B j r|) ≤
    convexGramMatQ 3 0 (1878847 / 49061195) conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 5, conv_tvhb_f_N3_B ⟨1, by omega⟩ r * conv_tvhb_f_N3_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, convexGramMatQ, interpMatQ, conv_tvhb_f_N3_X, conv_tvhb_f_N3_G, conv_tvhb_f_N3_lam, conv_tvhb_f_N3_B]

private lemma conv_tvhb_f_N3_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 5),
      |convexGramMatQ 3 0 (1878847 / 49061195) conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam ⟨2, by omega⟩ j -
        ∑ r : Fin 5, conv_tvhb_f_N3_B ⟨2, by omega⟩ r * conv_tvhb_f_N3_B j r|) ≤
    convexGramMatQ 3 0 (1878847 / 49061195) conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 5, conv_tvhb_f_N3_B ⟨2, by omega⟩ r * conv_tvhb_f_N3_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, convexGramMatQ, interpMatQ, conv_tvhb_f_N3_X, conv_tvhb_f_N3_G, conv_tvhb_f_N3_lam, conv_tvhb_f_N3_B]

private lemma conv_tvhb_f_N3_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 5),
      |convexGramMatQ 3 0 (1878847 / 49061195) conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam ⟨3, by omega⟩ j -
        ∑ r : Fin 5, conv_tvhb_f_N3_B ⟨3, by omega⟩ r * conv_tvhb_f_N3_B j r|) ≤
    convexGramMatQ 3 0 (1878847 / 49061195) conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 5, conv_tvhb_f_N3_B ⟨3, by omega⟩ r * conv_tvhb_f_N3_B ⟨3, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, convexGramMatQ, interpMatQ, conv_tvhb_f_N3_X, conv_tvhb_f_N3_G, conv_tvhb_f_N3_lam, conv_tvhb_f_N3_B]

private lemma conv_tvhb_f_N3_sdd_4 :
    (∑ j ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 5),
      |convexGramMatQ 3 0 (1878847 / 49061195) conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam ⟨4, by omega⟩ j -
        ∑ r : Fin 5, conv_tvhb_f_N3_B ⟨4, by omega⟩ r * conv_tvhb_f_N3_B j r|) ≤
    convexGramMatQ 3 0 (1878847 / 49061195) conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam ⟨4, by omega⟩ ⟨4, by omega⟩ -
      ∑ r : Fin 5, conv_tvhb_f_N3_B ⟨4, by omega⟩ r * conv_tvhb_f_N3_B ⟨4, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, convexGramMatQ, interpMatQ, conv_tvhb_f_N3_X, conv_tvhb_f_N3_G, conv_tvhb_f_N3_lam, conv_tvhb_f_N3_B]

/-- **Smooth Convex `TV-HB` `N = 3` (`-10.72%` vs `OBS-F`)** on ANY real inner product space `E` and ANY `L > 0`. -/
theorem conv_tvhb_f_N3_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 4 → E) (x_star : E)
    (hg_star : g x_star = 0)
    (h_interp : ∀ y ∈ Set.range x ∪ {x_star}, ∀ z ∈ Set.range x ∪ {x_star},
      SmoothHypoconvexInterp ((0 : ℝ) * L) L f g y z)
    (h_hb : IsTVHeavyBall L (fun i : Fin 3 => match i.val with | 0 => ((5319 / 3362) : ℝ) | 1 => ((16258 / 8025) : ℝ) | _ => ((1515 / 779) : ℝ)) (fun i : Fin 2 => match i.val with | 0 => ((667 / 9302) : ℝ) | _ => ((1624 / 9601) : ℝ)) g x) :
    f (x ⟨3, by omega⟩) - f x_star ≤ ((1878847 / 49061195) : ℝ) * L * ‖x 0 - x_star‖ ^ 2 := by
  let pts : Fin 5 → E := fun i => if h : i.val < 4 then x ⟨i.val, h⟩ else x_star
  let u : Fin 5 → E := fun a =>
    if h : a.val = 0 then x 0 - x_star else (1 / L) • g (x ⟨a.val - 1, by omega⟩)
  have hx0 : pts (0 : Fin 5) - x_star = ∑ a : Fin 5, (conv_tvhb_f_N3_X (0 : Fin 5) a : ℝ) • u a := by
    rw [Fin.sum_univ_five]; norm_num [conv_tvhb_f_N3_X]; simp [pts, u]
  have hx1 : pts (1 : Fin 5) - x_star = ∑ a : Fin 5, (conv_tvhb_f_N3_X (1 : Fin 5) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : pts (1 : Fin 5) - x_star = u (0 : Fin 5) - ((5319 / 3362) : ℝ) • u (1 : Fin 5) := by
      have hdiv : ((5319 / 3362) : ℝ) / L = ((5319 / 3362) : ℝ) * (1 / L) := by ring
      have hp1 : pts (1 : Fin _) = x 1 := by simp [pts]
      have hu0 : u (0 : Fin _) = x 0 - x_star := by simp [u]
      have hu1 : u (1 : Fin _) = (1 / L) • g (x 0) := by simp [u]
      rw [hp1, hu0, hu1, h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_five]
    norm_num [conv_tvhb_f_N3_X]
    module
  have hx2 : pts (2 : Fin 5) - x_star = ∑ a : Fin 5, (conv_tvhb_f_N3_X (2 : Fin 5) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (2 : Fin 5) - x_star =
        (1 + ((667 / 9302) : ℝ)) • (pts (1 : Fin 5) - x_star) -
        ((667 / 9302) : ℝ) • (pts (0 : Fin 5) - x_star) -
        ((16258 / 8025) : ℝ) • u (2 : Fin 5) := by
      have hdiv : ((16258 / 8025) : ℝ) / L = ((16258 / 8025) : ℝ) * (1 / L) := by ring
      have hpk : pts (2 : Fin _) = x 2 := by simp [pts]
      have hpk1 : pts (1 : Fin _) = x 1 := by simp [pts]
      have hpk2 : pts (0 : Fin _) = x 0 := by simp [pts]
      have huk : u (2 : Fin _) = (1 / L) • g (x 1) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_five]
    norm_num [conv_tvhb_f_N3_X]
    module
  have hx3 : pts (3 : Fin 5) - x_star = ∑ a : Fin 5, (conv_tvhb_f_N3_X (3 : Fin 5) a : ℝ) • u a := by
    have hk := h_hb.2 2 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (3 : Fin 5) - x_star =
        (1 + ((1624 / 9601) : ℝ)) • (pts (2 : Fin 5) - x_star) -
        ((1624 / 9601) : ℝ) • (pts (1 : Fin 5) - x_star) -
        ((1515 / 779) : ℝ) • u (3 : Fin 5) := by
      have hdiv : ((1515 / 779) : ℝ) / L = ((1515 / 779) : ℝ) * (1 / L) := by ring
      have hpk : pts (3 : Fin _) = x 3 := by simp [pts]
      have hpk1 : pts (2 : Fin _) = x 2 := by simp [pts]
      have hpk2 : pts (1 : Fin _) = x 1 := by simp [pts]
      have huk : u (3 : Fin _) = (1 / L) • g (x 2) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx2, hx1]; simp_rw [Fin.sum_univ_five]
    norm_num [conv_tvhb_f_N3_X]
    module
  have hx4 : pts (4 : Fin 5) - x_star = ∑ a : Fin 5, (conv_tvhb_f_N3_X (4 : Fin 5) a : ℝ) • u a := by
    rw [Fin.sum_univ_five]; norm_num [conv_tvhb_f_N3_X]; simp [pts]
  have hX : ∀ i : Fin 5, pts i - pts (Fin.last 4) = ∑ a : Fin 5, (conv_tvhb_f_N3_X i a : ℝ) • u a := by
    have hlast : pts (Fin.last 4) = x_star := by simp [pts, Fin.last]
    rw [hlast]
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
  have hG : ∀ i : Fin 5, (1 / L) • g (pts i) = ∑ a : Fin 5, (conv_tvhb_f_N3_G i a : ℝ) • u a := by
    intro i
    by_cases hi : i.val < 4
    · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · simp [conv_tvhb_f_N3_G, pts, u, hi]
      · intro b _ hb
        have hne : b.val ≠ i.val + 1 := fun h => hb (Fin.ext h)
        simp [conv_tvhb_f_N3_G, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hpt : pts i = x_star := by simp [pts, hi]
      rw [hpt, hg_star, smul_zero]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [conv_tvhb_f_N3_G, hi]
  have hsdd : ∀ i : Fin 5,
      (∑ j ∈ Finset.univ.erase i,
        |convexGramMatQ 3 0 (1878847 / 49061195) conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam i j -
          ∑ r : Fin 5, conv_tvhb_f_N3_B i r * conv_tvhb_f_N3_B j r|) ≤
      convexGramMatQ 3 0 (1878847 / 49061195) conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam i i -
        ∑ r : Fin 5, conv_tvhb_f_N3_B i r * conv_tvhb_f_N3_B i r := by
    intro i; fin_cases i
    · exact conv_tvhb_f_N3_sdd_0
    · exact conv_tvhb_f_N3_sdd_1
    · exact conv_tvhb_f_N3_sdd_2
    · exact conv_tvhb_f_N3_sdd_3
    · exact conv_tvhb_f_N3_sdd_4
  have hlam : ∀ e ∈ conv_tvhb_f_N3_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [conv_tvhb_f_N3_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hf_res : ∀ k : Fin 4, convexFResQ 3 conv_tvhb_f_N3_lam k = 0 := by
    intro k; fin_cases k <;> norm_num [convexFResQ, conv_tvhb_f_N3_lam]
  have hmem : ∀ i : Fin 5, pts i ∈ Set.range x ∪ {x_star} := by
    intro i; by_cases hi : i.val < 4
    · left; exact ⟨⟨i.val, hi⟩, by simp [pts, hi]⟩
    · right; simp [pts, hi]
  have hres := finite_n_convex_f_from_x 0 (1878847 / 49061195) (by norm_num)
    conv_tvhb_f_N3_X conv_tvhb_f_N3_G conv_tvhb_f_N3_lam conv_tvhb_f_N3_B hlam hf_res hsdd hL f g pts u
    (fun i j => by simpa using h_interp (pts i) (hmem i) (pts j) (hmem j))
    hX hG
  simpa [pts, Fin.last] using hres

/-! ### Smooth Convex `TV-HB` `N = 4` (`-14.77%` vs `OBS-F`) -/

def conv_tvhb_f_N4_X : Fin 6 → Fin 6 → ℚ :=
  fun a b => match a.val, b.val with
      | 0, 0 => 1
      | 1, 0 => 1 | 1, 1 => (-13227 / 8332)
      | 2, 0 => 1 | 2, 1 => (-47648063 / 27378952) | 2, 2 => (-16233 / 8354)
      | 3, 0 => 1 | 3, 1 => (-484796308221 / 272831256680) | 3, 2 => (-200493783 / 83247610) | 3, 3 => (-18608 / 8465)
      | 4, 0 => 1 | 4, 1 => (-1577513145357521 / 883700440386520) | 4, 2 => (-677557482063 / 269639008790) | 4, 3 => (-73799328 / 27418135) | 4, 4 => (-6899 / 3592)
      | _, _ => 0

def conv_tvhb_f_N4_G : Fin 6 → Fin 6 → ℚ :=
  fun i a => if i.val < 5 ∧ a.val = i.val + 1 then 1 else 0

def conv_tvhb_f_N4_lam : List (Fin 6 × Fin 6 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (4515580682863254904647191 / 41846759820623758039830945)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (62489887011203011044079034443052 / 228859971305751153343593478035945)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (3 / 40793557)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (2424854478906715801837404964303373 / 4811045803974050169855119925326580)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (18639 / 1548887)),
    (⟨3, by omega⟩, ⟨4, by omega⟩, (7986114255421271320783 / 10256867784162711010530)),
    (⟨4, by omega⟩, ⟨0, by omega⟩, (271 / 95743494)),
    (⟨4, by omega⟩, ⟨3, by omega⟩, (443 / 58955831)),
    (⟨5, by omega⟩, ⟨0, by omega⟩, (315671 / 3292670)),
    (⟨5, by omega⟩, ⟨1, by omega⟩, (13547347 / 82035015)),
    (⟨5, by omega⟩, ⟨2, by omega⟩, (11651109 / 50444324)),
    (⟨5, by omega⟩, ⟨3, by omega⟩, (312246048198371674469828447 / 1089409533014784623892445356)),
    (⟨5, by omega⟩, ⟨4, by omega⟩, (4425343 / 19988095))
  ]

def conv_tvhb_f_N4_B : Fin 6 → Fin 6 → ℚ :=
  fun a b => match a.val, b.val with
      | 0, 0 => (117873 / 723169)
      | 1, 0 => (-191256 / 650329) | 1, 1 => (2879 / 527574)
      | 2, 0 => (-506250 / 999343) | 2, 1 => (-110415 / 862547) | 2, 2 => (3496 / 584787)
      | 3, 0 => (-407554 / 575221) | 3, 1 => (18359 / 408377) | 3, 2 => (-363 / 758795) | 3, 3 => (2 / 3817)
      | 4, 0 => (-398749 / 453522) | 4, 1 => (-9279 / 70054) | 4, 2 => (2739 / 406088) | 4, 3 => (129 / 979837) | 4, 4 => (60 / 746969)
      | 5, 0 => (-67164 / 98893) | 5, 1 => (108095 / 549436) | 5, 2 => (-1759 / 253639) | 5, 3 => (413 / 688026) | 5, 4 => (2 / 719001) | 5, 5 => (7 / 39412)
      | _, _ => 0

private lemma conv_tvhb_f_N4_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 6),
      |convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam ⟨0, by omega⟩ j -
        ∑ r : Fin 6, conv_tvhb_f_N4_B ⟨0, by omega⟩ r * conv_tvhb_f_N4_B j r|) ≤
    convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 6, conv_tvhb_f_N4_B ⟨0, by omega⟩ r * conv_tvhb_f_N4_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, convexGramMatQ, interpMatQ, conv_tvhb_f_N4_X, conv_tvhb_f_N4_G, conv_tvhb_f_N4_lam, conv_tvhb_f_N4_B]

private lemma conv_tvhb_f_N4_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 6),
      |convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam ⟨1, by omega⟩ j -
        ∑ r : Fin 6, conv_tvhb_f_N4_B ⟨1, by omega⟩ r * conv_tvhb_f_N4_B j r|) ≤
    convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 6, conv_tvhb_f_N4_B ⟨1, by omega⟩ r * conv_tvhb_f_N4_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, convexGramMatQ, interpMatQ, conv_tvhb_f_N4_X, conv_tvhb_f_N4_G, conv_tvhb_f_N4_lam, conv_tvhb_f_N4_B]

private lemma conv_tvhb_f_N4_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 6),
      |convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam ⟨2, by omega⟩ j -
        ∑ r : Fin 6, conv_tvhb_f_N4_B ⟨2, by omega⟩ r * conv_tvhb_f_N4_B j r|) ≤
    convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 6, conv_tvhb_f_N4_B ⟨2, by omega⟩ r * conv_tvhb_f_N4_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, convexGramMatQ, interpMatQ, conv_tvhb_f_N4_X, conv_tvhb_f_N4_G, conv_tvhb_f_N4_lam, conv_tvhb_f_N4_B]

private lemma conv_tvhb_f_N4_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 6),
      |convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam ⟨3, by omega⟩ j -
        ∑ r : Fin 6, conv_tvhb_f_N4_B ⟨3, by omega⟩ r * conv_tvhb_f_N4_B j r|) ≤
    convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 6, conv_tvhb_f_N4_B ⟨3, by omega⟩ r * conv_tvhb_f_N4_B ⟨3, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, convexGramMatQ, interpMatQ, conv_tvhb_f_N4_X, conv_tvhb_f_N4_G, conv_tvhb_f_N4_lam, conv_tvhb_f_N4_B]

private lemma conv_tvhb_f_N4_sdd_4 :
    (∑ j ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 6),
      |convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam ⟨4, by omega⟩ j -
        ∑ r : Fin 6, conv_tvhb_f_N4_B ⟨4, by omega⟩ r * conv_tvhb_f_N4_B j r|) ≤
    convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam ⟨4, by omega⟩ ⟨4, by omega⟩ -
      ∑ r : Fin 6, conv_tvhb_f_N4_B ⟨4, by omega⟩ r * conv_tvhb_f_N4_B ⟨4, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, convexGramMatQ, interpMatQ, conv_tvhb_f_N4_X, conv_tvhb_f_N4_G, conv_tvhb_f_N4_lam, conv_tvhb_f_N4_B]

private lemma conv_tvhb_f_N4_sdd_5 :
    (∑ j ∈ Finset.univ.erase (⟨5, by omega⟩ : Fin 6),
      |convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam ⟨5, by omega⟩ j -
        ∑ r : Fin 6, conv_tvhb_f_N4_B ⟨5, by omega⟩ r * conv_tvhb_f_N4_B j r|) ≤
    convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam ⟨5, by omega⟩ ⟨5, by omega⟩ -
      ∑ r : Fin 6, conv_tvhb_f_N4_B ⟨5, by omega⟩ r * conv_tvhb_f_N4_B ⟨5, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, convexGramMatQ, interpMatQ, conv_tvhb_f_N4_X, conv_tvhb_f_N4_G, conv_tvhb_f_N4_lam, conv_tvhb_f_N4_B]

/-- **Smooth Convex `TV-HB` `N = 4` (`-14.77%` vs `OBS-F`)** on ANY real inner product space `E` and ANY `L > 0`. -/
theorem conv_tvhb_f_N4_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 5 → E) (x_star : E)
    (hg_star : g x_star = 0)
    (h_interp : ∀ y ∈ Set.range x ∪ {x_star}, ∀ z ∈ Set.range x ∪ {x_star},
      SmoothHypoconvexInterp ((0 : ℝ) * L) L f g y z)
    (h_hb : IsTVHeavyBall L (fun i : Fin 4 => match i.val with | 0 => ((13227 / 8332) : ℝ) | 1 => ((16233 / 8354) : ℝ) | 2 => ((18608 / 8465) : ℝ) | _ => ((6899 / 3592) : ℝ)) (fun i : Fin 3 => match i.val with | 0 => ((949 / 9858) : ℝ) | 1 => ((2386 / 9965) : ℝ) | _ => ((727 / 3239) : ℝ)) g x) :
    f (x ⟨4, by omega⟩) - f x_star ≤ ((10067363 / 378936665) : ℝ) * L * ‖x 0 - x_star‖ ^ 2 := by
  let pts : Fin 6 → E := fun i => if h : i.val < 5 then x ⟨i.val, h⟩ else x_star
  let u : Fin 6 → E := fun a =>
    if h : a.val = 0 then x 0 - x_star else (1 / L) • g (x ⟨a.val - 1, by omega⟩)
  have hx0 : pts (0 : Fin 6) - x_star = ∑ a : Fin 6, (conv_tvhb_f_N4_X (0 : Fin 6) a : ℝ) • u a := by
    rw [Fin.sum_univ_six]; norm_num [conv_tvhb_f_N4_X]; simp [pts, u]
  have hx1 : pts (1 : Fin 6) - x_star = ∑ a : Fin 6, (conv_tvhb_f_N4_X (1 : Fin 6) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : pts (1 : Fin 6) - x_star = u (0 : Fin 6) - ((13227 / 8332) : ℝ) • u (1 : Fin 6) := by
      have hdiv : ((13227 / 8332) : ℝ) / L = ((13227 / 8332) : ℝ) * (1 / L) := by ring
      have hp1 : pts (1 : Fin _) = x 1 := by simp [pts]
      have hu0 : u (0 : Fin _) = x 0 - x_star := by simp [u]
      have hu1 : u (1 : Fin _) = (1 / L) • g (x 0) := by simp [u]
      rw [hp1, hu0, hu1, h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_six]
    norm_num [conv_tvhb_f_N4_X]
    module
  have hx2 : pts (2 : Fin 6) - x_star = ∑ a : Fin 6, (conv_tvhb_f_N4_X (2 : Fin 6) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (2 : Fin 6) - x_star =
        (1 + ((949 / 9858) : ℝ)) • (pts (1 : Fin 6) - x_star) -
        ((949 / 9858) : ℝ) • (pts (0 : Fin 6) - x_star) -
        ((16233 / 8354) : ℝ) • u (2 : Fin 6) := by
      have hdiv : ((16233 / 8354) : ℝ) / L = ((16233 / 8354) : ℝ) * (1 / L) := by ring
      have hpk : pts (2 : Fin _) = x 2 := by simp [pts]
      have hpk1 : pts (1 : Fin _) = x 1 := by simp [pts]
      have hpk2 : pts (0 : Fin _) = x 0 := by simp [pts]
      have huk : u (2 : Fin _) = (1 / L) • g (x 1) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_six]
    norm_num [conv_tvhb_f_N4_X]
    module
  have hx3 : pts (3 : Fin 6) - x_star = ∑ a : Fin 6, (conv_tvhb_f_N4_X (3 : Fin 6) a : ℝ) • u a := by
    have hk := h_hb.2 2 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (3 : Fin 6) - x_star =
        (1 + ((2386 / 9965) : ℝ)) • (pts (2 : Fin 6) - x_star) -
        ((2386 / 9965) : ℝ) • (pts (1 : Fin 6) - x_star) -
        ((18608 / 8465) : ℝ) • u (3 : Fin 6) := by
      have hdiv : ((18608 / 8465) : ℝ) / L = ((18608 / 8465) : ℝ) * (1 / L) := by ring
      have hpk : pts (3 : Fin _) = x 3 := by simp [pts]
      have hpk1 : pts (2 : Fin _) = x 2 := by simp [pts]
      have hpk2 : pts (1 : Fin _) = x 1 := by simp [pts]
      have huk : u (3 : Fin _) = (1 / L) • g (x 2) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx2, hx1]; simp_rw [Fin.sum_univ_six]
    norm_num [conv_tvhb_f_N4_X]
    module
  have hx4 : pts (4 : Fin 6) - x_star = ∑ a : Fin 6, (conv_tvhb_f_N4_X (4 : Fin 6) a : ℝ) • u a := by
    have hk := h_hb.2 3 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (4 : Fin 6) - x_star =
        (1 + ((727 / 3239) : ℝ)) • (pts (3 : Fin 6) - x_star) -
        ((727 / 3239) : ℝ) • (pts (2 : Fin 6) - x_star) -
        ((6899 / 3592) : ℝ) • u (4 : Fin 6) := by
      have hdiv : ((6899 / 3592) : ℝ) / L = ((6899 / 3592) : ℝ) * (1 / L) := by ring
      have hpk : pts (4 : Fin _) = x 4 := by simp [pts]
      have hpk1 : pts (3 : Fin _) = x 3 := by simp [pts]
      have hpk2 : pts (2 : Fin _) = x 2 := by simp [pts]
      have huk : u (4 : Fin _) = (1 / L) • g (x 3) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx3, hx2]; simp_rw [Fin.sum_univ_six]
    norm_num [conv_tvhb_f_N4_X]
    module
  have hx5 : pts (5 : Fin 6) - x_star = ∑ a : Fin 6, (conv_tvhb_f_N4_X (5 : Fin 6) a : ℝ) • u a := by
    rw [Fin.sum_univ_six]; norm_num [conv_tvhb_f_N4_X]; simp [pts]
  have hX : ∀ i : Fin 6, pts i - pts (Fin.last 5) = ∑ a : Fin 6, (conv_tvhb_f_N4_X i a : ℝ) • u a := by
    have hlast : pts (Fin.last 5) = x_star := by simp [pts, Fin.last]
    rw [hlast]
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
    · exact hx5
  have hG : ∀ i : Fin 6, (1 / L) • g (pts i) = ∑ a : Fin 6, (conv_tvhb_f_N4_G i a : ℝ) • u a := by
    intro i
    by_cases hi : i.val < 5
    · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · simp [conv_tvhb_f_N4_G, pts, u, hi]
      · intro b _ hb
        have hne : b.val ≠ i.val + 1 := fun h => hb (Fin.ext h)
        simp [conv_tvhb_f_N4_G, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hpt : pts i = x_star := by simp [pts, hi]
      rw [hpt, hg_star, smul_zero]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [conv_tvhb_f_N4_G, hi]
  have hsdd : ∀ i : Fin 6,
      (∑ j ∈ Finset.univ.erase i,
        |convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam i j -
          ∑ r : Fin 6, conv_tvhb_f_N4_B i r * conv_tvhb_f_N4_B j r|) ≤
      convexGramMatQ 4 0 (10067363 / 378936665) conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam i i -
        ∑ r : Fin 6, conv_tvhb_f_N4_B i r * conv_tvhb_f_N4_B i r := by
    intro i; fin_cases i
    · exact conv_tvhb_f_N4_sdd_0
    · exact conv_tvhb_f_N4_sdd_1
    · exact conv_tvhb_f_N4_sdd_2
    · exact conv_tvhb_f_N4_sdd_3
    · exact conv_tvhb_f_N4_sdd_4
    · exact conv_tvhb_f_N4_sdd_5
  have hlam : ∀ e ∈ conv_tvhb_f_N4_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [conv_tvhb_f_N4_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hf_res : ∀ k : Fin 5, convexFResQ 4 conv_tvhb_f_N4_lam k = 0 := by
    intro k; fin_cases k <;> norm_num [convexFResQ, conv_tvhb_f_N4_lam]
  have hmem : ∀ i : Fin 6, pts i ∈ Set.range x ∪ {x_star} := by
    intro i; by_cases hi : i.val < 5
    · left; exact ⟨⟨i.val, hi⟩, by simp [pts, hi]⟩
    · right; simp [pts, hi]
  have hres := finite_n_convex_f_from_x 0 (10067363 / 378936665) (by norm_num)
    conv_tvhb_f_N4_X conv_tvhb_f_N4_G conv_tvhb_f_N4_lam conv_tvhb_f_N4_B hlam hf_res hsdd hL f g pts u
    (fun i j => by simpa using h_interp (pts i) (hmem i) (pts j) (hmem j))
    hX hG
  simpa [pts, Fin.last] using hres

/-! ### Smooth Convex `TV-HB` `N = 8` (`-24.99%` vs `OBS-F`) -/

def conv_tvhb_f_N8_X : Fin 10 → Fin 10 → ℚ :=
  fun a b => match a.val, b.val with
      | 0, 0 => 1
      | 1, 0 => 1 | 1, 1 => (-9185 / 5812)
      | 2, 0 => 1 | 2, 1 => (-16277657 / 9572364) | 2, 2 => (-15376 / 7995)
      | 3, 0 => 1 | 3, 1 => (-59840148247 / 34757253684) | 3, 2 => (-65670896 / 29029845) | 3, 3 => (-5199 / 2468)
      | 4, 0 => 1 | 4, 1 => (-133663092958549 / 77404403954268) | 4, 2 => (-151585172432 / 64649464815) | 4, 3 => (-57589323 / 21984944) | 4, 4 => (-14669 / 6675)
      | 5, 0 => 1 | 5, 1 => (-2022740861466949 / 1170172459779228) | 5, 2 => (-25512088717552 / 10750825707765) | 5, 3 => (-5109987921 / 1827983432) | 5, 4 => (-33415982 / 11322135) | 5, 5 => (-22670 / 9787)
      | 6, 0 => 1 | 6, 1 => (-101044626741698123501 / 58425540744317074812) | 6, 2 => (-1281323300762254448 / 536777976762998685) | 6, 3 => (-43848885222397 / 15211564129388) | 6, 4 => (-1658447567296 / 498796657425) | 6, 5 => (-298722590 / 86233257) | 6, 6 => (-23504 / 9701)
      | 7, 0 => 1 | 7, 1 => (-28737275836318920548731 / 16612328751634154938212) | 7, 2 => (-365340760350384367888 / 152623871392945959435) | 7, 3 => (-151763364215522865 / 51901856809471856) | 7, 4 => (-496734350886487 / 141824516261175) | 7, 5 => (-98315210660 / 24518989407) | 7, 6 => (-29579784 / 8274953) | 7, 7 => (-13707 / 5855)
      | 8, 0 => 1 | 8, 1 => (-282187172763107713265067449 / 163116456012295767338303628) | 8, 2 => (-3589613804083149953765552 / 1498613793207336375692265) | 8, 3 => (-498364830504648423109 / 169874777337401384688) | 8, 4 => (-197406108462399169 / 55702997006739093) | 8, 5 => (-996020394180980 / 240751956987333) | 8, 6 => (-104096219240 / 27083921169) | 8, 7 => (-18445053 / 6387805) | 8, 8 => (-3965 / 2053)
      | _, _ => 0

def conv_tvhb_f_N8_G : Fin 10 → Fin 10 → ℚ :=
  fun i a => if i.val < 9 ∧ a.val = i.val + 1 then 1 else 0

def conv_tvhb_f_N8_lam : List (Fin 10 × Fin 10 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (1711378163533 / 39766859145585)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (7089049613464451098765298 / 60597758552821670507512185)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (140 / 37323)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (2800662630831587013882591853153 / 12713052937999458669353207984610)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (72 / 25331)),
    (⟨3, by omega⟩, ⟨1, by omega⟩, (2 / 20421)),
    (⟨3, by omega⟩, ⟨4, by omega⟩, (1704065859141297773949161705201 / 4803937084891086822973846777770)),
    (⟨4, by omega⟩, ⟨1, by omega⟩, (530 / 22903)),
    (⟨4, by omega⟩, ⟨5, by omega⟩, (33213900023207212147997049178712569 / 78920821911866157642109101361398630)),
    (⟨4, by omega⟩, ⟨8, by omega⟩, (4371 / 95059)),
    (⟨5, by omega⟩, ⟨2, by omega⟩, (4097 / 97902)),
    (⟨5, by omega⟩, ⟨6, by omega⟩, (6420307770497428211122239607442143770953 / 12944668948241952060454721677051105844610)),
    (⟨5, by omega⟩, ⟨8, by omega⟩, (1262 / 37353)),
    (⟨6, by omega⟩, ⟨3, by omega⟩, (614 / 12481)),
    (⟨6, by omega⟩, ⟨7, by omega⟩, (892374691097085122592371403937807172273 / 1470886107074492141025309372838224365742)),
    (⟨7, by omega⟩, ⟨0, by omega⟩, (21 / 84856)),
    (⟨7, by omega⟩, ⟨8, by omega⟩, (64711078642249 / 83165404805994)),
    (⟨9, by omega⟩, ⟨0, by omega⟩, (2897 / 80040)),
    (⟨9, by omega⟩, ⟨1, by omega⟩, (1487 / 29323)),
    (⟨9, by omega⟩, ⟨2, by omega⟩, (4819 / 73893)),
    (⟨9, by omega⟩, ⟨3, by omega⟩, (1074 / 12181)),
    (⟨9, by omega⟩, ⟨4, by omega⟩, (7654 / 56591)),
    (⟨9, by omega⟩, ⟨5, by omega⟩, (9259 / 61414)),
    (⟨9, by omega⟩, ⟨6, by omega⟩, (10529 / 65845)),
    (⟨9, by omega⟩, ⟨7, by omega⟩, (23732288182207283713373536841897 / 138254524312702102598005700036504)),
    (⟨9, by omega⟩, ⟨8, by omega⟩, (3329 / 23422))
  ]

def conv_tvhb_f_N8_B : Fin 10 → Fin 10 → ℚ :=
  fun a b => match a.val, b.val with
      | 0, 0 => (9747 / 95306)
      | 1, 0 => (-13239 / 74816) | 1, 1 => (453 / 96053)
      | 2, 0 => (-24295 / 97993) | 2, 1 => (-2179 / 77346) | 2, 2 => (795 / 50953)
      | 3, 0 => (-27719 / 86937) | 3, 1 => (953 / 18956) | 3, 2 => (-2811 / 58912) | 3, 3 => (1767 / 71947)
      | 4, 0 => (-41623 / 96559) | 4, 1 => (-1969 / 99863) | 4, 2 => (6093 / 87050) | 4, 3 => (2549 / 77991) | 4, 4 => (3811 / 86880)
      | 5, 0 => (-60581 / 91617) | 5, 1 => (661 / 16788) | 5, 2 => (-6085 / 79269) | 5, 3 => (1807 / 13965) | 5, 4 => (-14713 / 88383) | 5, 5 => (2621 / 90689)
      | 6, 0 => (-14536 / 19721) | 6, 1 => (-4053 / 97450) | 6, 2 => (4289 / 72140) | 6, 3 => (-301 / 2266) | 6, 4 => (6991 / 97933) | 6, 5 => (-1479 / 82837) | 6, 6 => (19 / 29904)
      | 7, 0 => (-59147 / 75657) | 7, 1 => (-2733 / 94844) | 7, 2 => (-581 / 29899) | 7, 3 => (1712 / 12547) | 7, 4 => (-2273 / 14667) | 7, 5 => (2065 / 70141) | 7, 6 => (-7 / 65332) | 7, 7 => (7 / 43111)
      | 8, 0 => (-46087 / 54916) | 8, 1 => (-569 / 89997) | 8, 2 => (-4157 / 84085) | 8, 3 => (-15178 / 61279) | 8, 4 => (1029 / 10894) | 8, 5 => (-3575 / 99511) | 8, 6 => (21 / 24916) | 8, 7 => (1 / 74256) | 8, 8 => (9 / 41282)
      | 9, 0 => (-60517 / 87090) | 9, 1 => (2392 / 98975) | 9, 2 => (3038 / 61611) | 9, 3 => (5539 / 97622) | 9, 4 => (6683 / 64128) | 9, 5 => (-156 / 22507) | 9, 6 => (-13 / 91214) | 9, 7 => (1 / 100000) | 9, 8 => (1 / 52456) | 9, 9 => (8 / 53085)
      | _, _ => 0

def conv_tvhb_f_N8_S : Fin 10 → Fin 10 → ℚ :=
  fun a b => match a.val, b.val with
      | 0, 0 => (7936197 / 758771161) | 0, 1 => (-2897 / 160080) | 0, 2 => (-1487 / 58646) | 0, 3 => (-4819 / 147786) | 0, 4 => (-537 / 12181) | 0, 5 => (-3827 / 56591) | 0, 6 => (-9259 / 122828) | 0, 7 => (-10529 / 131690) | 0, 8 => (-23732288182207283713373536841897 / 276509048625404205196011400073008) | 0, 9 => (-3329 / 46844)
      | 1, 0 => (-2897 / 160080) | 1, 1 => (436593171547354769172428842294409617 / 13933079264614714813994162996974710240) | 1, 2 => (680577496653225241553452415712199910333237500619891 / 15560096438592431503018896495643429775351435734041540) | 1, 3 => (33783638671417739341530285304220813295552704303298525546893 / 596281797920338206595851143167566869091013701663219585949440) | 1, 4 => (3421124750028313117704631807198738598306876652315746801232262757 / 44905273995943006646931246476607722689856469168078379695157304400) | 1, 5 => (111977016051652185978491340247724055584235683587195703945 / 955474621529158632584945534833230357711642782234962348458) | 1, 6 => (6927158522789287290093159564863543879804989936036976797094539 / 53190252863719612392392470413849694343072017008347829617195664) | 1, 7 => (4202962063794966597723405826532814551531422780330823283609476773 / 30411512015117570872184858150303026373188176170570402211989164080) | 1, 8 => (3350407349343732232361828855103306701822409022703131084276467694151 / 22565480294688191521567915526911706456351370268136368332075408110784) | 1, 9 => (1113067239877368525489764601469166937809 / 9043764063187794203569560398236270897488)
      | 2, 0 => (-1487 / 58646) | 2, 1 => (680577496653225241553452415712199910333237500619891 / 15560096438592431503018896495643429775351435734041540) | 2, 2 => (3767197532164312344888080721635822 / 60270963991207844714537418420634935) | 2, 3 => (395292923285870286746145701774010933161983181057 / 5141159804148949536460727651058578725979037435600) | 2, 4 => (107224533091320749513426504801415608093553152989889194 / 988069677915509508469071093281548660187840937214588437) | 2, 5 => (6312836229534019539911704589353630730603173 / 39056839723750744286648873723925460559884149) | 2, 6 => (545791814307129038617595811378475671182230182662452 / 2952762195893162820609941737669109526438291946091847) | 2, 7 => (891688801163930589728586283162894865031995821829359936456 / 4588489295702009680434323842595275054415598069295278040575) | 2, 8 => (2688300994558722791194545280542829723580522534270443877024435969 / 12957360666839671235889916606638718138903705358410242972401930745) | 2, 9 => (87327557661783791398342213092436588 / 506637490894041915002832817844599335)
      | 3, 0 => (-4819 / 147786) | 3, 1 => (33783638671417739341530285304220813295552704303298525546893 / 596281797920338206595851143167566869091013701663219585949440) | 3, 2 => (395292923285870286746145701774010933161983181057 / 5141159804148949536460727651058578725979037435600) | 3, 3 => (1115374722795174573122006477758667602417 / 10417594890704315094589779123273223543440) | 3, 4 => (1446276077986893144907402510024620632673399128543417 / 10800216952026586629880390397227286430859749877317360) | 3, 5 => (25696976969919444716778967094884190389898120207 / 116990238671125576379952470193983206087125961920) | 3, 6 => (1394433453991825315092726148339830467616120845621 / 6147719959851726984319422804204681088566024651840) | 3, 7 => (3409110550770431053857985830686863883951147486418900877 / 13523286402969383505107000161691234644517970932353211040) | 3, 8 => (6193236750902215932186069581080101754762163588982623951879383 / 23500424385647021206982952749165543339691939666133418877214464) | 3, 9 => (2089119630345623668268467803957457 / 9418469749062054502012283734813248)
      | 4, 0 => (-537 / 12181) | 4, 1 => (3421124750028313117704631807198738598306876652315746801232262757 / 44905273995943006646931246476607722689856469168078379695157304400) | 4, 2 => (107224533091320749513426504801415608093553152989889194 / 988069677915509508469071093281548660187840937214588437) | 4, 3 => (1446276077986893144907402510024620632673399128543417 / 10800216952026586629880390397227286430859749877317360) | 4, 4 => (198011030501405118162728661600072228934305726773 / 1020173193847656752490171336873786509899020616650) | 4, 5 => (7697630455085197518360015398660345437081787 / 27908736979359911835566097689378489813454750) | 4, 6 => (9615349083107650339959593560296850415294566519637 / 29907755071789160723383329740347551666402858781500) | 4, 7 => (296096363882614100275486251917197453336552163176571 / 886873959551648488968781218324978317455164338388438) | 4, 8 => (150084548241178017390816833413297843034802668409433326869 / 423403046853910706817916549468747723806489681094849356720) | 4, 9 => (3407548411226257808212821737587 / 11029910226125068479495810770100)
      | 5, 0 => (-3827 / 56591) | 5, 1 => (111977016051652185978491340247724055584235683587195703945 / 955474621529158632584945534833230357711642782234962348458) | 5, 2 => (6312836229534019539911704589353630730603173 / 39056839723750744286648873723925460559884149) | 5, 3 => (25696976969919444716778967094884190389898120207 / 116990238671125576379952470193983206087125961920) | 5, 4 => (7697630455085197518360015398660345437081787 / 27908736979359911835566097689378489813454750) | 5, 5 => (133204125482421560868598833296081371 / 271859603571071494398912963000782070) | 5, 6 => (1647858645274288388823068973039421675226603 / 3648927379533444068197520268563419336509180) | 5, 7 => (1076354148206154991008084648820923886653082366244 / 1916563316488450226379004883740249253549284958139) | 5, 8 => (4243682653409191632326933320080726002304407946505063715 / 8326387898128078140166417012741141391031029490190044756) | 5, 9 => (2979592648736240791019256307 / 6674077986895601549193491334)
      | 6, 0 => (-9259 / 122828) | 6, 1 => (6927158522789287290093159564863543879804989936036976797094539 / 53190252863719612392392470413849694343072017008347829617195664) | 6, 2 => (545791814307129038617595811378475671182230182662452 / 2952762195893162820609941737669109526438291946091847) | 6, 3 => (1394433453991825315092726148339830467616120845621 / 6147719959851726984319422804204681088566024651840) | 6, 4 => (9615349083107650339959593560296850415294566519637 / 29907755071789160723383329740347551666402858781500) | 6, 5 => (1647858645274288388823068973039421675226603 / 3648927379533444068197520268563419336509180) | 6, 6 => (692631586526804120116344736941660906934 / 1211710839223837051358122087752233865705) | 6, 7 => (46351874600450059202705692170421862897908153557 / 84805816334643209492447587535953815939961940620) | 6, 8 => (23640350301795233744319982979633891922805296213115 / 36026743406745517807391433429038695608154634445258) | 6, 9 => (64336785395233165924943 / 125135848208528624149277)
      | 7, 0 => (-10529 / 131690) | 7, 1 => (4202962063794966597723405826532814551531422780330823283609476773 / 30411512015117570872184858150303026373188176170570402211989164080) | 7, 2 => (891688801163930589728586283162894865031995821829359936456 / 4588489295702009680434323842595275054415598069295278040575) | 7, 3 => (3409110550770431053857985830686863883951147486418900877 / 13523286402969383505107000161691234644517970932353211040) | 7, 4 => (296096363882614100275486251917197453336552163176571 / 886873959551648488968781218324978317455164338388438) | 7, 5 => (1076354148206154991008084648820923886653082366244 / 1916563316488450226379004883740249253549284958139) | 7, 6 => (46351874600450059202705692170421862897908153557 / 84805816334643209492447587535953815939961940620) | 7, 7 => (1720121798475208227094989635352920153957843 / 2622589928913819487448126611770554044117986) | 7, 8 => (1611156926155046948691093695846251832260950260633 / 2651060929921351904146983269102584936702059819120) | 7, 9 => (188759673921106687923 / 354162925764501668780)
      | 8, 0 => (-23732288182207283713373536841897 / 276509048625404205196011400073008) | 8, 1 => (3350407349343732232361828855103306701822409022703131084276467694151 / 22565480294688191521567915526911706456351370268136368332075408110784) | 8, 2 => (2688300994558722791194545280542829723580522534270443877024435969 / 12957360666839671235889916606638718138903705358410242972401930745) | 8, 3 => (6193236750902215932186069581080101754762163588982623951879383 / 23500424385647021206982952749165543339691939666133418877214464) | 8, 4 => (150084548241178017390816833413297843034802668409433326869 / 423403046853910706817916549468747723806489681094849356720) | 8, 5 => (4243682653409191632326933320080726002304407946505063715 / 8326387898128078140166417012741141391031029490190044756) | 8, 6 => (23640350301795233744319982979633891922805296213115 / 36026743406745517807391433429038695608154634445258) | 8, 7 => (1611156926155046948691093695846251832260950260633 / 2651060929921351904146983269102584936702059819120) | 8, 8 => (2746434881383803509 / 3528541795108713432) | 8, 9 => (196898985603229013 / 341477152133411364)
      | 9, 0 => (-3329 / 46844) | 9, 1 => (1113067239877368525489764601469166937809 / 9043764063187794203569560398236270897488) | 9, 2 => (87327557661783791398342213092436588 / 506637490894041915002832817844599335) | 9, 3 => (2089119630345623668268467803957457 / 9418469749062054502012283734813248) | 9, 4 => (3407548411226257808212821737587 / 11029910226125068479495810770100) | 9, 5 => (2979592648736240791019256307 / 6674077986895601549193491334) | 9, 6 => (64336785395233165924943 / 125135848208528624149277) | 9, 7 => (188759673921106687923 / 354162925764501668780) | 9, 8 => (196898985603229013 / 341477152133411364) | 9, 9 => (1 / 2)
      | _, _ => 0

private lemma conv_tvhb_f_N8_S_eq_0_0 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨0, by omega⟩ ⟨0, by omega⟩ = conv_tvhb_f_N8_S ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_0_1 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨0, by omega⟩ ⟨1, by omega⟩ = conv_tvhb_f_N8_S ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_0_2 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨0, by omega⟩ ⟨2, by omega⟩ = conv_tvhb_f_N8_S ⟨0, by omega⟩ ⟨2, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_0_3 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨0, by omega⟩ ⟨3, by omega⟩ = conv_tvhb_f_N8_S ⟨0, by omega⟩ ⟨3, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_0_4 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨0, by omega⟩ ⟨4, by omega⟩ = conv_tvhb_f_N8_S ⟨0, by omega⟩ ⟨4, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_0_5 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨0, by omega⟩ ⟨5, by omega⟩ = conv_tvhb_f_N8_S ⟨0, by omega⟩ ⟨5, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_0_6 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨0, by omega⟩ ⟨6, by omega⟩ = conv_tvhb_f_N8_S ⟨0, by omega⟩ ⟨6, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_0_7 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨0, by omega⟩ ⟨7, by omega⟩ = conv_tvhb_f_N8_S ⟨0, by omega⟩ ⟨7, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_0_8 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨0, by omega⟩ ⟨8, by omega⟩ = conv_tvhb_f_N8_S ⟨0, by omega⟩ ⟨8, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_0_9 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨0, by omega⟩ ⟨9, by omega⟩ = conv_tvhb_f_N8_S ⟨0, by omega⟩ ⟨9, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_1_1 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨1, by omega⟩ ⟨1, by omega⟩ = conv_tvhb_f_N8_S ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_1_2 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨1, by omega⟩ ⟨2, by omega⟩ = conv_tvhb_f_N8_S ⟨1, by omega⟩ ⟨2, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_1_3 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨1, by omega⟩ ⟨3, by omega⟩ = conv_tvhb_f_N8_S ⟨1, by omega⟩ ⟨3, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_1_4 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨1, by omega⟩ ⟨4, by omega⟩ = conv_tvhb_f_N8_S ⟨1, by omega⟩ ⟨4, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_1_5 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨1, by omega⟩ ⟨5, by omega⟩ = conv_tvhb_f_N8_S ⟨1, by omega⟩ ⟨5, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_1_6 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨1, by omega⟩ ⟨6, by omega⟩ = conv_tvhb_f_N8_S ⟨1, by omega⟩ ⟨6, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_1_7 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨1, by omega⟩ ⟨7, by omega⟩ = conv_tvhb_f_N8_S ⟨1, by omega⟩ ⟨7, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_1_8 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨1, by omega⟩ ⟨8, by omega⟩ = conv_tvhb_f_N8_S ⟨1, by omega⟩ ⟨8, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_1_9 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨1, by omega⟩ ⟨9, by omega⟩ = conv_tvhb_f_N8_S ⟨1, by omega⟩ ⟨9, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_2_2 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨2, by omega⟩ ⟨2, by omega⟩ = conv_tvhb_f_N8_S ⟨2, by omega⟩ ⟨2, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_2_3 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨2, by omega⟩ ⟨3, by omega⟩ = conv_tvhb_f_N8_S ⟨2, by omega⟩ ⟨3, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_2_4 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨2, by omega⟩ ⟨4, by omega⟩ = conv_tvhb_f_N8_S ⟨2, by omega⟩ ⟨4, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_2_5 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨2, by omega⟩ ⟨5, by omega⟩ = conv_tvhb_f_N8_S ⟨2, by omega⟩ ⟨5, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_2_6 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨2, by omega⟩ ⟨6, by omega⟩ = conv_tvhb_f_N8_S ⟨2, by omega⟩ ⟨6, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_2_7 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨2, by omega⟩ ⟨7, by omega⟩ = conv_tvhb_f_N8_S ⟨2, by omega⟩ ⟨7, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_2_8 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨2, by omega⟩ ⟨8, by omega⟩ = conv_tvhb_f_N8_S ⟨2, by omega⟩ ⟨8, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_2_9 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨2, by omega⟩ ⟨9, by omega⟩ = conv_tvhb_f_N8_S ⟨2, by omega⟩ ⟨9, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_3_3 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨3, by omega⟩ ⟨3, by omega⟩ = conv_tvhb_f_N8_S ⟨3, by omega⟩ ⟨3, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_3_4 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨3, by omega⟩ ⟨4, by omega⟩ = conv_tvhb_f_N8_S ⟨3, by omega⟩ ⟨4, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_3_5 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨3, by omega⟩ ⟨5, by omega⟩ = conv_tvhb_f_N8_S ⟨3, by omega⟩ ⟨5, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_3_6 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨3, by omega⟩ ⟨6, by omega⟩ = conv_tvhb_f_N8_S ⟨3, by omega⟩ ⟨6, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_3_7 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨3, by omega⟩ ⟨7, by omega⟩ = conv_tvhb_f_N8_S ⟨3, by omega⟩ ⟨7, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_3_8 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨3, by omega⟩ ⟨8, by omega⟩ = conv_tvhb_f_N8_S ⟨3, by omega⟩ ⟨8, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_3_9 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨3, by omega⟩ ⟨9, by omega⟩ = conv_tvhb_f_N8_S ⟨3, by omega⟩ ⟨9, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_4_4 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨4, by omega⟩ ⟨4, by omega⟩ = conv_tvhb_f_N8_S ⟨4, by omega⟩ ⟨4, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_4_5 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨4, by omega⟩ ⟨5, by omega⟩ = conv_tvhb_f_N8_S ⟨4, by omega⟩ ⟨5, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_4_6 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨4, by omega⟩ ⟨6, by omega⟩ = conv_tvhb_f_N8_S ⟨4, by omega⟩ ⟨6, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_4_7 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨4, by omega⟩ ⟨7, by omega⟩ = conv_tvhb_f_N8_S ⟨4, by omega⟩ ⟨7, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_4_8 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨4, by omega⟩ ⟨8, by omega⟩ = conv_tvhb_f_N8_S ⟨4, by omega⟩ ⟨8, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_4_9 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨4, by omega⟩ ⟨9, by omega⟩ = conv_tvhb_f_N8_S ⟨4, by omega⟩ ⟨9, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_5_5 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨5, by omega⟩ ⟨5, by omega⟩ = conv_tvhb_f_N8_S ⟨5, by omega⟩ ⟨5, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_5_6 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨5, by omega⟩ ⟨6, by omega⟩ = conv_tvhb_f_N8_S ⟨5, by omega⟩ ⟨6, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_5_7 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨5, by omega⟩ ⟨7, by omega⟩ = conv_tvhb_f_N8_S ⟨5, by omega⟩ ⟨7, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_5_8 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨5, by omega⟩ ⟨8, by omega⟩ = conv_tvhb_f_N8_S ⟨5, by omega⟩ ⟨8, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_5_9 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨5, by omega⟩ ⟨9, by omega⟩ = conv_tvhb_f_N8_S ⟨5, by omega⟩ ⟨9, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_6_6 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨6, by omega⟩ ⟨6, by omega⟩ = conv_tvhb_f_N8_S ⟨6, by omega⟩ ⟨6, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_6_7 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨6, by omega⟩ ⟨7, by omega⟩ = conv_tvhb_f_N8_S ⟨6, by omega⟩ ⟨7, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_6_8 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨6, by omega⟩ ⟨8, by omega⟩ = conv_tvhb_f_N8_S ⟨6, by omega⟩ ⟨8, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_6_9 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨6, by omega⟩ ⟨9, by omega⟩ = conv_tvhb_f_N8_S ⟨6, by omega⟩ ⟨9, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_7_7 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨7, by omega⟩ ⟨7, by omega⟩ = conv_tvhb_f_N8_S ⟨7, by omega⟩ ⟨7, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_7_8 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨7, by omega⟩ ⟨8, by omega⟩ = conv_tvhb_f_N8_S ⟨7, by omega⟩ ⟨8, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_7_9 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨7, by omega⟩ ⟨9, by omega⟩ = conv_tvhb_f_N8_S ⟨7, by omega⟩ ⟨9, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_8_8 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨8, by omega⟩ ⟨8, by omega⟩ = conv_tvhb_f_N8_S ⟨8, by omega⟩ ⟨8, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_8_9 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨8, by omega⟩ ⟨9, by omega⟩ = conv_tvhb_f_N8_S ⟨8, by omega⟩ ⟨9, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq_9_9 :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨9, by omega⟩ ⟨9, by omega⟩ = conv_tvhb_f_N8_S ⟨9, by omega⟩ ⟨9, by omega⟩ := by
  norm_num [convexGramMatQ, interpMatQ, conv_tvhb_f_N8_X, conv_tvhb_f_N8_G, conv_tvhb_f_N8_lam, conv_tvhb_f_N8_S]

private lemma conv_tvhb_f_N8_S_eq (i j : Fin 10) :
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam i j = conv_tvhb_f_N8_S i j := by
  fin_cases i <;> fin_cases j
  · exact conv_tvhb_f_N8_S_eq_0_0
  · exact conv_tvhb_f_N8_S_eq_0_1
  · exact conv_tvhb_f_N8_S_eq_0_2
  · exact conv_tvhb_f_N8_S_eq_0_3
  · exact conv_tvhb_f_N8_S_eq_0_4
  · exact conv_tvhb_f_N8_S_eq_0_5
  · exact conv_tvhb_f_N8_S_eq_0_6
  · exact conv_tvhb_f_N8_S_eq_0_7
  · exact conv_tvhb_f_N8_S_eq_0_8
  · exact conv_tvhb_f_N8_S_eq_0_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_0_1
  · exact conv_tvhb_f_N8_S_eq_1_1
  · exact conv_tvhb_f_N8_S_eq_1_2
  · exact conv_tvhb_f_N8_S_eq_1_3
  · exact conv_tvhb_f_N8_S_eq_1_4
  · exact conv_tvhb_f_N8_S_eq_1_5
  · exact conv_tvhb_f_N8_S_eq_1_6
  · exact conv_tvhb_f_N8_S_eq_1_7
  · exact conv_tvhb_f_N8_S_eq_1_8
  · exact conv_tvhb_f_N8_S_eq_1_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_0_2
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_1_2
  · exact conv_tvhb_f_N8_S_eq_2_2
  · exact conv_tvhb_f_N8_S_eq_2_3
  · exact conv_tvhb_f_N8_S_eq_2_4
  · exact conv_tvhb_f_N8_S_eq_2_5
  · exact conv_tvhb_f_N8_S_eq_2_6
  · exact conv_tvhb_f_N8_S_eq_2_7
  · exact conv_tvhb_f_N8_S_eq_2_8
  · exact conv_tvhb_f_N8_S_eq_2_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_0_3
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_1_3
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_2_3
  · exact conv_tvhb_f_N8_S_eq_3_3
  · exact conv_tvhb_f_N8_S_eq_3_4
  · exact conv_tvhb_f_N8_S_eq_3_5
  · exact conv_tvhb_f_N8_S_eq_3_6
  · exact conv_tvhb_f_N8_S_eq_3_7
  · exact conv_tvhb_f_N8_S_eq_3_8
  · exact conv_tvhb_f_N8_S_eq_3_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_0_4
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_1_4
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_2_4
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_3_4
  · exact conv_tvhb_f_N8_S_eq_4_4
  · exact conv_tvhb_f_N8_S_eq_4_5
  · exact conv_tvhb_f_N8_S_eq_4_6
  · exact conv_tvhb_f_N8_S_eq_4_7
  · exact conv_tvhb_f_N8_S_eq_4_8
  · exact conv_tvhb_f_N8_S_eq_4_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_0_5
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_1_5
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_2_5
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_3_5
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_4_5
  · exact conv_tvhb_f_N8_S_eq_5_5
  · exact conv_tvhb_f_N8_S_eq_5_6
  · exact conv_tvhb_f_N8_S_eq_5_7
  · exact conv_tvhb_f_N8_S_eq_5_8
  · exact conv_tvhb_f_N8_S_eq_5_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_0_6
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_1_6
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_2_6
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_3_6
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_4_6
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_5_6
  · exact conv_tvhb_f_N8_S_eq_6_6
  · exact conv_tvhb_f_N8_S_eq_6_7
  · exact conv_tvhb_f_N8_S_eq_6_8
  · exact conv_tvhb_f_N8_S_eq_6_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_0_7
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_1_7
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_2_7
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_3_7
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_4_7
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_5_7
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_6_7
  · exact conv_tvhb_f_N8_S_eq_7_7
  · exact conv_tvhb_f_N8_S_eq_7_8
  · exact conv_tvhb_f_N8_S_eq_7_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_0_8
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_1_8
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_2_8
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_3_8
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_4_8
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_5_8
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_6_8
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_7_8
  · exact conv_tvhb_f_N8_S_eq_8_8
  · exact conv_tvhb_f_N8_S_eq_8_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_0_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_1_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_2_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_3_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_4_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_5_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_6_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_7_9
  · rw [convexGramMatQ_sym]; exact conv_tvhb_f_N8_S_eq_8_9
  · exact conv_tvhb_f_N8_S_eq_9_9

private lemma conv_tvhb_f_N8_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 10),
      |convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨0, by omega⟩ j -
        ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨0, by omega⟩ r * conv_tvhb_f_N8_B j r|) ≤
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨0, by omega⟩ r * conv_tvhb_f_N8_B ⟨0, by omega⟩ r := by
  simp_rw [conv_tvhb_f_N8_S_eq]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [sum_fin10, conv_tvhb_f_N8_S, conv_tvhb_f_N8_B]

private lemma conv_tvhb_f_N8_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 10),
      |convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨1, by omega⟩ j -
        ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨1, by omega⟩ r * conv_tvhb_f_N8_B j r|) ≤
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨1, by omega⟩ r * conv_tvhb_f_N8_B ⟨1, by omega⟩ r := by
  simp_rw [conv_tvhb_f_N8_S_eq]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [sum_fin10, conv_tvhb_f_N8_S, conv_tvhb_f_N8_B]

private lemma conv_tvhb_f_N8_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 10),
      |convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨2, by omega⟩ j -
        ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨2, by omega⟩ r * conv_tvhb_f_N8_B j r|) ≤
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨2, by omega⟩ r * conv_tvhb_f_N8_B ⟨2, by omega⟩ r := by
  simp_rw [conv_tvhb_f_N8_S_eq]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [sum_fin10, conv_tvhb_f_N8_S, conv_tvhb_f_N8_B]

private lemma conv_tvhb_f_N8_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 10),
      |convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨3, by omega⟩ j -
        ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨3, by omega⟩ r * conv_tvhb_f_N8_B j r|) ≤
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨3, by omega⟩ r * conv_tvhb_f_N8_B ⟨3, by omega⟩ r := by
  simp_rw [conv_tvhb_f_N8_S_eq]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [sum_fin10, conv_tvhb_f_N8_S, conv_tvhb_f_N8_B]

private lemma conv_tvhb_f_N8_sdd_4 :
    (∑ j ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 10),
      |convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨4, by omega⟩ j -
        ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨4, by omega⟩ r * conv_tvhb_f_N8_B j r|) ≤
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨4, by omega⟩ ⟨4, by omega⟩ -
      ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨4, by omega⟩ r * conv_tvhb_f_N8_B ⟨4, by omega⟩ r := by
  simp_rw [conv_tvhb_f_N8_S_eq]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [sum_fin10, conv_tvhb_f_N8_S, conv_tvhb_f_N8_B]

private lemma conv_tvhb_f_N8_sdd_5 :
    (∑ j ∈ Finset.univ.erase (⟨5, by omega⟩ : Fin 10),
      |convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨5, by omega⟩ j -
        ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨5, by omega⟩ r * conv_tvhb_f_N8_B j r|) ≤
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨5, by omega⟩ ⟨5, by omega⟩ -
      ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨5, by omega⟩ r * conv_tvhb_f_N8_B ⟨5, by omega⟩ r := by
  simp_rw [conv_tvhb_f_N8_S_eq]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [sum_fin10, conv_tvhb_f_N8_S, conv_tvhb_f_N8_B]

private lemma conv_tvhb_f_N8_sdd_6 :
    (∑ j ∈ Finset.univ.erase (⟨6, by omega⟩ : Fin 10),
      |convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨6, by omega⟩ j -
        ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨6, by omega⟩ r * conv_tvhb_f_N8_B j r|) ≤
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨6, by omega⟩ ⟨6, by omega⟩ -
      ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨6, by omega⟩ r * conv_tvhb_f_N8_B ⟨6, by omega⟩ r := by
  simp_rw [conv_tvhb_f_N8_S_eq]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [sum_fin10, conv_tvhb_f_N8_S, conv_tvhb_f_N8_B]

private lemma conv_tvhb_f_N8_sdd_7 :
    (∑ j ∈ Finset.univ.erase (⟨7, by omega⟩ : Fin 10),
      |convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨7, by omega⟩ j -
        ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨7, by omega⟩ r * conv_tvhb_f_N8_B j r|) ≤
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨7, by omega⟩ ⟨7, by omega⟩ -
      ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨7, by omega⟩ r * conv_tvhb_f_N8_B ⟨7, by omega⟩ r := by
  simp_rw [conv_tvhb_f_N8_S_eq]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [sum_fin10, conv_tvhb_f_N8_S, conv_tvhb_f_N8_B]

private lemma conv_tvhb_f_N8_sdd_8 :
    (∑ j ∈ Finset.univ.erase (⟨8, by omega⟩ : Fin 10),
      |convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨8, by omega⟩ j -
        ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨8, by omega⟩ r * conv_tvhb_f_N8_B j r|) ≤
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨8, by omega⟩ ⟨8, by omega⟩ -
      ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨8, by omega⟩ r * conv_tvhb_f_N8_B ⟨8, by omega⟩ r := by
  simp_rw [conv_tvhb_f_N8_S_eq]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [sum_fin10, conv_tvhb_f_N8_S, conv_tvhb_f_N8_B]

private lemma conv_tvhb_f_N8_sdd_9 :
    (∑ j ∈ Finset.univ.erase (⟨9, by omega⟩ : Fin 10),
      |convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨9, by omega⟩ j -
        ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨9, by omega⟩ r * conv_tvhb_f_N8_B j r|) ≤
    convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam ⟨9, by omega⟩ ⟨9, by omega⟩ -
      ∑ r : Fin 10, conv_tvhb_f_N8_B ⟨9, by omega⟩ r * conv_tvhb_f_N8_B ⟨9, by omega⟩ r := by
  simp_rw [conv_tvhb_f_N8_S_eq]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [sum_fin10, conv_tvhb_f_N8_S, conv_tvhb_f_N8_B]

/-- **Smooth Convex `TV-HB` `N = 8` (`-24.99%` vs `OBS-F`)** on ANY real inner product space `E` and ANY `L > 0`. -/
theorem conv_tvhb_f_N8_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 9 → E) (x_star : E)
    (hg_star : g x_star = 0)
    (h_interp : ∀ y ∈ Set.range x ∪ {x_star}, ∀ z ∈ Set.range x ∪ {x_star},
      SmoothHypoconvexInterp ((0 : ℝ) * L) L f g y z)
    (h_hb : IsTVHeavyBall L (fun i : Fin 8 => match i.val with | 0 => ((9185 / 5812) : ℝ) | 1 => ((15376 / 7995) : ℝ) | 2 => ((5199 / 2468) : ℝ) | 3 => ((14669 / 6675) : ℝ) | 4 => ((22670 / 9787) : ℝ) | 5 => ((23504 / 9701) : ℝ) | 6 => ((13707 / 5855) : ℝ) | _ => ((3965 / 2053) : ℝ)) (fun i : Fin 7 => match i.val with | 0 => ((626 / 8235) : ℝ) | 1 => ((640 / 3631) : ℝ) | 2 => ((2169 / 8908) : ℝ) | 3 => ((2909 / 8481) : ℝ) | 4 => ((4366 / 8811) : ℝ) | 5 => ((811 / 1706) : ℝ) | _ => ((764 / 3273) : ℝ)) g x) :
    f (x ⟨8, by omega⟩) - f x_star ≤ ((7936197 / 758771161) : ℝ) * L * ‖x 0 - x_star‖ ^ 2 := by
  let pts : Fin 10 → E := fun i => if h : i.val < 9 then x ⟨i.val, h⟩ else x_star
  let u : Fin 10 → E := fun a =>
    if h : a.val = 0 then x 0 - x_star else (1 / L) • g (x ⟨a.val - 1, by omega⟩)
  have hx0 : pts (0 : Fin 10) - x_star = ∑ a : Fin 10, (conv_tvhb_f_N8_X (0 : Fin 10) a : ℝ) • u a := by
    rw [sum_fin10]; norm_num [conv_tvhb_f_N8_X]; simp [pts, u]
  have hx1 : pts (1 : Fin 10) - x_star = ∑ a : Fin 10, (conv_tvhb_f_N8_X (1 : Fin 10) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : pts (1 : Fin 10) - x_star = u (0 : Fin 10) - ((9185 / 5812) : ℝ) • u (1 : Fin 10) := by
      have hdiv : ((9185 / 5812) : ℝ) / L = ((9185 / 5812) : ℝ) * (1 / L) := by ring
      have hp1 : pts (1 : Fin _) = x 1 := by simp [pts]
      have hu0 : u (0 : Fin _) = x 0 - x_star := by simp [u]
      have hu1 : u (1 : Fin _) = (1 / L) • g (x 0) := by simp [u]
      rw [hp1, hu0, hu1, h1, hdiv, mul_smul]
      module
    rw [hstep, sum_fin10]
    norm_num [conv_tvhb_f_N8_X]
    module
  have hx2 : pts (2 : Fin 10) - x_star = ∑ a : Fin 10, (conv_tvhb_f_N8_X (2 : Fin 10) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (2 : Fin 10) - x_star =
        (1 + ((626 / 8235) : ℝ)) • (pts (1 : Fin 10) - x_star) -
        ((626 / 8235) : ℝ) • (pts (0 : Fin 10) - x_star) -
        ((15376 / 7995) : ℝ) • u (2 : Fin 10) := by
      have hdiv : ((15376 / 7995) : ℝ) / L = ((15376 / 7995) : ℝ) * (1 / L) := by ring
      have hpk : pts (2 : Fin _) = x 2 := by simp [pts]
      have hpk1 : pts (1 : Fin _) = x 1 := by simp [pts]
      have hpk2 : pts (0 : Fin _) = x 0 := by simp [pts]
      have huk : u (2 : Fin _) = (1 / L) • g (x 1) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [sum_fin10]
    norm_num [conv_tvhb_f_N8_X]
    module
  have hx3 : pts (3 : Fin 10) - x_star = ∑ a : Fin 10, (conv_tvhb_f_N8_X (3 : Fin 10) a : ℝ) • u a := by
    have hk := h_hb.2 2 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (3 : Fin 10) - x_star =
        (1 + ((640 / 3631) : ℝ)) • (pts (2 : Fin 10) - x_star) -
        ((640 / 3631) : ℝ) • (pts (1 : Fin 10) - x_star) -
        ((5199 / 2468) : ℝ) • u (3 : Fin 10) := by
      have hdiv : ((5199 / 2468) : ℝ) / L = ((5199 / 2468) : ℝ) * (1 / L) := by ring
      have hpk : pts (3 : Fin _) = x 3 := by simp [pts]
      have hpk1 : pts (2 : Fin _) = x 2 := by simp [pts]
      have hpk2 : pts (1 : Fin _) = x 1 := by simp [pts]
      have huk : u (3 : Fin _) = (1 / L) • g (x 2) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx2, hx1]; simp_rw [sum_fin10]
    norm_num [conv_tvhb_f_N8_X]
    module
  have hx4 : pts (4 : Fin 10) - x_star = ∑ a : Fin 10, (conv_tvhb_f_N8_X (4 : Fin 10) a : ℝ) • u a := by
    have hk := h_hb.2 3 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (4 : Fin 10) - x_star =
        (1 + ((2169 / 8908) : ℝ)) • (pts (3 : Fin 10) - x_star) -
        ((2169 / 8908) : ℝ) • (pts (2 : Fin 10) - x_star) -
        ((14669 / 6675) : ℝ) • u (4 : Fin 10) := by
      have hdiv : ((14669 / 6675) : ℝ) / L = ((14669 / 6675) : ℝ) * (1 / L) := by ring
      have hpk : pts (4 : Fin _) = x 4 := by simp [pts]
      have hpk1 : pts (3 : Fin _) = x 3 := by simp [pts]
      have hpk2 : pts (2 : Fin _) = x 2 := by simp [pts]
      have huk : u (4 : Fin _) = (1 / L) • g (x 3) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx3, hx2]; simp_rw [sum_fin10]
    norm_num [conv_tvhb_f_N8_X]
    module
  have hx5 : pts (5 : Fin 10) - x_star = ∑ a : Fin 10, (conv_tvhb_f_N8_X (5 : Fin 10) a : ℝ) • u a := by
    have hk := h_hb.2 4 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (5 : Fin 10) - x_star =
        (1 + ((2909 / 8481) : ℝ)) • (pts (4 : Fin 10) - x_star) -
        ((2909 / 8481) : ℝ) • (pts (3 : Fin 10) - x_star) -
        ((22670 / 9787) : ℝ) • u (5 : Fin 10) := by
      have hdiv : ((22670 / 9787) : ℝ) / L = ((22670 / 9787) : ℝ) * (1 / L) := by ring
      have hpk : pts (5 : Fin _) = x 5 := by simp [pts]
      have hpk1 : pts (4 : Fin _) = x 4 := by simp [pts]
      have hpk2 : pts (3 : Fin _) = x 3 := by simp [pts]
      have huk : u (5 : Fin _) = (1 / L) • g (x 4) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx4, hx3]; simp_rw [sum_fin10]
    norm_num [conv_tvhb_f_N8_X]
    module
  have hx6 : pts (6 : Fin 10) - x_star = ∑ a : Fin 10, (conv_tvhb_f_N8_X (6 : Fin 10) a : ℝ) • u a := by
    have hk := h_hb.2 5 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (6 : Fin 10) - x_star =
        (1 + ((4366 / 8811) : ℝ)) • (pts (5 : Fin 10) - x_star) -
        ((4366 / 8811) : ℝ) • (pts (4 : Fin 10) - x_star) -
        ((23504 / 9701) : ℝ) • u (6 : Fin 10) := by
      have hdiv : ((23504 / 9701) : ℝ) / L = ((23504 / 9701) : ℝ) * (1 / L) := by ring
      have hpk : pts (6 : Fin _) = x 6 := by simp [pts]
      have hpk1 : pts (5 : Fin _) = x 5 := by simp [pts]
      have hpk2 : pts (4 : Fin _) = x 4 := by simp [pts]
      have huk : u (6 : Fin _) = (1 / L) • g (x 5) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx5, hx4]; simp_rw [sum_fin10]
    norm_num [conv_tvhb_f_N8_X]
    module
  have hx7 : pts (7 : Fin 10) - x_star = ∑ a : Fin 10, (conv_tvhb_f_N8_X (7 : Fin 10) a : ℝ) • u a := by
    have hk := h_hb.2 6 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (7 : Fin 10) - x_star =
        (1 + ((811 / 1706) : ℝ)) • (pts (6 : Fin 10) - x_star) -
        ((811 / 1706) : ℝ) • (pts (5 : Fin 10) - x_star) -
        ((13707 / 5855) : ℝ) • u (7 : Fin 10) := by
      have hdiv : ((13707 / 5855) : ℝ) / L = ((13707 / 5855) : ℝ) * (1 / L) := by ring
      have hpk : pts (7 : Fin _) = x 7 := by simp [pts]
      have hpk1 : pts (6 : Fin _) = x 6 := by simp [pts]
      have hpk2 : pts (5 : Fin _) = x 5 := by simp [pts]
      have huk : u (7 : Fin _) = (1 / L) • g (x 6) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx6, hx5]; simp_rw [sum_fin10]
    norm_num [conv_tvhb_f_N8_X]
    module
  have hx8 : pts (8 : Fin 10) - x_star = ∑ a : Fin 10, (conv_tvhb_f_N8_X (8 : Fin 10) a : ℝ) • u a := by
    have hk := h_hb.2 7 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (8 : Fin 10) - x_star =
        (1 + ((764 / 3273) : ℝ)) • (pts (7 : Fin 10) - x_star) -
        ((764 / 3273) : ℝ) • (pts (6 : Fin 10) - x_star) -
        ((3965 / 2053) : ℝ) • u (8 : Fin 10) := by
      have hdiv : ((3965 / 2053) : ℝ) / L = ((3965 / 2053) : ℝ) * (1 / L) := by ring
      have hpk : pts (8 : Fin _) = x 8 := by simp [pts]
      have hpk1 : pts (7 : Fin _) = x 7 := by simp [pts]
      have hpk2 : pts (6 : Fin _) = x 6 := by simp [pts]
      have huk : u (8 : Fin _) = (1 / L) • g (x 7) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx7, hx6]; simp_rw [sum_fin10]
    norm_num [conv_tvhb_f_N8_X]
    module
  have hx9 : pts (9 : Fin 10) - x_star = ∑ a : Fin 10, (conv_tvhb_f_N8_X (9 : Fin 10) a : ℝ) • u a := by
    rw [sum_fin10]; norm_num [conv_tvhb_f_N8_X]; simp [pts]
  have hX : ∀ i : Fin 10, pts i - pts (Fin.last 9) = ∑ a : Fin 10, (conv_tvhb_f_N8_X i a : ℝ) • u a := by
    have hlast : pts (Fin.last 9) = x_star := by simp [pts, Fin.last]
    rw [hlast]
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
    · exact hx5
    · exact hx6
    · exact hx7
    · exact hx8
    · exact hx9
  have hG : ∀ i : Fin 10, (1 / L) • g (pts i) = ∑ a : Fin 10, (conv_tvhb_f_N8_G i a : ℝ) • u a := by
    intro i
    by_cases hi : i.val < 9
    · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · simp [conv_tvhb_f_N8_G, pts, u, hi]
      · intro b _ hb
        have hne : b.val ≠ i.val + 1 := fun h => hb (Fin.ext h)
        simp [conv_tvhb_f_N8_G, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hpt : pts i = x_star := by simp [pts, hi]
      rw [hpt, hg_star, smul_zero]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [conv_tvhb_f_N8_G, hi]
  have hsdd : ∀ i : Fin 10,
      (∑ j ∈ Finset.univ.erase i,
        |convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam i j -
          ∑ r : Fin 10, conv_tvhb_f_N8_B i r * conv_tvhb_f_N8_B j r|) ≤
      convexGramMatQ 8 0 (7936197 / 758771161) conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam i i -
        ∑ r : Fin 10, conv_tvhb_f_N8_B i r * conv_tvhb_f_N8_B i r := by
    intro i; fin_cases i
    · exact conv_tvhb_f_N8_sdd_0
    · exact conv_tvhb_f_N8_sdd_1
    · exact conv_tvhb_f_N8_sdd_2
    · exact conv_tvhb_f_N8_sdd_3
    · exact conv_tvhb_f_N8_sdd_4
    · exact conv_tvhb_f_N8_sdd_5
    · exact conv_tvhb_f_N8_sdd_6
    · exact conv_tvhb_f_N8_sdd_7
    · exact conv_tvhb_f_N8_sdd_8
    · exact conv_tvhb_f_N8_sdd_9
  have hlam : ∀ e ∈ conv_tvhb_f_N8_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [conv_tvhb_f_N8_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hf_res : ∀ k : Fin 9, convexFResQ 8 conv_tvhb_f_N8_lam k = 0 := by
    intro k; fin_cases k <;> norm_num [convexFResQ, conv_tvhb_f_N8_lam]
  have hmem : ∀ i : Fin 10, pts i ∈ Set.range x ∪ {x_star} := by
    intro i; by_cases hi : i.val < 9
    · left; exact ⟨⟨i.val, hi⟩, by simp [pts, hi]⟩
    · right; simp [pts, hi]
  have hres := finite_n_convex_f_from_x 0 (7936197 / 758771161) (by norm_num)
    conv_tvhb_f_N8_X conv_tvhb_f_N8_G conv_tvhb_f_N8_lam conv_tvhb_f_N8_B hlam hf_res hsdd hL f g pts u
    (fun i j => by simpa using h_interp (pts i) (hmem i) (pts j) (hmem j))
    hX hG
  simpa [pts, Fin.last] using hres

/-! ### Strongly Convex `κ = 10` `TV-HB` `N = 5` (`-37.91%` vs Optimal GD) -/

def sc10_tvhb_f_N5_X : Fin 7 → Fin 7 → ℚ :=
  fun a b => match a.val, b.val with
      | 0, 0 => 1
      | 1, 0 => 1 | 1, 1 => (-13922 / 9121)
      | 2, 0 => 1 | 2, 1 => (-9292935 / 5709746) | 2, 2 => (-2547 / 1418)
      | 3, 0 => 1 | 3, 1 => (-83531115953 / 50896675844) | 3, 2 => (-25762905 / 12640052) | 3, 3 => (-14201 / 7477)
      | 4, 0 => 1 | 4, 1 => (-279944971868447 / 170274829036102) | 4, 2 => (-88357062627 / 42287293966) | 4, 3 => (-115141708 / 50028607) | 4, 4 => (-12851 / 6300)
      | 5, 0 => 1 | 5, 1 => (-3979257924585694701 / 2419605320603009420) | 5, 2 => (-1261019699610309 / 600902447256860) | 5, 3 => (-843456707577 / 355453252735) | 5, 4 => (-53755733 / 22380750) | 5, 5 => (-17715 / 9812)
      | _, _ => 0

def sc10_tvhb_f_N5_G : Fin 7 → Fin 7 → ℚ :=
  fun i a => if i.val < 6 ∧ a.val = i.val + 1 then 1 else 0

def sc10_tvhb_f_N5_lam : List (Fin 7 × Fin 7 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (1842308030126889 / 86802667434357506)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (2437719680025120203846918735178169 / 33964517654955640426137115754195610)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (19 / 195197)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (220580903308054319880489052830865727363 / 1308236881641244359011712018339600953145)),
    (⟨2, by omega⟩, ⟨5, by omega⟩, (14 / 671389)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (1479 / 448897)),
    (⟨3, by omega⟩, ⟨4, by omega⟩, (547883767546161752337079950375656020991721688 / 1528819221405923686833096756198860789214664995)),
    (⟨3, by omega⟩, ⟨5, by omega⟩, (96 / 995999)),
    (⟨4, by omega⟩, ⟨1, by omega⟩, (10736 / 685063)),
    (⟨4, by omega⟩, ⟨5, by omega⟩, (410303556771727325472488 / 600428696882897236680183)),
    (⟨5, by omega⟩, ⟨1, by omega⟩, (1 / 926893)),
    (⟨6, by omega⟩, ⟨0, by omega⟩, (17665 / 990634)),
    (⟨6, by omega⟩, ⟨1, by omega⟩, (21491 / 616215)),
    (⟨6, by omega⟩, ⟨2, by omega⟩, (4343 / 44794)),
    (⟨6, by omega⟩, ⟨3, by omega⟩, (101732 / 526693)),
    (⟨6, by omega⟩, ⟨4, by omega⟩, (2237577377056732254508448 / 6568513388542488916978705)),
    (⟨6, by omega⟩, ⟨5, by omega⟩, (306632 / 968721))
  ]

def sc10_tvhb_f_N5_B : Fin 7 → Fin 7 → ℚ :=
  fun a b => match a.val, b.val with
      | 0, 0 => (17305 / 70457)
      | 1, 0 => (-10618 / 26269) | 1, 1 => (540 / 47341)
      | 2, 0 => (-30973 / 59727) | 2, 1 => (-996 / 80743) | 2, 2 => (205 / 35269)
      | 3, 0 => (-64646 / 99529) | 3, 1 => (2171 / 91043) | 3, 2 => (-3129 / 31508) | 3, 3 => (293 / 47732)
      | 4, 0 => (-76435 / 99779) | 4, 1 => (-662 / 13219) | 4, 2 => (1367 / 24772) | 4, 3 => (-119 / 47148) | 4, 4 => (17 / 66129)
      | 5, 0 => (-8019 / 8912) | 5, 1 => (2983 / 97266) | 5, 2 => (-8439 / 84041) | 5, 3 => (579 / 93352) | 5, 4 => (2 / 78969) | 5, 5 => (14 / 53353)
      | 6, 0 => (-19176 / 26783) | 6, 1 => (-7 / 77443) | 6, 2 => (16330 / 78961) | 6, 3 => (-1153 / 90180) | 6, 4 => (-10 / 56567) | 6, 5 => (5 / 81337) | 6, 6 => (20 / 95373)
      | _, _ => 0

private lemma sc10_tvhb_f_N5_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 7),
      |convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨0, by omega⟩ j -
        ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨0, by omega⟩ r * sc10_tvhb_f_N5_B j r|) ≤
    convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨0, by omega⟩ r * sc10_tvhb_f_N5_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, convexGramMatQ, interpMatQ, sc10_tvhb_f_N5_X, sc10_tvhb_f_N5_G, sc10_tvhb_f_N5_lam, sc10_tvhb_f_N5_B]

private lemma sc10_tvhb_f_N5_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 7),
      |convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨1, by omega⟩ j -
        ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨1, by omega⟩ r * sc10_tvhb_f_N5_B j r|) ≤
    convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨1, by omega⟩ r * sc10_tvhb_f_N5_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, convexGramMatQ, interpMatQ, sc10_tvhb_f_N5_X, sc10_tvhb_f_N5_G, sc10_tvhb_f_N5_lam, sc10_tvhb_f_N5_B]

private lemma sc10_tvhb_f_N5_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 7),
      |convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨2, by omega⟩ j -
        ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨2, by omega⟩ r * sc10_tvhb_f_N5_B j r|) ≤
    convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨2, by omega⟩ r * sc10_tvhb_f_N5_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, convexGramMatQ, interpMatQ, sc10_tvhb_f_N5_X, sc10_tvhb_f_N5_G, sc10_tvhb_f_N5_lam, sc10_tvhb_f_N5_B]

private lemma sc10_tvhb_f_N5_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 7),
      |convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨3, by omega⟩ j -
        ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨3, by omega⟩ r * sc10_tvhb_f_N5_B j r|) ≤
    convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨3, by omega⟩ r * sc10_tvhb_f_N5_B ⟨3, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, convexGramMatQ, interpMatQ, sc10_tvhb_f_N5_X, sc10_tvhb_f_N5_G, sc10_tvhb_f_N5_lam, sc10_tvhb_f_N5_B]

private lemma sc10_tvhb_f_N5_sdd_4 :
    (∑ j ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 7),
      |convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨4, by omega⟩ j -
        ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨4, by omega⟩ r * sc10_tvhb_f_N5_B j r|) ≤
    convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨4, by omega⟩ ⟨4, by omega⟩ -
      ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨4, by omega⟩ r * sc10_tvhb_f_N5_B ⟨4, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, convexGramMatQ, interpMatQ, sc10_tvhb_f_N5_X, sc10_tvhb_f_N5_G, sc10_tvhb_f_N5_lam, sc10_tvhb_f_N5_B]

private lemma sc10_tvhb_f_N5_sdd_5 :
    (∑ j ∈ Finset.univ.erase (⟨5, by omega⟩ : Fin 7),
      |convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨5, by omega⟩ j -
        ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨5, by omega⟩ r * sc10_tvhb_f_N5_B j r|) ≤
    convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨5, by omega⟩ ⟨5, by omega⟩ -
      ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨5, by omega⟩ r * sc10_tvhb_f_N5_B ⟨5, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, convexGramMatQ, interpMatQ, sc10_tvhb_f_N5_X, sc10_tvhb_f_N5_G, sc10_tvhb_f_N5_lam, sc10_tvhb_f_N5_B]

private lemma sc10_tvhb_f_N5_sdd_6 :
    (∑ j ∈ Finset.univ.erase (⟨6, by omega⟩ : Fin 7),
      |convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨6, by omega⟩ j -
        ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨6, by omega⟩ r * sc10_tvhb_f_N5_B j r|) ≤
    convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam ⟨6, by omega⟩ ⟨6, by omega⟩ -
      ∑ r : Fin 7, sc10_tvhb_f_N5_B ⟨6, by omega⟩ r * sc10_tvhb_f_N5_B ⟨6, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, convexGramMatQ, interpMatQ, sc10_tvhb_f_N5_X, sc10_tvhb_f_N5_G, sc10_tvhb_f_N5_lam, sc10_tvhb_f_N5_B]

/-- **Strongly Convex `κ = 10` `TV-HB` `N = 5` (`-37.91%` vs Optimal GD)** on ANY real inner product space `E` and ANY `L > 0`. -/
theorem sc10_tvhb_f_N5_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 6 → E) (x_star : E)
    (hg_star : g x_star = 0)
    (h_interp : ∀ y ∈ Set.range x ∪ {x_star}, ∀ z ∈ Set.range x ∪ {x_star},
      SmoothHypoconvexInterp (((1 / 10) : ℝ) * L) L f g y z)
    (h_hb : IsTVHeavyBall L (fun i : Fin 5 => match i.val with | 0 => ((13922 / 9121) : ℝ) | 1 => ((2547 / 1418) : ℝ) | 2 => ((14201 / 7477) : ℝ) | 3 => ((12851 / 6300) : ℝ) | _ => ((17715 / 9812) : ℝ)) (fun i : Fin 4 => match i.val with | 0 => ((83 / 1252) : ℝ) | 1 => ((1201 / 8914) : ℝ) | 2 => ((1417 / 6691) : ℝ) | _ => ((1261 / 7105) : ℝ)) g x) :
    f (x ⟨5, by omega⟩) - f x_star ≤ ((3392452 / 711338563) : ℝ) * L * ‖x 0 - x_star‖ ^ 2 := by
  let pts : Fin 7 → E := fun i => if h : i.val < 6 then x ⟨i.val, h⟩ else x_star
  let u : Fin 7 → E := fun a =>
    if h : a.val = 0 then x 0 - x_star else (1 / L) • g (x ⟨a.val - 1, by omega⟩)
  have hx0 : pts (0 : Fin 7) - x_star = ∑ a : Fin 7, (sc10_tvhb_f_N5_X (0 : Fin 7) a : ℝ) • u a := by
    rw [Fin.sum_univ_seven]; norm_num [sc10_tvhb_f_N5_X]; simp [pts, u]
  have hx1 : pts (1 : Fin 7) - x_star = ∑ a : Fin 7, (sc10_tvhb_f_N5_X (1 : Fin 7) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : pts (1 : Fin 7) - x_star = u (0 : Fin 7) - ((13922 / 9121) : ℝ) • u (1 : Fin 7) := by
      have hdiv : ((13922 / 9121) : ℝ) / L = ((13922 / 9121) : ℝ) * (1 / L) := by ring
      have hp1 : pts (1 : Fin _) = x 1 := by simp [pts]
      have hu0 : u (0 : Fin _) = x 0 - x_star := by simp [u]
      have hu1 : u (1 : Fin _) = (1 / L) • g (x 0) := by simp [u]
      rw [hp1, hu0, hu1, h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_seven]
    norm_num [sc10_tvhb_f_N5_X]
    module
  have hx2 : pts (2 : Fin 7) - x_star = ∑ a : Fin 7, (sc10_tvhb_f_N5_X (2 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (2 : Fin 7) - x_star =
        (1 + ((83 / 1252) : ℝ)) • (pts (1 : Fin 7) - x_star) -
        ((83 / 1252) : ℝ) • (pts (0 : Fin 7) - x_star) -
        ((2547 / 1418) : ℝ) • u (2 : Fin 7) := by
      have hdiv : ((2547 / 1418) : ℝ) / L = ((2547 / 1418) : ℝ) * (1 / L) := by ring
      have hpk : pts (2 : Fin _) = x 2 := by simp [pts]
      have hpk1 : pts (1 : Fin _) = x 1 := by simp [pts]
      have hpk2 : pts (0 : Fin _) = x 0 := by simp [pts]
      have huk : u (2 : Fin _) = (1 / L) • g (x 1) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_seven]
    norm_num [sc10_tvhb_f_N5_X]
    module
  have hx3 : pts (3 : Fin 7) - x_star = ∑ a : Fin 7, (sc10_tvhb_f_N5_X (3 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 2 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (3 : Fin 7) - x_star =
        (1 + ((1201 / 8914) : ℝ)) • (pts (2 : Fin 7) - x_star) -
        ((1201 / 8914) : ℝ) • (pts (1 : Fin 7) - x_star) -
        ((14201 / 7477) : ℝ) • u (3 : Fin 7) := by
      have hdiv : ((14201 / 7477) : ℝ) / L = ((14201 / 7477) : ℝ) * (1 / L) := by ring
      have hpk : pts (3 : Fin _) = x 3 := by simp [pts]
      have hpk1 : pts (2 : Fin _) = x 2 := by simp [pts]
      have hpk2 : pts (1 : Fin _) = x 1 := by simp [pts]
      have huk : u (3 : Fin _) = (1 / L) • g (x 2) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx2, hx1]; simp_rw [Fin.sum_univ_seven]
    norm_num [sc10_tvhb_f_N5_X]
    module
  have hx4 : pts (4 : Fin 7) - x_star = ∑ a : Fin 7, (sc10_tvhb_f_N5_X (4 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 3 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (4 : Fin 7) - x_star =
        (1 + ((1417 / 6691) : ℝ)) • (pts (3 : Fin 7) - x_star) -
        ((1417 / 6691) : ℝ) • (pts (2 : Fin 7) - x_star) -
        ((12851 / 6300) : ℝ) • u (4 : Fin 7) := by
      have hdiv : ((12851 / 6300) : ℝ) / L = ((12851 / 6300) : ℝ) * (1 / L) := by ring
      have hpk : pts (4 : Fin _) = x 4 := by simp [pts]
      have hpk1 : pts (3 : Fin _) = x 3 := by simp [pts]
      have hpk2 : pts (2 : Fin _) = x 2 := by simp [pts]
      have huk : u (4 : Fin _) = (1 / L) • g (x 3) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx3, hx2]; simp_rw [Fin.sum_univ_seven]
    norm_num [sc10_tvhb_f_N5_X]
    module
  have hx5 : pts (5 : Fin 7) - x_star = ∑ a : Fin 7, (sc10_tvhb_f_N5_X (5 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 4 (by omega) (by omega)
    norm_num at hk
    have hstep : pts (5 : Fin 7) - x_star =
        (1 + ((1261 / 7105) : ℝ)) • (pts (4 : Fin 7) - x_star) -
        ((1261 / 7105) : ℝ) • (pts (3 : Fin 7) - x_star) -
        ((17715 / 9812) : ℝ) • u (5 : Fin 7) := by
      have hdiv : ((17715 / 9812) : ℝ) / L = ((17715 / 9812) : ℝ) * (1 / L) := by ring
      have hpk : pts (5 : Fin _) = x 5 := by simp [pts]
      have hpk1 : pts (4 : Fin _) = x 4 := by simp [pts]
      have hpk2 : pts (3 : Fin _) = x 3 := by simp [pts]
      have huk : u (5 : Fin _) = (1 / L) • g (x 4) := by simp [u]
      rw [hpk, hpk1, hpk2, huk, hk, hdiv, mul_smul]
      module
    rw [hstep, hx4, hx3]; simp_rw [Fin.sum_univ_seven]
    norm_num [sc10_tvhb_f_N5_X]
    module
  have hx6 : pts (6 : Fin 7) - x_star = ∑ a : Fin 7, (sc10_tvhb_f_N5_X (6 : Fin 7) a : ℝ) • u a := by
    rw [Fin.sum_univ_seven]; norm_num [sc10_tvhb_f_N5_X]; simp [pts]
  have hX : ∀ i : Fin 7, pts i - pts (Fin.last 6) = ∑ a : Fin 7, (sc10_tvhb_f_N5_X i a : ℝ) • u a := by
    have hlast : pts (Fin.last 6) = x_star := by simp [pts, Fin.last]
    rw [hlast]
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
    · exact hx5
    · exact hx6
  have hG : ∀ i : Fin 7, (1 / L) • g (pts i) = ∑ a : Fin 7, (sc10_tvhb_f_N5_G i a : ℝ) • u a := by
    intro i
    by_cases hi : i.val < 6
    · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · simp [sc10_tvhb_f_N5_G, pts, u, hi]
      · intro b _ hb
        have hne : b.val ≠ i.val + 1 := fun h => hb (Fin.ext h)
        simp [sc10_tvhb_f_N5_G, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hpt : pts i = x_star := by simp [pts, hi]
      rw [hpt, hg_star, smul_zero]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [sc10_tvhb_f_N5_G, hi]
  have hsdd : ∀ i : Fin 7,
      (∑ j ∈ Finset.univ.erase i,
        |convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam i j -
          ∑ r : Fin 7, sc10_tvhb_f_N5_B i r * sc10_tvhb_f_N5_B j r|) ≤
      convexGramMatQ 5 (1 / 10) (3392452 / 711338563) sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam i i -
        ∑ r : Fin 7, sc10_tvhb_f_N5_B i r * sc10_tvhb_f_N5_B i r := by
    intro i; fin_cases i
    · exact sc10_tvhb_f_N5_sdd_0
    · exact sc10_tvhb_f_N5_sdd_1
    · exact sc10_tvhb_f_N5_sdd_2
    · exact sc10_tvhb_f_N5_sdd_3
    · exact sc10_tvhb_f_N5_sdd_4
    · exact sc10_tvhb_f_N5_sdd_5
    · exact sc10_tvhb_f_N5_sdd_6
  have hlam : ∀ e ∈ sc10_tvhb_f_N5_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [sc10_tvhb_f_N5_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hf_res : ∀ k : Fin 6, convexFResQ 5 sc10_tvhb_f_N5_lam k = 0 := by
    intro k; fin_cases k <;> norm_num [convexFResQ, sc10_tvhb_f_N5_lam]
  have hmem : ∀ i : Fin 7, pts i ∈ Set.range x ∪ {x_star} := by
    intro i; by_cases hi : i.val < 6
    · left; exact ⟨⟨i.val, hi⟩, by simp [pts, hi]⟩
    · right; simp [pts, hi]
  have hres := finite_n_convex_f_from_x (1 / 10) (3392452 / 711338563) (by norm_num)
    sc10_tvhb_f_N5_X sc10_tvhb_f_N5_G sc10_tvhb_f_N5_lam sc10_tvhb_f_N5_B hlam hf_res hsdd hL f g pts u
    (fun i j => by simpa using h_interp (pts i) (hmem i) (pts j) (hmem j))
    hX hG
  simpa [pts, Fin.last] using hres

end NonconvexHBPEP
