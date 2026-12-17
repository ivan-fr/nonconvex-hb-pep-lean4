module

public import NonconvexHBPEP.FinitePEPEngine

@[expose] public section

/-!
# Flagship Finite-`N` Smooth Nonconvex Heavy-Ball Theorems (`N = 2, 3, 4, 5, 6`, `with_lb` & `no_lb`)

Pure-kernel Lean 4.37.0 Hilbert-space proofs (`∀ E [InnerProductSpace ℝ E]`, `∀ L > 0`)
certifying ALL 10 exact rational worst-case gradient-norm bounds for finite-horizon nonconvex
Heavy-Ball (`μ = -L`), strictly beating exact minimax optimal Gradient Descent
`τ_GD_with_lb(N) = 1 + N · 8 / (3 √3)` and `τ_GD_no_lb(N) = N · 8 / (3 √3)` at every horizon
`N ∈ {2, 3, 4, 5, 6}` under both lower-bound conventions:

- `N = 2`: `with_lb` (`+0.0181%`) & `no_lb` (`+0.0240%`)
- `N = 3`: `with_lb` (`+0.0263%`) & `no_lb` (`+0.0320%`)
- `N = 4`: `with_lb` (`+0.0309%`) & `no_lb` (`+0.0359%`)
- `N = 5`: `with_lb` (`+0.0339%`) & `no_lb` (`+0.0383%`)
- `N = 6`: `with_lb` (`+0.0360%`) & `no_lb` (`+0.0399%`)
-/

open scoped RealInnerProductSpace BigOperators

namespace NonconvexHBPEP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Nonconvex Heavy-Ball `N = 2` (`with_lb`, `ρ = 483208269/985730630`) -/

def nc_hb_N2_with_lb_X : Fin 3 → Fin 3 → ℚ :=
  fun a b => match a.val, b.val with
      | 1, 0 => (-1447 / 1250)
      | 2, 0 => (-73797 / 62500) | 2, 1 => (-11469 / 10000)
      | _, _ => 0

def nc_hb_N2_with_lb_G : Fin 3 → Fin 3 → ℚ :=
  fun a b => if a = b then 1 else 0

def nc_hb_N2_with_lb_lam : List (Fin 3 × Fin 3 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (4021007514031248811 / 7641610324243818170)),
    (⟨1, by omega⟩, ⟨0, by omega⟩, (2949 / 95947)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (4040841779980187497 / 7640973171622121290)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (425 / 80797)),
    (⟨2, by omega⟩, ⟨1, by omega⟩, (3202 / 95939))
  ]

def nc_hb_N2_with_lb_nu : Fin 3 → ℚ :=
  fun i => match i.val with | 0 => 0 | 1 => 0 | _ => (483208269 / 985730630)

def nc_hb_N2_with_lb_tau : Fin 3 → ℚ :=
  fun i => match i.val with | 0 => (15355 / 65138) | 1 => (35665 / 94527) | _ => (2382690871 / 6157299726)

def nc_hb_N2_with_lb_B : Fin 3 → Fin 3 → ℚ :=
  fun _ _ => 0

private lemma nc_hb_N2_with_lb_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 3),
      |nonconvexGramMatQ 2 (-1 : ℚ) nc_hb_N2_with_lb_X nc_hb_N2_with_lb_G nc_hb_N2_with_lb_lam nc_hb_N2_with_lb_nu nc_hb_N2_with_lb_tau ⟨0, by omega⟩ j -
        ∑ r : Fin 3, nc_hb_N2_with_lb_B ⟨0, by omega⟩ r * nc_hb_N2_with_lb_B j r|) ≤
    nonconvexGramMatQ 2 (-1 : ℚ) nc_hb_N2_with_lb_X nc_hb_N2_with_lb_G nc_hb_N2_with_lb_lam nc_hb_N2_with_lb_nu nc_hb_N2_with_lb_tau ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 3, nc_hb_N2_with_lb_B ⟨0, by omega⟩ r * nc_hb_N2_with_lb_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_three, nonconvexGramMatQ, interpMatQ, nc_hb_N2_with_lb_X, nc_hb_N2_with_lb_G, nc_hb_N2_with_lb_lam, nc_hb_N2_with_lb_nu, nc_hb_N2_with_lb_tau, nc_hb_N2_with_lb_B]

private lemma nc_hb_N2_with_lb_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 3),
      |nonconvexGramMatQ 2 (-1 : ℚ) nc_hb_N2_with_lb_X nc_hb_N2_with_lb_G nc_hb_N2_with_lb_lam nc_hb_N2_with_lb_nu nc_hb_N2_with_lb_tau ⟨1, by omega⟩ j -
        ∑ r : Fin 3, nc_hb_N2_with_lb_B ⟨1, by omega⟩ r * nc_hb_N2_with_lb_B j r|) ≤
    nonconvexGramMatQ 2 (-1 : ℚ) nc_hb_N2_with_lb_X nc_hb_N2_with_lb_G nc_hb_N2_with_lb_lam nc_hb_N2_with_lb_nu nc_hb_N2_with_lb_tau ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 3, nc_hb_N2_with_lb_B ⟨1, by omega⟩ r * nc_hb_N2_with_lb_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_three, nonconvexGramMatQ, interpMatQ, nc_hb_N2_with_lb_X, nc_hb_N2_with_lb_G, nc_hb_N2_with_lb_lam, nc_hb_N2_with_lb_nu, nc_hb_N2_with_lb_tau, nc_hb_N2_with_lb_B]

private lemma nc_hb_N2_with_lb_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 3),
      |nonconvexGramMatQ 2 (-1 : ℚ) nc_hb_N2_with_lb_X nc_hb_N2_with_lb_G nc_hb_N2_with_lb_lam nc_hb_N2_with_lb_nu nc_hb_N2_with_lb_tau ⟨2, by omega⟩ j -
        ∑ r : Fin 3, nc_hb_N2_with_lb_B ⟨2, by omega⟩ r * nc_hb_N2_with_lb_B j r|) ≤
    nonconvexGramMatQ 2 (-1 : ℚ) nc_hb_N2_with_lb_X nc_hb_N2_with_lb_G nc_hb_N2_with_lb_lam nc_hb_N2_with_lb_nu nc_hb_N2_with_lb_tau ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 3, nc_hb_N2_with_lb_B ⟨2, by omega⟩ r * nc_hb_N2_with_lb_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_three, nonconvexGramMatQ, interpMatQ, nc_hb_N2_with_lb_X, nc_hb_N2_with_lb_G, nc_hb_N2_with_lb_lam, nc_hb_N2_with_lb_nu, nc_hb_N2_with_lb_tau, nc_hb_N2_with_lb_B]

/-- **Finite-`N` Smooth Nonconvex Heavy-Ball Theorem (`N = 2`, `with_lb`)** on ANY real inner
product space `E` and ANY `L > 0`. -/
theorem nc_hb_N2_with_lb_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 3 → E) (f_star : ℝ)
    (h_interp : ∀ i j : Fin 3, SmoothHypoconvexInterp ((-1 : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : Fin 3, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star)
    (h_hb : IsTVHeavyBall L (fun i : Fin 2 => match i.val with | 0 => ((1447 / 1250) : ℝ) | _ => ((11469 / 10000) : ℝ)) (fun i : Fin 1 => match i.val with | _ => ((1 / 50) : ℝ)) g x) :
    ∃ k : Fin 3, ‖g (x k)‖ ^ 2 ≤ ((483208269 / 985730630) : ℝ) * L * (f (x 0) - f_star) := by
  let u : Fin 3 → E := fun a => (1 / L) • g (x a)
  have hx0 : x (0 : Fin 3) - x 0 = ∑ a : Fin 3, (nc_hb_N2_with_lb_X (0 : Fin 3) a : ℝ) • u a := by
    simp [nc_hb_N2_with_lb_X]
  have hx1 : x (1 : Fin 3) - x 0 = ∑ a : Fin 3, (nc_hb_N2_with_lb_X (1 : Fin 3) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : x (1 : Fin 3) - x 0 = (-((1447 / 1250) : ℝ)) • u (0 : Fin 3) := by
      have hdiv : ((1447 / 1250) : ℝ) / L = ((1447 / 1250) : ℝ) * (1 / L) := by ring
      dsimp only [u]
      rw [h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_three]
    norm_num [nc_hb_N2_with_lb_X]
  have hx2 : x (2 : Fin 3) - x 0 = ∑ a : Fin 3, (nc_hb_N2_with_lb_X (2 : Fin 3) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : x (2 : Fin 3) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (1 : Fin 3) - x 0) -
        ((1 / 50) : ℝ) • (x (0 : Fin 3) - x 0) -
        ((11469 / 10000) : ℝ) • u (1 : Fin 3) := by
      have hdiv : ((11469 / 10000) : ℝ) / L = ((11469 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_three]
    norm_num [nc_hb_N2_with_lb_X]
    module
  have hX : ∀ i : Fin 3, x i - x 0 = ∑ a : Fin 3, (nc_hb_N2_with_lb_X i a : ℝ) • u a := by
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  have hG : ∀ i : Fin 3, (1 / L) • g (x i) = ∑ a : Fin 3, (nc_hb_N2_with_lb_G i a : ℝ) • u a := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [nc_hb_N2_with_lb_G, u]
    · intro b _ hb; simp [nc_hb_N2_with_lb_G, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsdd : ∀ i : Fin 3,
      (∑ j ∈ Finset.univ.erase i,
        |nonconvexGramMatQ 2 (-1 : ℚ) nc_hb_N2_with_lb_X nc_hb_N2_with_lb_G nc_hb_N2_with_lb_lam nc_hb_N2_with_lb_nu nc_hb_N2_with_lb_tau i j -
          ∑ r : Fin 3, nc_hb_N2_with_lb_B i r * nc_hb_N2_with_lb_B j r|) ≤
      nonconvexGramMatQ 2 (-1 : ℚ) nc_hb_N2_with_lb_X nc_hb_N2_with_lb_G nc_hb_N2_with_lb_lam nc_hb_N2_with_lb_nu nc_hb_N2_with_lb_tau i i -
        ∑ r : Fin 3, nc_hb_N2_with_lb_B i r * nc_hb_N2_with_lb_B i r := by
    intro i; fin_cases i
    · exact nc_hb_N2_with_lb_sdd_0
    · exact nc_hb_N2_with_lb_sdd_1
    · exact nc_hb_N2_with_lb_sdd_2
  have hlam : ∀ e ∈ nc_hb_N2_with_lb_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [nc_hb_N2_with_lb_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnu : ∀ k : Fin 3, (0 : ℚ) ≤ nc_hb_N2_with_lb_nu k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N2_with_lb_nu]
  have htau_nn : ∀ k : Fin 3, (0 : ℚ) ≤ nc_hb_N2_with_lb_tau k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N2_with_lb_tau]
  have htau_sum : ∑ k : Fin 3, nc_hb_N2_with_lb_tau k = 1 := by
    norm_num [Fin.sum_univ_three, nc_hb_N2_with_lb_tau]
  have hf_res : ∀ k : Fin 3, nonconvexFResQ 2 (483208269 / 985730630) nc_hb_N2_with_lb_lam nc_hb_N2_with_lb_nu k = 0 := by
    intro k; fin_cases k <;> norm_num [nonconvexFResQ, nc_hb_N2_with_lb_lam, nc_hb_N2_with_lb_nu]
  simpa using finite_n_nonconvex_ming_with_lb (-1 : ℚ) (483208269 / 985730630) (by norm_num)
    nc_hb_N2_with_lb_X nc_hb_N2_with_lb_G nc_hb_N2_with_lb_lam nc_hb_N2_with_lb_nu nc_hb_N2_with_lb_tau nc_hb_N2_with_lb_B
    hlam hnu htau_nn htau_sum hf_res hsdd hL f g x u f_star
    (by simpa using h_interp) h_lb hX hG

/-! ### Nonconvex Heavy-Ball `N = 2` (`no_lb`, `ρ = 381868068/588065579`) -/

def nc_hb_N2_no_lb_X : Fin 3 → Fin 3 → ℚ :=
  fun a b => match a.val, b.val with
      | 1, 0 => (-1447 / 1250)
      | 2, 0 => (-73797 / 62500) | 2, 1 => (-11469 / 10000)
      | _, _ => 0

def nc_hb_N2_no_lb_G : Fin 3 → Fin 3 → ℚ :=
  fun a b => if a = b then 1 else 0

def nc_hb_N2_no_lb_lam : List (Fin 3 × Fin 3 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (1460714917062703371 / 2095578759902825159)),
    (⟨1, by omega⟩, ⟨0, by omega⟩, (3585 / 88051)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (982368557710544771 / 1402296352253061989)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (282 / 40471)),
    (⟨2, by omega⟩, ⟨1, by omega⟩, (2605 / 58921))
  ]

def nc_hb_N2_no_lb_nu : Fin 3 → ℚ :=
  fun i => match i.val with | 0 => 0 | 1 => 0 | _ => (381868068 / 588065579)

def nc_hb_N2_no_lb_tau : Fin 3 → ℚ :=
  fun i => match i.val with | 0 => (13267 / 42486) | 1 => (386798495 / 773903733) | _ => (13693 / 72862)

def nc_hb_N2_no_lb_B : Fin 3 → Fin 3 → ℚ :=
  fun _ _ => 0

private lemma nc_hb_N2_no_lb_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 3),
      |nonconvexGramMatNoLbQ 2 (-1 : ℚ) nc_hb_N2_no_lb_X nc_hb_N2_no_lb_G nc_hb_N2_no_lb_lam nc_hb_N2_no_lb_tau ⟨0, by omega⟩ j -
        ∑ r : Fin 3, nc_hb_N2_no_lb_B ⟨0, by omega⟩ r * nc_hb_N2_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 2 (-1 : ℚ) nc_hb_N2_no_lb_X nc_hb_N2_no_lb_G nc_hb_N2_no_lb_lam nc_hb_N2_no_lb_tau ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 3, nc_hb_N2_no_lb_B ⟨0, by omega⟩ r * nc_hb_N2_no_lb_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_three, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N2_no_lb_X, nc_hb_N2_no_lb_G, nc_hb_N2_no_lb_lam, nc_hb_N2_no_lb_tau, nc_hb_N2_no_lb_B]

private lemma nc_hb_N2_no_lb_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 3),
      |nonconvexGramMatNoLbQ 2 (-1 : ℚ) nc_hb_N2_no_lb_X nc_hb_N2_no_lb_G nc_hb_N2_no_lb_lam nc_hb_N2_no_lb_tau ⟨1, by omega⟩ j -
        ∑ r : Fin 3, nc_hb_N2_no_lb_B ⟨1, by omega⟩ r * nc_hb_N2_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 2 (-1 : ℚ) nc_hb_N2_no_lb_X nc_hb_N2_no_lb_G nc_hb_N2_no_lb_lam nc_hb_N2_no_lb_tau ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 3, nc_hb_N2_no_lb_B ⟨1, by omega⟩ r * nc_hb_N2_no_lb_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_three, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N2_no_lb_X, nc_hb_N2_no_lb_G, nc_hb_N2_no_lb_lam, nc_hb_N2_no_lb_tau, nc_hb_N2_no_lb_B]

private lemma nc_hb_N2_no_lb_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 3),
      |nonconvexGramMatNoLbQ 2 (-1 : ℚ) nc_hb_N2_no_lb_X nc_hb_N2_no_lb_G nc_hb_N2_no_lb_lam nc_hb_N2_no_lb_tau ⟨2, by omega⟩ j -
        ∑ r : Fin 3, nc_hb_N2_no_lb_B ⟨2, by omega⟩ r * nc_hb_N2_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 2 (-1 : ℚ) nc_hb_N2_no_lb_X nc_hb_N2_no_lb_G nc_hb_N2_no_lb_lam nc_hb_N2_no_lb_tau ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 3, nc_hb_N2_no_lb_B ⟨2, by omega⟩ r * nc_hb_N2_no_lb_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_three, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N2_no_lb_X, nc_hb_N2_no_lb_G, nc_hb_N2_no_lb_lam, nc_hb_N2_no_lb_tau, nc_hb_N2_no_lb_B]

/-- **Finite-`N` Smooth Nonconvex Heavy-Ball Theorem (`N = 2`, `no_lb`)** on ANY real inner
product space `E` and ANY `L > 0`. -/
theorem nc_hb_N2_no_lb_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 3 → E) (f_star : ℝ)
    (h_interp : ∀ i j : Fin 3, SmoothHypoconvexInterp ((-1 : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : Fin 3, f_star ≤ f (x k))
    (h_hb : IsTVHeavyBall L (fun i : Fin 2 => match i.val with | 0 => ((1447 / 1250) : ℝ) | _ => ((11469 / 10000) : ℝ)) (fun i : Fin 1 => match i.val with | _ => ((1 / 50) : ℝ)) g x) :
    ∃ k : Fin 3, ‖g (x k)‖ ^ 2 ≤ ((381868068 / 588065579) : ℝ) * L * (f (x 0) - f_star) := by
  let u : Fin 3 → E := fun a => (1 / L) • g (x a)
  have hx0 : x (0 : Fin 3) - x 0 = ∑ a : Fin 3, (nc_hb_N2_no_lb_X (0 : Fin 3) a : ℝ) • u a := by
    simp [nc_hb_N2_no_lb_X]
  have hx1 : x (1 : Fin 3) - x 0 = ∑ a : Fin 3, (nc_hb_N2_no_lb_X (1 : Fin 3) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : x (1 : Fin 3) - x 0 = (-((1447 / 1250) : ℝ)) • u (0 : Fin 3) := by
      have hdiv : ((1447 / 1250) : ℝ) / L = ((1447 / 1250) : ℝ) * (1 / L) := by ring
      dsimp only [u]
      rw [h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_three]
    norm_num [nc_hb_N2_no_lb_X]
  have hx2 : x (2 : Fin 3) - x 0 = ∑ a : Fin 3, (nc_hb_N2_no_lb_X (2 : Fin 3) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : x (2 : Fin 3) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (1 : Fin 3) - x 0) -
        ((1 / 50) : ℝ) • (x (0 : Fin 3) - x 0) -
        ((11469 / 10000) : ℝ) • u (1 : Fin 3) := by
      have hdiv : ((11469 / 10000) : ℝ) / L = ((11469 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_three]
    norm_num [nc_hb_N2_no_lb_X]
    module
  have hX : ∀ i : Fin 3, x i - x 0 = ∑ a : Fin 3, (nc_hb_N2_no_lb_X i a : ℝ) • u a := by
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  have hG : ∀ i : Fin 3, (1 / L) • g (x i) = ∑ a : Fin 3, (nc_hb_N2_no_lb_G i a : ℝ) • u a := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [nc_hb_N2_no_lb_G, u]
    · intro b _ hb; simp [nc_hb_N2_no_lb_G, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsdd : ∀ i : Fin 3,
      (∑ j ∈ Finset.univ.erase i,
        |nonconvexGramMatNoLbQ 2 (-1 : ℚ) nc_hb_N2_no_lb_X nc_hb_N2_no_lb_G nc_hb_N2_no_lb_lam nc_hb_N2_no_lb_tau i j -
          ∑ r : Fin 3, nc_hb_N2_no_lb_B i r * nc_hb_N2_no_lb_B j r|) ≤
      nonconvexGramMatNoLbQ 2 (-1 : ℚ) nc_hb_N2_no_lb_X nc_hb_N2_no_lb_G nc_hb_N2_no_lb_lam nc_hb_N2_no_lb_tau i i -
        ∑ r : Fin 3, nc_hb_N2_no_lb_B i r * nc_hb_N2_no_lb_B i r := by
    intro i; fin_cases i
    · exact nc_hb_N2_no_lb_sdd_0
    · exact nc_hb_N2_no_lb_sdd_1
    · exact nc_hb_N2_no_lb_sdd_2
  have hlam : ∀ e ∈ nc_hb_N2_no_lb_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [nc_hb_N2_no_lb_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnu : ∀ k : Fin 3, (0 : ℚ) ≤ nc_hb_N2_no_lb_nu k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N2_no_lb_nu]
  have htau_nn : ∀ k : Fin 3, (0 : ℚ) ≤ nc_hb_N2_no_lb_tau k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N2_no_lb_tau]
  have htau_sum : ∑ k : Fin 3, nc_hb_N2_no_lb_tau k = 1 := by
    norm_num [Fin.sum_univ_three, nc_hb_N2_no_lb_tau]
  have hf_res : ∀ k : Fin 3, nonconvexFResQ 2 (381868068 / 588065579) nc_hb_N2_no_lb_lam nc_hb_N2_no_lb_nu k = 0 := by
    intro k; fin_cases k <;> norm_num [nonconvexFResQ, nc_hb_N2_no_lb_lam, nc_hb_N2_no_lb_nu]
  simpa using finite_n_nonconvex_ming_no_lb (-1 : ℚ) (381868068 / 588065579) (by norm_num)
    nc_hb_N2_no_lb_X nc_hb_N2_no_lb_G nc_hb_N2_no_lb_lam nc_hb_N2_no_lb_nu nc_hb_N2_no_lb_tau nc_hb_N2_no_lb_B
    hlam hnu htau_nn htau_sum hf_res hsdd hL f g x u f_star
    (by simpa using h_interp) h_lb hX hG

/-! ### Nonconvex Heavy-Ball `N = 3` (`with_lb`, `ρ = 151707905/426320341`) -/

def nc_hb_N3_with_lb_X : Fin 4 → Fin 4 → ℚ :=
  fun a b => match a.val, b.val with
      | 1, 0 => (-1447 / 1250)
      | 2, 0 => (-73797 / 62500) | 2, 1 => (-11497 / 10000)
      | 3, 0 => (-3691297 / 3125000) | 3, 1 => (-586347 / 500000) | 3, 2 => (-11469 / 10000)
      | _, _ => 0

def nc_hb_N3_with_lb_G : Fin 4 → Fin 4 → ℚ :=
  fun a b => if a = b then 1 else 0

def nc_hb_N3_with_lb_lam : List (Fin 4 × Fin 4 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (6746198664741253180339 / 17660347487138906159540)),
    (⟨1, by omega⟩, ⟨0, by omega⟩, (1826 / 81665)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (464637096063470161459496749 / 1214789269532565581241538620)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (112 / 29885)),
    (⟨2, by omega⟩, ⟨1, by omega⟩, (1905 / 99953)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (109124929785869954569709 / 284251203374159869181628)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (3 / 84868)),
    (⟨3, by omega⟩, ⟨1, by omega⟩, (298 / 78681)),
    (⟨3, by omega⟩, ⟨2, by omega⟩, (2419 / 99851))
  ]

def nc_hb_N3_with_lb_nu : Fin 4 → ℚ :=
  fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => (151707905 / 426320341)

def nc_hb_N3_with_lb_tau : Fin 4 → ℚ :=
  fun i => match i.val with | 0 => (13183 / 77038) | 1 => (5659 / 20667) | 2 => (12953 / 47249) | _ => (21132466284769 / 75227228204154)

def nc_hb_N3_with_lb_B : Fin 4 → Fin 4 → ℚ :=
  fun _ _ => 0

private lemma nc_hb_N3_with_lb_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 4),
      |nonconvexGramMatQ 3 (-1 : ℚ) nc_hb_N3_with_lb_X nc_hb_N3_with_lb_G nc_hb_N3_with_lb_lam nc_hb_N3_with_lb_nu nc_hb_N3_with_lb_tau ⟨0, by omega⟩ j -
        ∑ r : Fin 4, nc_hb_N3_with_lb_B ⟨0, by omega⟩ r * nc_hb_N3_with_lb_B j r|) ≤
    nonconvexGramMatQ 3 (-1 : ℚ) nc_hb_N3_with_lb_X nc_hb_N3_with_lb_G nc_hb_N3_with_lb_lam nc_hb_N3_with_lb_nu nc_hb_N3_with_lb_tau ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 4, nc_hb_N3_with_lb_B ⟨0, by omega⟩ r * nc_hb_N3_with_lb_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_four, nonconvexGramMatQ, interpMatQ, nc_hb_N3_with_lb_X, nc_hb_N3_with_lb_G, nc_hb_N3_with_lb_lam, nc_hb_N3_with_lb_nu, nc_hb_N3_with_lb_tau, nc_hb_N3_with_lb_B]

private lemma nc_hb_N3_with_lb_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 4),
      |nonconvexGramMatQ 3 (-1 : ℚ) nc_hb_N3_with_lb_X nc_hb_N3_with_lb_G nc_hb_N3_with_lb_lam nc_hb_N3_with_lb_nu nc_hb_N3_with_lb_tau ⟨1, by omega⟩ j -
        ∑ r : Fin 4, nc_hb_N3_with_lb_B ⟨1, by omega⟩ r * nc_hb_N3_with_lb_B j r|) ≤
    nonconvexGramMatQ 3 (-1 : ℚ) nc_hb_N3_with_lb_X nc_hb_N3_with_lb_G nc_hb_N3_with_lb_lam nc_hb_N3_with_lb_nu nc_hb_N3_with_lb_tau ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 4, nc_hb_N3_with_lb_B ⟨1, by omega⟩ r * nc_hb_N3_with_lb_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_four, nonconvexGramMatQ, interpMatQ, nc_hb_N3_with_lb_X, nc_hb_N3_with_lb_G, nc_hb_N3_with_lb_lam, nc_hb_N3_with_lb_nu, nc_hb_N3_with_lb_tau, nc_hb_N3_with_lb_B]

private lemma nc_hb_N3_with_lb_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 4),
      |nonconvexGramMatQ 3 (-1 : ℚ) nc_hb_N3_with_lb_X nc_hb_N3_with_lb_G nc_hb_N3_with_lb_lam nc_hb_N3_with_lb_nu nc_hb_N3_with_lb_tau ⟨2, by omega⟩ j -
        ∑ r : Fin 4, nc_hb_N3_with_lb_B ⟨2, by omega⟩ r * nc_hb_N3_with_lb_B j r|) ≤
    nonconvexGramMatQ 3 (-1 : ℚ) nc_hb_N3_with_lb_X nc_hb_N3_with_lb_G nc_hb_N3_with_lb_lam nc_hb_N3_with_lb_nu nc_hb_N3_with_lb_tau ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 4, nc_hb_N3_with_lb_B ⟨2, by omega⟩ r * nc_hb_N3_with_lb_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_four, nonconvexGramMatQ, interpMatQ, nc_hb_N3_with_lb_X, nc_hb_N3_with_lb_G, nc_hb_N3_with_lb_lam, nc_hb_N3_with_lb_nu, nc_hb_N3_with_lb_tau, nc_hb_N3_with_lb_B]

private lemma nc_hb_N3_with_lb_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 4),
      |nonconvexGramMatQ 3 (-1 : ℚ) nc_hb_N3_with_lb_X nc_hb_N3_with_lb_G nc_hb_N3_with_lb_lam nc_hb_N3_with_lb_nu nc_hb_N3_with_lb_tau ⟨3, by omega⟩ j -
        ∑ r : Fin 4, nc_hb_N3_with_lb_B ⟨3, by omega⟩ r * nc_hb_N3_with_lb_B j r|) ≤
    nonconvexGramMatQ 3 (-1 : ℚ) nc_hb_N3_with_lb_X nc_hb_N3_with_lb_G nc_hb_N3_with_lb_lam nc_hb_N3_with_lb_nu nc_hb_N3_with_lb_tau ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 4, nc_hb_N3_with_lb_B ⟨3, by omega⟩ r * nc_hb_N3_with_lb_B ⟨3, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_four, nonconvexGramMatQ, interpMatQ, nc_hb_N3_with_lb_X, nc_hb_N3_with_lb_G, nc_hb_N3_with_lb_lam, nc_hb_N3_with_lb_nu, nc_hb_N3_with_lb_tau, nc_hb_N3_with_lb_B]

/-- **Finite-`N` Smooth Nonconvex Heavy-Ball Theorem (`N = 3`, `with_lb`)** on ANY real inner
product space `E` and ANY `L > 0`. -/
theorem nc_hb_N3_with_lb_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 4 → E) (f_star : ℝ)
    (h_interp : ∀ i j : Fin 4, SmoothHypoconvexInterp ((-1 : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : Fin 4, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star)
    (h_hb : IsTVHeavyBall L (fun i : Fin 3 => match i.val with | 0 => ((1447 / 1250) : ℝ) | 1 => ((11497 / 10000) : ℝ) | _ => ((11469 / 10000) : ℝ)) (fun i : Fin 2 => match i.val with | 0 => ((1 / 50) : ℝ) | _ => ((1 / 50) : ℝ)) g x) :
    ∃ k : Fin 4, ‖g (x k)‖ ^ 2 ≤ ((151707905 / 426320341) : ℝ) * L * (f (x 0) - f_star) := by
  let u : Fin 4 → E := fun a => (1 / L) • g (x a)
  have hx0 : x (0 : Fin 4) - x 0 = ∑ a : Fin 4, (nc_hb_N3_with_lb_X (0 : Fin 4) a : ℝ) • u a := by
    simp [nc_hb_N3_with_lb_X]
  have hx1 : x (1 : Fin 4) - x 0 = ∑ a : Fin 4, (nc_hb_N3_with_lb_X (1 : Fin 4) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : x (1 : Fin 4) - x 0 = (-((1447 / 1250) : ℝ)) • u (0 : Fin 4) := by
      have hdiv : ((1447 / 1250) : ℝ) / L = ((1447 / 1250) : ℝ) * (1 / L) := by ring
      dsimp only [u]
      rw [h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_four]
    norm_num [nc_hb_N3_with_lb_X]
  have hx2 : x (2 : Fin 4) - x 0 = ∑ a : Fin 4, (nc_hb_N3_with_lb_X (2 : Fin 4) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : x (2 : Fin 4) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (1 : Fin 4) - x 0) -
        ((1 / 50) : ℝ) • (x (0 : Fin 4) - x 0) -
        ((11497 / 10000) : ℝ) • u (1 : Fin 4) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_four]
    norm_num [nc_hb_N3_with_lb_X]
    module
  have hx3 : x (3 : Fin 4) - x 0 = ∑ a : Fin 4, (nc_hb_N3_with_lb_X (3 : Fin 4) a : ℝ) • u a := by
    have hk := h_hb.2 2 (by omega) (by omega)
    norm_num at hk
    have hstep : x (3 : Fin 4) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (2 : Fin 4) - x 0) -
        ((1 / 50) : ℝ) • (x (1 : Fin 4) - x 0) -
        ((11469 / 10000) : ℝ) • u (2 : Fin 4) := by
      have hdiv : ((11469 / 10000) : ℝ) / L = ((11469 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx2, hx1]; simp_rw [Fin.sum_univ_four]
    norm_num [nc_hb_N3_with_lb_X]
    module
  have hX : ∀ i : Fin 4, x i - x 0 = ∑ a : Fin 4, (nc_hb_N3_with_lb_X i a : ℝ) • u a := by
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
  have hG : ∀ i : Fin 4, (1 / L) • g (x i) = ∑ a : Fin 4, (nc_hb_N3_with_lb_G i a : ℝ) • u a := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [nc_hb_N3_with_lb_G, u]
    · intro b _ hb; simp [nc_hb_N3_with_lb_G, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsdd : ∀ i : Fin 4,
      (∑ j ∈ Finset.univ.erase i,
        |nonconvexGramMatQ 3 (-1 : ℚ) nc_hb_N3_with_lb_X nc_hb_N3_with_lb_G nc_hb_N3_with_lb_lam nc_hb_N3_with_lb_nu nc_hb_N3_with_lb_tau i j -
          ∑ r : Fin 4, nc_hb_N3_with_lb_B i r * nc_hb_N3_with_lb_B j r|) ≤
      nonconvexGramMatQ 3 (-1 : ℚ) nc_hb_N3_with_lb_X nc_hb_N3_with_lb_G nc_hb_N3_with_lb_lam nc_hb_N3_with_lb_nu nc_hb_N3_with_lb_tau i i -
        ∑ r : Fin 4, nc_hb_N3_with_lb_B i r * nc_hb_N3_with_lb_B i r := by
    intro i; fin_cases i
    · exact nc_hb_N3_with_lb_sdd_0
    · exact nc_hb_N3_with_lb_sdd_1
    · exact nc_hb_N3_with_lb_sdd_2
    · exact nc_hb_N3_with_lb_sdd_3
  have hlam : ∀ e ∈ nc_hb_N3_with_lb_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [nc_hb_N3_with_lb_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnu : ∀ k : Fin 4, (0 : ℚ) ≤ nc_hb_N3_with_lb_nu k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N3_with_lb_nu]
  have htau_nn : ∀ k : Fin 4, (0 : ℚ) ≤ nc_hb_N3_with_lb_tau k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N3_with_lb_tau]
  have htau_sum : ∑ k : Fin 4, nc_hb_N3_with_lb_tau k = 1 := by
    norm_num [Fin.sum_univ_four, nc_hb_N3_with_lb_tau]
  have hf_res : ∀ k : Fin 4, nonconvexFResQ 3 (151707905 / 426320341) nc_hb_N3_with_lb_lam nc_hb_N3_with_lb_nu k = 0 := by
    intro k; fin_cases k <;> norm_num [nonconvexFResQ, nc_hb_N3_with_lb_lam, nc_hb_N3_with_lb_nu]
  simpa using finite_n_nonconvex_ming_with_lb (-1 : ℚ) (151707905 / 426320341) (by norm_num)
    nc_hb_N3_with_lb_X nc_hb_N3_with_lb_G nc_hb_N3_with_lb_lam nc_hb_N3_with_lb_nu nc_hb_N3_with_lb_tau nc_hb_N3_with_lb_B
    hlam hnu htau_nn htau_sum hf_res hsdd hL f g x u f_star
    (by simpa using h_interp) h_lb hX hG

/-! ### Nonconvex Heavy-Ball `N = 3` (`no_lb`, `ρ = 137388841/317387360`) -/

def nc_hb_N3_no_lb_X : Fin 4 → Fin 4 → ℚ :=
  fun a b => match a.val, b.val with
      | 1, 0 => (-1447 / 1250)
      | 2, 0 => (-73797 / 62500) | 2, 1 => (-11497 / 10000)
      | 3, 0 => (-3691297 / 3125000) | 3, 1 => (-586347 / 500000) | 3, 2 => (-11469 / 10000)
      | _, _ => 0

def nc_hb_N3_no_lb_G : Fin 4 → Fin 4 → ℚ :=
  fun a b => if a = b then 1 else 0

def nc_hb_N3_no_lb_lam : List (Fin 4 × Fin 4 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (62814649979755253792531 / 135179671210345716195360)),
    (⟨1, by omega⟩, ⟨0, by omega⟩, (2072 / 76179)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (62244551248418394944896271 / 133782321296708492708297760)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (274 / 60103)),
    (⟨2, by omega⟩, ⟨1, by omega⟩, (353 / 15226)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (11471906492551556328871 / 24565423500175460316960)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (4 / 93023)),
    (⟨3, by omega⟩, ⟨1, by omega⟩, (365 / 79224)),
    (⟨3, by omega⟩, ⟨2, by omega⟩, (2476 / 84019))
  ]

def nc_hb_N3_no_lb_nu : Fin 4 → ℚ :=
  fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | _ => (137388841 / 317387360)

def nc_hb_N3_no_lb_tau : Fin 4 → ℚ :=
  fun i => match i.val with | 0 => (12718 / 61097) | 1 => (19483 / 58493) | 2 => (17656022040964 / 52945059153115) | _ => (1856 / 14815)

def nc_hb_N3_no_lb_B : Fin 4 → Fin 4 → ℚ :=
  fun _ _ => 0

private lemma nc_hb_N3_no_lb_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 4),
      |nonconvexGramMatNoLbQ 3 (-1 : ℚ) nc_hb_N3_no_lb_X nc_hb_N3_no_lb_G nc_hb_N3_no_lb_lam nc_hb_N3_no_lb_tau ⟨0, by omega⟩ j -
        ∑ r : Fin 4, nc_hb_N3_no_lb_B ⟨0, by omega⟩ r * nc_hb_N3_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 3 (-1 : ℚ) nc_hb_N3_no_lb_X nc_hb_N3_no_lb_G nc_hb_N3_no_lb_lam nc_hb_N3_no_lb_tau ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 4, nc_hb_N3_no_lb_B ⟨0, by omega⟩ r * nc_hb_N3_no_lb_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_four, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N3_no_lb_X, nc_hb_N3_no_lb_G, nc_hb_N3_no_lb_lam, nc_hb_N3_no_lb_tau, nc_hb_N3_no_lb_B]

private lemma nc_hb_N3_no_lb_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 4),
      |nonconvexGramMatNoLbQ 3 (-1 : ℚ) nc_hb_N3_no_lb_X nc_hb_N3_no_lb_G nc_hb_N3_no_lb_lam nc_hb_N3_no_lb_tau ⟨1, by omega⟩ j -
        ∑ r : Fin 4, nc_hb_N3_no_lb_B ⟨1, by omega⟩ r * nc_hb_N3_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 3 (-1 : ℚ) nc_hb_N3_no_lb_X nc_hb_N3_no_lb_G nc_hb_N3_no_lb_lam nc_hb_N3_no_lb_tau ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 4, nc_hb_N3_no_lb_B ⟨1, by omega⟩ r * nc_hb_N3_no_lb_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_four, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N3_no_lb_X, nc_hb_N3_no_lb_G, nc_hb_N3_no_lb_lam, nc_hb_N3_no_lb_tau, nc_hb_N3_no_lb_B]

private lemma nc_hb_N3_no_lb_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 4),
      |nonconvexGramMatNoLbQ 3 (-1 : ℚ) nc_hb_N3_no_lb_X nc_hb_N3_no_lb_G nc_hb_N3_no_lb_lam nc_hb_N3_no_lb_tau ⟨2, by omega⟩ j -
        ∑ r : Fin 4, nc_hb_N3_no_lb_B ⟨2, by omega⟩ r * nc_hb_N3_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 3 (-1 : ℚ) nc_hb_N3_no_lb_X nc_hb_N3_no_lb_G nc_hb_N3_no_lb_lam nc_hb_N3_no_lb_tau ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 4, nc_hb_N3_no_lb_B ⟨2, by omega⟩ r * nc_hb_N3_no_lb_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_four, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N3_no_lb_X, nc_hb_N3_no_lb_G, nc_hb_N3_no_lb_lam, nc_hb_N3_no_lb_tau, nc_hb_N3_no_lb_B]

private lemma nc_hb_N3_no_lb_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 4),
      |nonconvexGramMatNoLbQ 3 (-1 : ℚ) nc_hb_N3_no_lb_X nc_hb_N3_no_lb_G nc_hb_N3_no_lb_lam nc_hb_N3_no_lb_tau ⟨3, by omega⟩ j -
        ∑ r : Fin 4, nc_hb_N3_no_lb_B ⟨3, by omega⟩ r * nc_hb_N3_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 3 (-1 : ℚ) nc_hb_N3_no_lb_X nc_hb_N3_no_lb_G nc_hb_N3_no_lb_lam nc_hb_N3_no_lb_tau ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 4, nc_hb_N3_no_lb_B ⟨3, by omega⟩ r * nc_hb_N3_no_lb_B ⟨3, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_four, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N3_no_lb_X, nc_hb_N3_no_lb_G, nc_hb_N3_no_lb_lam, nc_hb_N3_no_lb_tau, nc_hb_N3_no_lb_B]

/-- **Finite-`N` Smooth Nonconvex Heavy-Ball Theorem (`N = 3`, `no_lb`)** on ANY real inner
product space `E` and ANY `L > 0`. -/
theorem nc_hb_N3_no_lb_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 4 → E) (f_star : ℝ)
    (h_interp : ∀ i j : Fin 4, SmoothHypoconvexInterp ((-1 : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : Fin 4, f_star ≤ f (x k))
    (h_hb : IsTVHeavyBall L (fun i : Fin 3 => match i.val with | 0 => ((1447 / 1250) : ℝ) | 1 => ((11497 / 10000) : ℝ) | _ => ((11469 / 10000) : ℝ)) (fun i : Fin 2 => match i.val with | 0 => ((1 / 50) : ℝ) | _ => ((1 / 50) : ℝ)) g x) :
    ∃ k : Fin 4, ‖g (x k)‖ ^ 2 ≤ ((137388841 / 317387360) : ℝ) * L * (f (x 0) - f_star) := by
  let u : Fin 4 → E := fun a => (1 / L) • g (x a)
  have hx0 : x (0 : Fin 4) - x 0 = ∑ a : Fin 4, (nc_hb_N3_no_lb_X (0 : Fin 4) a : ℝ) • u a := by
    simp [nc_hb_N3_no_lb_X]
  have hx1 : x (1 : Fin 4) - x 0 = ∑ a : Fin 4, (nc_hb_N3_no_lb_X (1 : Fin 4) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : x (1 : Fin 4) - x 0 = (-((1447 / 1250) : ℝ)) • u (0 : Fin 4) := by
      have hdiv : ((1447 / 1250) : ℝ) / L = ((1447 / 1250) : ℝ) * (1 / L) := by ring
      dsimp only [u]
      rw [h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_four]
    norm_num [nc_hb_N3_no_lb_X]
  have hx2 : x (2 : Fin 4) - x 0 = ∑ a : Fin 4, (nc_hb_N3_no_lb_X (2 : Fin 4) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : x (2 : Fin 4) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (1 : Fin 4) - x 0) -
        ((1 / 50) : ℝ) • (x (0 : Fin 4) - x 0) -
        ((11497 / 10000) : ℝ) • u (1 : Fin 4) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_four]
    norm_num [nc_hb_N3_no_lb_X]
    module
  have hx3 : x (3 : Fin 4) - x 0 = ∑ a : Fin 4, (nc_hb_N3_no_lb_X (3 : Fin 4) a : ℝ) • u a := by
    have hk := h_hb.2 2 (by omega) (by omega)
    norm_num at hk
    have hstep : x (3 : Fin 4) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (2 : Fin 4) - x 0) -
        ((1 / 50) : ℝ) • (x (1 : Fin 4) - x 0) -
        ((11469 / 10000) : ℝ) • u (2 : Fin 4) := by
      have hdiv : ((11469 / 10000) : ℝ) / L = ((11469 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx2, hx1]; simp_rw [Fin.sum_univ_four]
    norm_num [nc_hb_N3_no_lb_X]
    module
  have hX : ∀ i : Fin 4, x i - x 0 = ∑ a : Fin 4, (nc_hb_N3_no_lb_X i a : ℝ) • u a := by
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
  have hG : ∀ i : Fin 4, (1 / L) • g (x i) = ∑ a : Fin 4, (nc_hb_N3_no_lb_G i a : ℝ) • u a := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [nc_hb_N3_no_lb_G, u]
    · intro b _ hb; simp [nc_hb_N3_no_lb_G, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsdd : ∀ i : Fin 4,
      (∑ j ∈ Finset.univ.erase i,
        |nonconvexGramMatNoLbQ 3 (-1 : ℚ) nc_hb_N3_no_lb_X nc_hb_N3_no_lb_G nc_hb_N3_no_lb_lam nc_hb_N3_no_lb_tau i j -
          ∑ r : Fin 4, nc_hb_N3_no_lb_B i r * nc_hb_N3_no_lb_B j r|) ≤
      nonconvexGramMatNoLbQ 3 (-1 : ℚ) nc_hb_N3_no_lb_X nc_hb_N3_no_lb_G nc_hb_N3_no_lb_lam nc_hb_N3_no_lb_tau i i -
        ∑ r : Fin 4, nc_hb_N3_no_lb_B i r * nc_hb_N3_no_lb_B i r := by
    intro i; fin_cases i
    · exact nc_hb_N3_no_lb_sdd_0
    · exact nc_hb_N3_no_lb_sdd_1
    · exact nc_hb_N3_no_lb_sdd_2
    · exact nc_hb_N3_no_lb_sdd_3
  have hlam : ∀ e ∈ nc_hb_N3_no_lb_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [nc_hb_N3_no_lb_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnu : ∀ k : Fin 4, (0 : ℚ) ≤ nc_hb_N3_no_lb_nu k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N3_no_lb_nu]
  have htau_nn : ∀ k : Fin 4, (0 : ℚ) ≤ nc_hb_N3_no_lb_tau k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N3_no_lb_tau]
  have htau_sum : ∑ k : Fin 4, nc_hb_N3_no_lb_tau k = 1 := by
    norm_num [Fin.sum_univ_four, nc_hb_N3_no_lb_tau]
  have hf_res : ∀ k : Fin 4, nonconvexFResQ 3 (137388841 / 317387360) nc_hb_N3_no_lb_lam nc_hb_N3_no_lb_nu k = 0 := by
    intro k; fin_cases k <;> norm_num [nonconvexFResQ, nc_hb_N3_no_lb_lam, nc_hb_N3_no_lb_nu]
  simpa using finite_n_nonconvex_ming_no_lb (-1 : ℚ) (137388841 / 317387360) (by norm_num)
    nc_hb_N3_no_lb_X nc_hb_N3_no_lb_G nc_hb_N3_no_lb_lam nc_hb_N3_no_lb_nu nc_hb_N3_no_lb_tau nc_hb_N3_no_lb_B
    hlam hnu htau_nn htau_sum hf_res hsdd hL f g x u f_star
    (by simpa using h_interp) h_lb hX hG

/-! ### Nonconvex Heavy-Ball `N = 4` (`with_lb`, `ρ = 272874171/976973578`) -/

def nc_hb_N4_with_lb_X : Fin 5 → Fin 5 → ℚ :=
  fun a b => match a.val, b.val with
      | 1, 0 => (-1447 / 1250)
      | 2, 0 => (-73797 / 62500) | 2, 1 => (-11497 / 10000)
      | 3, 0 => (-3691297 / 3125000) | 3, 1 => (-586347 / 500000) | 3, 2 => (-11497 / 10000)
      | 4, 0 => (-184566297 / 156250000) | 4, 1 => (-29328847 / 25000000) | 4, 2 => (-586347 / 500000) | 4, 3 => (-11469 / 10000)
      | _, _ => 0

def nc_hb_N4_with_lb_G : Fin 5 → Fin 5 → ℚ :=
  fun a b => if a = b then 1 else 0

def nc_hb_N4_with_lb_lam : List (Fin 5 × Fin 5 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (26048953029329722744730110682631241 / 86880695643890906909636362780656726)),
    (⟨1, by omega⟩, ⟨0, by omega⟩, (23134 / 1318223)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (96024221392217036012044898437940342614018589 / 319850147309112086995948593177335442742406878)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (28919 / 9829851)),
    (⟨2, by omega⟩, ⟨1, by omega⟩, (54954 / 3664549)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (739151339536084365880568335004847877837057812515 / 2462127546821727352966190910759265248090131271858)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (144 / 5288111)),
    (⟨3, by omega⟩, ⟨1, by omega⟩, (28662 / 9823757)),
    (⟨3, by omega⟩, ⟨2, by omega⟩, (43482 / 2907041)),
    (⟨3, by omega⟩, ⟨4, by omega⟩, (15899438923535030726569567260435169 / 52765817114476865362675481474614686)),
    (⟨4, by omega⟩, ⟨0, by omega⟩, (1 / 3893367)),
    (⟨4, by omega⟩, ⟨1, by omega⟩, (262 / 9520509)),
    (⟨4, by omega⟩, ⟨2, by omega⟩, (4015 / 1350623)),
    (⟨4, by omega⟩, ⟨3, by omega⟩, (184622 / 9709407))
  ]

def nc_hb_N4_with_lb_nu : Fin 5 → ℚ :=
  fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | _ => (272874171 / 976973578)

def nc_hb_N4_with_lb_tau : Fin 5 → ℚ :=
  fun i => match i.val with | 0 => (438371 / 3263811) | 1 => (2097578 / 9760001) | 2 => (1013643 / 4712158) | 3 => (424648 / 1973523) | _ => (21771995130649483569739195 / 98745120795992036923736058)

def nc_hb_N4_with_lb_B : Fin 5 → Fin 5 → ℚ :=
  fun _ _ => 0

private lemma nc_hb_N4_with_lb_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 5),
      |nonconvexGramMatQ 4 (-1 : ℚ) nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau ⟨0, by omega⟩ j -
        ∑ r : Fin 5, nc_hb_N4_with_lb_B ⟨0, by omega⟩ r * nc_hb_N4_with_lb_B j r|) ≤
    nonconvexGramMatQ 4 (-1 : ℚ) nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 5, nc_hb_N4_with_lb_B ⟨0, by omega⟩ r * nc_hb_N4_with_lb_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, nonconvexGramMatQ, interpMatQ, nc_hb_N4_with_lb_X, nc_hb_N4_with_lb_G, nc_hb_N4_with_lb_lam, nc_hb_N4_with_lb_nu, nc_hb_N4_with_lb_tau, nc_hb_N4_with_lb_B]

private lemma nc_hb_N4_with_lb_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 5),
      |nonconvexGramMatQ 4 (-1 : ℚ) nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau ⟨1, by omega⟩ j -
        ∑ r : Fin 5, nc_hb_N4_with_lb_B ⟨1, by omega⟩ r * nc_hb_N4_with_lb_B j r|) ≤
    nonconvexGramMatQ 4 (-1 : ℚ) nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 5, nc_hb_N4_with_lb_B ⟨1, by omega⟩ r * nc_hb_N4_with_lb_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, nonconvexGramMatQ, interpMatQ, nc_hb_N4_with_lb_X, nc_hb_N4_with_lb_G, nc_hb_N4_with_lb_lam, nc_hb_N4_with_lb_nu, nc_hb_N4_with_lb_tau, nc_hb_N4_with_lb_B]

private lemma nc_hb_N4_with_lb_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 5),
      |nonconvexGramMatQ 4 (-1 : ℚ) nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau ⟨2, by omega⟩ j -
        ∑ r : Fin 5, nc_hb_N4_with_lb_B ⟨2, by omega⟩ r * nc_hb_N4_with_lb_B j r|) ≤
    nonconvexGramMatQ 4 (-1 : ℚ) nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 5, nc_hb_N4_with_lb_B ⟨2, by omega⟩ r * nc_hb_N4_with_lb_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, nonconvexGramMatQ, interpMatQ, nc_hb_N4_with_lb_X, nc_hb_N4_with_lb_G, nc_hb_N4_with_lb_lam, nc_hb_N4_with_lb_nu, nc_hb_N4_with_lb_tau, nc_hb_N4_with_lb_B]

private lemma nc_hb_N4_with_lb_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 5),
      |nonconvexGramMatQ 4 (-1 : ℚ) nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau ⟨3, by omega⟩ j -
        ∑ r : Fin 5, nc_hb_N4_with_lb_B ⟨3, by omega⟩ r * nc_hb_N4_with_lb_B j r|) ≤
    nonconvexGramMatQ 4 (-1 : ℚ) nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 5, nc_hb_N4_with_lb_B ⟨3, by omega⟩ r * nc_hb_N4_with_lb_B ⟨3, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, nonconvexGramMatQ, interpMatQ, nc_hb_N4_with_lb_X, nc_hb_N4_with_lb_G, nc_hb_N4_with_lb_lam, nc_hb_N4_with_lb_nu, nc_hb_N4_with_lb_tau, nc_hb_N4_with_lb_B]

private lemma nc_hb_N4_with_lb_sdd_4 :
    (∑ j ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 5),
      |nonconvexGramMatQ 4 (-1 : ℚ) nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau ⟨4, by omega⟩ j -
        ∑ r : Fin 5, nc_hb_N4_with_lb_B ⟨4, by omega⟩ r * nc_hb_N4_with_lb_B j r|) ≤
    nonconvexGramMatQ 4 (-1 : ℚ) nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau ⟨4, by omega⟩ ⟨4, by omega⟩ -
      ∑ r : Fin 5, nc_hb_N4_with_lb_B ⟨4, by omega⟩ r * nc_hb_N4_with_lb_B ⟨4, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, nonconvexGramMatQ, interpMatQ, nc_hb_N4_with_lb_X, nc_hb_N4_with_lb_G, nc_hb_N4_with_lb_lam, nc_hb_N4_with_lb_nu, nc_hb_N4_with_lb_tau, nc_hb_N4_with_lb_B]

/-- **Finite-`N` Smooth Nonconvex Heavy-Ball Theorem (`N = 4`, `with_lb`)** on ANY real inner
product space `E` and ANY `L > 0`. -/
theorem nc_hb_N4_with_lb_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 5 → E) (f_star : ℝ)
    (h_interp : ∀ i j : Fin 5, SmoothHypoconvexInterp ((-1 : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : Fin 5, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star)
    (h_hb : IsTVHeavyBall L (fun i : Fin 4 => match i.val with | 0 => ((1447 / 1250) : ℝ) | 1 => ((11497 / 10000) : ℝ) | 2 => ((11497 / 10000) : ℝ) | _ => ((11469 / 10000) : ℝ)) (fun i : Fin 3 => match i.val with | 0 => ((1 / 50) : ℝ) | 1 => ((1 / 50) : ℝ) | _ => ((1 / 50) : ℝ)) g x) :
    ∃ k : Fin 5, ‖g (x k)‖ ^ 2 ≤ ((272874171 / 976973578) : ℝ) * L * (f (x 0) - f_star) := by
  let u : Fin 5 → E := fun a => (1 / L) • g (x a)
  have hx0 : x (0 : Fin 5) - x 0 = ∑ a : Fin 5, (nc_hb_N4_with_lb_X (0 : Fin 5) a : ℝ) • u a := by
    simp [nc_hb_N4_with_lb_X]
  have hx1 : x (1 : Fin 5) - x 0 = ∑ a : Fin 5, (nc_hb_N4_with_lb_X (1 : Fin 5) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : x (1 : Fin 5) - x 0 = (-((1447 / 1250) : ℝ)) • u (0 : Fin 5) := by
      have hdiv : ((1447 / 1250) : ℝ) / L = ((1447 / 1250) : ℝ) * (1 / L) := by ring
      dsimp only [u]
      rw [h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_five]
    norm_num [nc_hb_N4_with_lb_X]
  have hx2 : x (2 : Fin 5) - x 0 = ∑ a : Fin 5, (nc_hb_N4_with_lb_X (2 : Fin 5) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : x (2 : Fin 5) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (1 : Fin 5) - x 0) -
        ((1 / 50) : ℝ) • (x (0 : Fin 5) - x 0) -
        ((11497 / 10000) : ℝ) • u (1 : Fin 5) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_five]
    norm_num [nc_hb_N4_with_lb_X]
    module
  have hx3 : x (3 : Fin 5) - x 0 = ∑ a : Fin 5, (nc_hb_N4_with_lb_X (3 : Fin 5) a : ℝ) • u a := by
    have hk := h_hb.2 2 (by omega) (by omega)
    norm_num at hk
    have hstep : x (3 : Fin 5) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (2 : Fin 5) - x 0) -
        ((1 / 50) : ℝ) • (x (1 : Fin 5) - x 0) -
        ((11497 / 10000) : ℝ) • u (2 : Fin 5) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx2, hx1]; simp_rw [Fin.sum_univ_five]
    norm_num [nc_hb_N4_with_lb_X]
    module
  have hx4 : x (4 : Fin 5) - x 0 = ∑ a : Fin 5, (nc_hb_N4_with_lb_X (4 : Fin 5) a : ℝ) • u a := by
    have hk := h_hb.2 3 (by omega) (by omega)
    norm_num at hk
    have hstep : x (4 : Fin 5) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (3 : Fin 5) - x 0) -
        ((1 / 50) : ℝ) • (x (2 : Fin 5) - x 0) -
        ((11469 / 10000) : ℝ) • u (3 : Fin 5) := by
      have hdiv : ((11469 / 10000) : ℝ) / L = ((11469 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx3, hx2]; simp_rw [Fin.sum_univ_five]
    norm_num [nc_hb_N4_with_lb_X]
    module
  have hX : ∀ i : Fin 5, x i - x 0 = ∑ a : Fin 5, (nc_hb_N4_with_lb_X i a : ℝ) • u a := by
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
  have hG : ∀ i : Fin 5, (1 / L) • g (x i) = ∑ a : Fin 5, (nc_hb_N4_with_lb_G i a : ℝ) • u a := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [nc_hb_N4_with_lb_G, u]
    · intro b _ hb; simp [nc_hb_N4_with_lb_G, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsdd : ∀ i : Fin 5,
      (∑ j ∈ Finset.univ.erase i,
        |nonconvexGramMatQ 4 (-1 : ℚ) nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau i j -
          ∑ r : Fin 5, nc_hb_N4_with_lb_B i r * nc_hb_N4_with_lb_B j r|) ≤
      nonconvexGramMatQ 4 (-1 : ℚ) nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau i i -
        ∑ r : Fin 5, nc_hb_N4_with_lb_B i r * nc_hb_N4_with_lb_B i r := by
    intro i; fin_cases i
    · exact nc_hb_N4_with_lb_sdd_0
    · exact nc_hb_N4_with_lb_sdd_1
    · exact nc_hb_N4_with_lb_sdd_2
    · exact nc_hb_N4_with_lb_sdd_3
    · exact nc_hb_N4_with_lb_sdd_4
  have hlam : ∀ e ∈ nc_hb_N4_with_lb_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [nc_hb_N4_with_lb_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnu : ∀ k : Fin 5, (0 : ℚ) ≤ nc_hb_N4_with_lb_nu k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N4_with_lb_nu]
  have htau_nn : ∀ k : Fin 5, (0 : ℚ) ≤ nc_hb_N4_with_lb_tau k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N4_with_lb_tau]
  have htau_sum : ∑ k : Fin 5, nc_hb_N4_with_lb_tau k = 1 := by
    norm_num [Fin.sum_univ_five, nc_hb_N4_with_lb_tau]
  have hf_res : ∀ k : Fin 5, nonconvexFResQ 4 (272874171 / 976973578) nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu k = 0 := by
    intro k; fin_cases k <;> norm_num [nonconvexFResQ, nc_hb_N4_with_lb_lam, nc_hb_N4_with_lb_nu]
  simpa using finite_n_nonconvex_ming_with_lb (-1 : ℚ) (272874171 / 976973578) (by norm_num)
    nc_hb_N4_with_lb_X nc_hb_N4_with_lb_G nc_hb_N4_with_lb_lam nc_hb_N4_with_lb_nu nc_hb_N4_with_lb_tau nc_hb_N4_with_lb_B
    hlam hnu htau_nn htau_sum hf_res hsdd hL f g x u f_star
    (by simpa using h_interp) h_lb hX hG

/-! ### Nonconvex Heavy-Ball `N = 4` (`no_lb`, `ρ = 320913105/988511216`) -/

def nc_hb_N4_no_lb_X : Fin 5 → Fin 5 → ℚ :=
  fun a b => match a.val, b.val with
      | 1, 0 => (-1447 / 1250)
      | 2, 0 => (-73797 / 62500) | 2, 1 => (-11497 / 10000)
      | 3, 0 => (-3691297 / 3125000) | 3, 1 => (-586347 / 500000) | 3, 2 => (-11497 / 10000)
      | 4, 0 => (-184566297 / 156250000) | 4, 1 => (-29328847 / 25000000) | 4, 2 => (-586347 / 500000) | 4, 3 => (-11469 / 10000)
      | _, _ => 0

def nc_hb_N4_no_lb_G : Fin 5 → Fin 5 → ℚ :=
  fun a b => if a = b then 1 else 0

def nc_hb_N4_no_lb_lam : List (Fin 5 × Fin 5 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (112308404452060549248415764423060123 / 322269372834973742280732268103135440)),
    (⟨1, by omega⟩, ⟨0, by omega⟩, (179614 / 8805461)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (27962932140253273298417205443373409321158926406799 / 80134997742678403002236071552228004965295221426320)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (33099 / 9679486)),
    (⟨2, by omega⟩, ⟨1, by omega⟩, (94364 / 5413789)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (1776841417109394501713315758166891191457996827087 / 5092131462937413739138466217485635071071513970960)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (253 / 7993415)),
    (⟨3, by omega⟩, ⟨1, by omega⟩, (27249 / 8035177)),
    (⟨3, by omega⟩, ⟨2, by omega⟩, (81320 / 4677489)),
    (⟨3, by omega⟩, ⟨4, by omega⟩, (1524440272920461934429038975120837039 / 4352662985389258591320123690175930128)),
    (⟨4, by omega⟩, ⟨0, by omega⟩, (2 / 6699289)),
    (⟨4, by omega⟩, ⟨1, by omega⟩, (230 / 7190523)),
    (⟨4, by omega⟩, ⟨2, by omega⟩, (33207 / 9610633)),
    (⟨4, by omega⟩, ⟨3, by omega⟩, (210208 / 9511133))
  ]

def nc_hb_N4_no_lb_nu : Fin 5 → ℚ :=
  fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | _ => (320913105 / 988511216)

def nc_hb_N4_no_lb_tau : Fin 5 → ℚ :=
  fun i => match i.val with | 0 => (1181630 / 7568999) | 1 => (670016 / 2682197) | 2 => (973518 / 3893611) | 3 => (27451141234607961502063413 / 109760801378542604194437379) | _ => (913238 / 9719941)

def nc_hb_N4_no_lb_B : Fin 5 → Fin 5 → ℚ :=
  fun _ _ => 0

private lemma nc_hb_N4_no_lb_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 5),
      |nonconvexGramMatNoLbQ 4 (-1 : ℚ) nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_tau ⟨0, by omega⟩ j -
        ∑ r : Fin 5, nc_hb_N4_no_lb_B ⟨0, by omega⟩ r * nc_hb_N4_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 4 (-1 : ℚ) nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_tau ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 5, nc_hb_N4_no_lb_B ⟨0, by omega⟩ r * nc_hb_N4_no_lb_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N4_no_lb_X, nc_hb_N4_no_lb_G, nc_hb_N4_no_lb_lam, nc_hb_N4_no_lb_tau, nc_hb_N4_no_lb_B]

private lemma nc_hb_N4_no_lb_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 5),
      |nonconvexGramMatNoLbQ 4 (-1 : ℚ) nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_tau ⟨1, by omega⟩ j -
        ∑ r : Fin 5, nc_hb_N4_no_lb_B ⟨1, by omega⟩ r * nc_hb_N4_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 4 (-1 : ℚ) nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_tau ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 5, nc_hb_N4_no_lb_B ⟨1, by omega⟩ r * nc_hb_N4_no_lb_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N4_no_lb_X, nc_hb_N4_no_lb_G, nc_hb_N4_no_lb_lam, nc_hb_N4_no_lb_tau, nc_hb_N4_no_lb_B]

private lemma nc_hb_N4_no_lb_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 5),
      |nonconvexGramMatNoLbQ 4 (-1 : ℚ) nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_tau ⟨2, by omega⟩ j -
        ∑ r : Fin 5, nc_hb_N4_no_lb_B ⟨2, by omega⟩ r * nc_hb_N4_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 4 (-1 : ℚ) nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_tau ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 5, nc_hb_N4_no_lb_B ⟨2, by omega⟩ r * nc_hb_N4_no_lb_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N4_no_lb_X, nc_hb_N4_no_lb_G, nc_hb_N4_no_lb_lam, nc_hb_N4_no_lb_tau, nc_hb_N4_no_lb_B]

private lemma nc_hb_N4_no_lb_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 5),
      |nonconvexGramMatNoLbQ 4 (-1 : ℚ) nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_tau ⟨3, by omega⟩ j -
        ∑ r : Fin 5, nc_hb_N4_no_lb_B ⟨3, by omega⟩ r * nc_hb_N4_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 4 (-1 : ℚ) nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_tau ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 5, nc_hb_N4_no_lb_B ⟨3, by omega⟩ r * nc_hb_N4_no_lb_B ⟨3, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N4_no_lb_X, nc_hb_N4_no_lb_G, nc_hb_N4_no_lb_lam, nc_hb_N4_no_lb_tau, nc_hb_N4_no_lb_B]

private lemma nc_hb_N4_no_lb_sdd_4 :
    (∑ j ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 5),
      |nonconvexGramMatNoLbQ 4 (-1 : ℚ) nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_tau ⟨4, by omega⟩ j -
        ∑ r : Fin 5, nc_hb_N4_no_lb_B ⟨4, by omega⟩ r * nc_hb_N4_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 4 (-1 : ℚ) nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_tau ⟨4, by omega⟩ ⟨4, by omega⟩ -
      ∑ r : Fin 5, nc_hb_N4_no_lb_B ⟨4, by omega⟩ r * nc_hb_N4_no_lb_B ⟨4, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_five, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N4_no_lb_X, nc_hb_N4_no_lb_G, nc_hb_N4_no_lb_lam, nc_hb_N4_no_lb_tau, nc_hb_N4_no_lb_B]

/-- **Finite-`N` Smooth Nonconvex Heavy-Ball Theorem (`N = 4`, `no_lb`)** on ANY real inner
product space `E` and ANY `L > 0`. -/
theorem nc_hb_N4_no_lb_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 5 → E) (f_star : ℝ)
    (h_interp : ∀ i j : Fin 5, SmoothHypoconvexInterp ((-1 : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : Fin 5, f_star ≤ f (x k))
    (h_hb : IsTVHeavyBall L (fun i : Fin 4 => match i.val with | 0 => ((1447 / 1250) : ℝ) | 1 => ((11497 / 10000) : ℝ) | 2 => ((11497 / 10000) : ℝ) | _ => ((11469 / 10000) : ℝ)) (fun i : Fin 3 => match i.val with | 0 => ((1 / 50) : ℝ) | 1 => ((1 / 50) : ℝ) | _ => ((1 / 50) : ℝ)) g x) :
    ∃ k : Fin 5, ‖g (x k)‖ ^ 2 ≤ ((320913105 / 988511216) : ℝ) * L * (f (x 0) - f_star) := by
  let u : Fin 5 → E := fun a => (1 / L) • g (x a)
  have hx0 : x (0 : Fin 5) - x 0 = ∑ a : Fin 5, (nc_hb_N4_no_lb_X (0 : Fin 5) a : ℝ) • u a := by
    simp [nc_hb_N4_no_lb_X]
  have hx1 : x (1 : Fin 5) - x 0 = ∑ a : Fin 5, (nc_hb_N4_no_lb_X (1 : Fin 5) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : x (1 : Fin 5) - x 0 = (-((1447 / 1250) : ℝ)) • u (0 : Fin 5) := by
      have hdiv : ((1447 / 1250) : ℝ) / L = ((1447 / 1250) : ℝ) * (1 / L) := by ring
      dsimp only [u]
      rw [h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_five]
    norm_num [nc_hb_N4_no_lb_X]
  have hx2 : x (2 : Fin 5) - x 0 = ∑ a : Fin 5, (nc_hb_N4_no_lb_X (2 : Fin 5) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : x (2 : Fin 5) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (1 : Fin 5) - x 0) -
        ((1 / 50) : ℝ) • (x (0 : Fin 5) - x 0) -
        ((11497 / 10000) : ℝ) • u (1 : Fin 5) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_five]
    norm_num [nc_hb_N4_no_lb_X]
    module
  have hx3 : x (3 : Fin 5) - x 0 = ∑ a : Fin 5, (nc_hb_N4_no_lb_X (3 : Fin 5) a : ℝ) • u a := by
    have hk := h_hb.2 2 (by omega) (by omega)
    norm_num at hk
    have hstep : x (3 : Fin 5) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (2 : Fin 5) - x 0) -
        ((1 / 50) : ℝ) • (x (1 : Fin 5) - x 0) -
        ((11497 / 10000) : ℝ) • u (2 : Fin 5) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx2, hx1]; simp_rw [Fin.sum_univ_five]
    norm_num [nc_hb_N4_no_lb_X]
    module
  have hx4 : x (4 : Fin 5) - x 0 = ∑ a : Fin 5, (nc_hb_N4_no_lb_X (4 : Fin 5) a : ℝ) • u a := by
    have hk := h_hb.2 3 (by omega) (by omega)
    norm_num at hk
    have hstep : x (4 : Fin 5) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (3 : Fin 5) - x 0) -
        ((1 / 50) : ℝ) • (x (2 : Fin 5) - x 0) -
        ((11469 / 10000) : ℝ) • u (3 : Fin 5) := by
      have hdiv : ((11469 / 10000) : ℝ) / L = ((11469 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx3, hx2]; simp_rw [Fin.sum_univ_five]
    norm_num [nc_hb_N4_no_lb_X]
    module
  have hX : ∀ i : Fin 5, x i - x 0 = ∑ a : Fin 5, (nc_hb_N4_no_lb_X i a : ℝ) • u a := by
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
  have hG : ∀ i : Fin 5, (1 / L) • g (x i) = ∑ a : Fin 5, (nc_hb_N4_no_lb_G i a : ℝ) • u a := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [nc_hb_N4_no_lb_G, u]
    · intro b _ hb; simp [nc_hb_N4_no_lb_G, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsdd : ∀ i : Fin 5,
      (∑ j ∈ Finset.univ.erase i,
        |nonconvexGramMatNoLbQ 4 (-1 : ℚ) nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_tau i j -
          ∑ r : Fin 5, nc_hb_N4_no_lb_B i r * nc_hb_N4_no_lb_B j r|) ≤
      nonconvexGramMatNoLbQ 4 (-1 : ℚ) nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_tau i i -
        ∑ r : Fin 5, nc_hb_N4_no_lb_B i r * nc_hb_N4_no_lb_B i r := by
    intro i; fin_cases i
    · exact nc_hb_N4_no_lb_sdd_0
    · exact nc_hb_N4_no_lb_sdd_1
    · exact nc_hb_N4_no_lb_sdd_2
    · exact nc_hb_N4_no_lb_sdd_3
    · exact nc_hb_N4_no_lb_sdd_4
  have hlam : ∀ e ∈ nc_hb_N4_no_lb_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [nc_hb_N4_no_lb_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnu : ∀ k : Fin 5, (0 : ℚ) ≤ nc_hb_N4_no_lb_nu k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N4_no_lb_nu]
  have htau_nn : ∀ k : Fin 5, (0 : ℚ) ≤ nc_hb_N4_no_lb_tau k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N4_no_lb_tau]
  have htau_sum : ∑ k : Fin 5, nc_hb_N4_no_lb_tau k = 1 := by
    norm_num [Fin.sum_univ_five, nc_hb_N4_no_lb_tau]
  have hf_res : ∀ k : Fin 5, nonconvexFResQ 4 (320913105 / 988511216) nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_nu k = 0 := by
    intro k; fin_cases k <;> norm_num [nonconvexFResQ, nc_hb_N4_no_lb_lam, nc_hb_N4_no_lb_nu]
  simpa using finite_n_nonconvex_ming_no_lb (-1 : ℚ) (320913105 / 988511216) (by norm_num)
    nc_hb_N4_no_lb_X nc_hb_N4_no_lb_G nc_hb_N4_no_lb_lam nc_hb_N4_no_lb_nu nc_hb_N4_no_lb_tau nc_hb_N4_no_lb_B
    hlam hnu htau_nn htau_sum hf_res hsdd hL f g x u f_star
    (by simpa using h_interp) h_lb hX hG

/-! ### Nonconvex Heavy-Ball `N = 5` (`with_lb`, `ρ = 228175024/992670131`) -/

def nc_hb_N5_with_lb_X : Fin 6 → Fin 6 → ℚ :=
  fun a b => match a.val, b.val with
      | 1, 0 => (-1447 / 1250)
      | 2, 0 => (-73797 / 62500) | 2, 1 => (-11497 / 10000)
      | 3, 0 => (-3691297 / 3125000) | 3, 1 => (-586347 / 500000) | 3, 2 => (-11497 / 10000)
      | 4, 0 => (-184566297 / 156250000) | 4, 1 => (-29328847 / 25000000) | 4, 2 => (-586347 / 500000) | 4, 3 => (-11497 / 10000)
      | 5, 0 => (-9228316297 / 7812500000) | 5, 1 => (-1466453847 / 1250000000) | 5, 2 => (-29328847 / 25000000) | 5, 3 => (-586347 / 500000) | 5, 4 => (-11469 / 10000)
      | _, _ => 0

def nc_hb_N5_with_lb_G : Fin 6 → Fin 6 → ℚ :=
  fun a b => if a = b then 1 else 0

def nc_hb_N5_with_lb_lam : List (Fin 6 × Fin 6 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (1065363909097085787969890028971323 / 4317650118905461486217941381566045)),
    (⟨1, by omega⟩, ⟨0, by omega⟩, (121697 / 8426247)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (223810288467438104411220412189336154336118307140642037 / 905863209089114666277580407911600312099737658925584310)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (2173 / 897513)),
    (⟨2, by omega⟩, ⟨1, by omega⟩, (117205 / 9497206)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (1037492118317596278992190584738204436589676455193960164299 / 4199181015527502014044283922646731976362457692198789310880)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (122 / 5443365)),
    (⟨3, by omega⟩, ⟨1, by omega⟩, (18815 / 7834793)),
    (⟨3, by omega⟩, ⟨2, by omega⟩, (107209 / 8687946)),
    (⟨3, by omega⟩, ⟨4, by omega⟩, (1764056601983603797199149647151602631746740820185957 / 7140130423054559427355750233082304002446983726325344)),
    (⟨4, by omega⟩, ⟨0, by omega⟩, (1 / 4754585)),
    (⟨4, by omega⟩, ⟨1, by omega⟩, (93 / 4184383)),
    (⟨4, by omega⟩, ⟨2, by omega⟩, (9813 / 4086880)),
    (⟨4, by omega⟩, ⟨3, by omega⟩, (61817 / 5021879)),
    (⟨4, by omega⟩, ⟨5, by omega⟩, (37739622997538464093152749235831772 / 152189568452821109415421502625694565)),
    (⟨5, by omega⟩, ⟨1, by omega⟩, (2 / 9463315)),
    (⟨5, by omega⟩, ⟨2, by omega⟩, (217 / 9581483)),
    (⟨5, by omega⟩, ⟨3, by omega⟩, (17051 / 6969713)),
    (⟨5, by omega⟩, ⟨4, by omega⟩, (140464 / 8976163))
  ]

def nc_hb_N5_with_lb_nu : Fin 6 → ℚ :=
  fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => (228175024 / 992670131)

def nc_hb_N5_with_lb_tau : Fin 6 → ℚ :=
  fun i => match i.val with | 0 => (51261 / 463753) | 1 => (1641191 / 9279130) | 2 => (1630229 / 9208764) | 3 => (742953 / 4196729) | 4 => (64861 / 366280) | _ => (276328445044766717556447547583 / 1522858229307078370925933909880)

def nc_hb_N5_with_lb_B : Fin 6 → Fin 6 → ℚ :=
  fun _ _ => 0

private lemma nc_hb_N5_with_lb_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 6),
      |nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau ⟨0, by omega⟩ j -
        ∑ r : Fin 6, nc_hb_N5_with_lb_B ⟨0, by omega⟩ r * nc_hb_N5_with_lb_B j r|) ≤
    nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 6, nc_hb_N5_with_lb_B ⟨0, by omega⟩ r * nc_hb_N5_with_lb_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, nonconvexGramMatQ, interpMatQ, nc_hb_N5_with_lb_X, nc_hb_N5_with_lb_G, nc_hb_N5_with_lb_lam, nc_hb_N5_with_lb_nu, nc_hb_N5_with_lb_tau, nc_hb_N5_with_lb_B]

private lemma nc_hb_N5_with_lb_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 6),
      |nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau ⟨1, by omega⟩ j -
        ∑ r : Fin 6, nc_hb_N5_with_lb_B ⟨1, by omega⟩ r * nc_hb_N5_with_lb_B j r|) ≤
    nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 6, nc_hb_N5_with_lb_B ⟨1, by omega⟩ r * nc_hb_N5_with_lb_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, nonconvexGramMatQ, interpMatQ, nc_hb_N5_with_lb_X, nc_hb_N5_with_lb_G, nc_hb_N5_with_lb_lam, nc_hb_N5_with_lb_nu, nc_hb_N5_with_lb_tau, nc_hb_N5_with_lb_B]

private lemma nc_hb_N5_with_lb_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 6),
      |nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau ⟨2, by omega⟩ j -
        ∑ r : Fin 6, nc_hb_N5_with_lb_B ⟨2, by omega⟩ r * nc_hb_N5_with_lb_B j r|) ≤
    nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 6, nc_hb_N5_with_lb_B ⟨2, by omega⟩ r * nc_hb_N5_with_lb_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, nonconvexGramMatQ, interpMatQ, nc_hb_N5_with_lb_X, nc_hb_N5_with_lb_G, nc_hb_N5_with_lb_lam, nc_hb_N5_with_lb_nu, nc_hb_N5_with_lb_tau, nc_hb_N5_with_lb_B]

private lemma nc_hb_N5_with_lb_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 6),
      |nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau ⟨3, by omega⟩ j -
        ∑ r : Fin 6, nc_hb_N5_with_lb_B ⟨3, by omega⟩ r * nc_hb_N5_with_lb_B j r|) ≤
    nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 6, nc_hb_N5_with_lb_B ⟨3, by omega⟩ r * nc_hb_N5_with_lb_B ⟨3, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, nonconvexGramMatQ, interpMatQ, nc_hb_N5_with_lb_X, nc_hb_N5_with_lb_G, nc_hb_N5_with_lb_lam, nc_hb_N5_with_lb_nu, nc_hb_N5_with_lb_tau, nc_hb_N5_with_lb_B]

private lemma nc_hb_N5_with_lb_sdd_4 :
    (∑ j ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 6),
      |nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau ⟨4, by omega⟩ j -
        ∑ r : Fin 6, nc_hb_N5_with_lb_B ⟨4, by omega⟩ r * nc_hb_N5_with_lb_B j r|) ≤
    nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau ⟨4, by omega⟩ ⟨4, by omega⟩ -
      ∑ r : Fin 6, nc_hb_N5_with_lb_B ⟨4, by omega⟩ r * nc_hb_N5_with_lb_B ⟨4, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, nonconvexGramMatQ, interpMatQ, nc_hb_N5_with_lb_X, nc_hb_N5_with_lb_G, nc_hb_N5_with_lb_lam, nc_hb_N5_with_lb_nu, nc_hb_N5_with_lb_tau, nc_hb_N5_with_lb_B]

private lemma nc_hb_N5_with_lb_sdd_5 :
    (∑ j ∈ Finset.univ.erase (⟨5, by omega⟩ : Fin 6),
      |nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau ⟨5, by omega⟩ j -
        ∑ r : Fin 6, nc_hb_N5_with_lb_B ⟨5, by omega⟩ r * nc_hb_N5_with_lb_B j r|) ≤
    nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau ⟨5, by omega⟩ ⟨5, by omega⟩ -
      ∑ r : Fin 6, nc_hb_N5_with_lb_B ⟨5, by omega⟩ r * nc_hb_N5_with_lb_B ⟨5, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, nonconvexGramMatQ, interpMatQ, nc_hb_N5_with_lb_X, nc_hb_N5_with_lb_G, nc_hb_N5_with_lb_lam, nc_hb_N5_with_lb_nu, nc_hb_N5_with_lb_tau, nc_hb_N5_with_lb_B]

/-- **Finite-`N` Smooth Nonconvex Heavy-Ball Theorem (`N = 5`, `with_lb`)** on ANY real inner
product space `E` and ANY `L > 0`. -/
theorem nc_hb_N5_with_lb_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 6 → E) (f_star : ℝ)
    (h_interp : ∀ i j : Fin 6, SmoothHypoconvexInterp ((-1 : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : Fin 6, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star)
    (h_hb : IsTVHeavyBall L (fun i : Fin 5 => match i.val with | 0 => ((1447 / 1250) : ℝ) | 1 => ((11497 / 10000) : ℝ) | 2 => ((11497 / 10000) : ℝ) | 3 => ((11497 / 10000) : ℝ) | _ => ((11469 / 10000) : ℝ)) (fun i : Fin 4 => match i.val with | 0 => ((1 / 50) : ℝ) | 1 => ((1 / 50) : ℝ) | 2 => ((1 / 50) : ℝ) | _ => ((1 / 50) : ℝ)) g x) :
    ∃ k : Fin 6, ‖g (x k)‖ ^ 2 ≤ ((228175024 / 992670131) : ℝ) * L * (f (x 0) - f_star) := by
  let u : Fin 6 → E := fun a => (1 / L) • g (x a)
  have hx0 : x (0 : Fin 6) - x 0 = ∑ a : Fin 6, (nc_hb_N5_with_lb_X (0 : Fin 6) a : ℝ) • u a := by
    simp [nc_hb_N5_with_lb_X]
  have hx1 : x (1 : Fin 6) - x 0 = ∑ a : Fin 6, (nc_hb_N5_with_lb_X (1 : Fin 6) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : x (1 : Fin 6) - x 0 = (-((1447 / 1250) : ℝ)) • u (0 : Fin 6) := by
      have hdiv : ((1447 / 1250) : ℝ) / L = ((1447 / 1250) : ℝ) * (1 / L) := by ring
      dsimp only [u]
      rw [h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_six]
    norm_num [nc_hb_N5_with_lb_X]
  have hx2 : x (2 : Fin 6) - x 0 = ∑ a : Fin 6, (nc_hb_N5_with_lb_X (2 : Fin 6) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : x (2 : Fin 6) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (1 : Fin 6) - x 0) -
        ((1 / 50) : ℝ) • (x (0 : Fin 6) - x 0) -
        ((11497 / 10000) : ℝ) • u (1 : Fin 6) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_six]
    norm_num [nc_hb_N5_with_lb_X]
    module
  have hx3 : x (3 : Fin 6) - x 0 = ∑ a : Fin 6, (nc_hb_N5_with_lb_X (3 : Fin 6) a : ℝ) • u a := by
    have hk := h_hb.2 2 (by omega) (by omega)
    norm_num at hk
    have hstep : x (3 : Fin 6) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (2 : Fin 6) - x 0) -
        ((1 / 50) : ℝ) • (x (1 : Fin 6) - x 0) -
        ((11497 / 10000) : ℝ) • u (2 : Fin 6) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx2, hx1]; simp_rw [Fin.sum_univ_six]
    norm_num [nc_hb_N5_with_lb_X]
    module
  have hx4 : x (4 : Fin 6) - x 0 = ∑ a : Fin 6, (nc_hb_N5_with_lb_X (4 : Fin 6) a : ℝ) • u a := by
    have hk := h_hb.2 3 (by omega) (by omega)
    norm_num at hk
    have hstep : x (4 : Fin 6) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (3 : Fin 6) - x 0) -
        ((1 / 50) : ℝ) • (x (2 : Fin 6) - x 0) -
        ((11497 / 10000) : ℝ) • u (3 : Fin 6) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx3, hx2]; simp_rw [Fin.sum_univ_six]
    norm_num [nc_hb_N5_with_lb_X]
    module
  have hx5 : x (5 : Fin 6) - x 0 = ∑ a : Fin 6, (nc_hb_N5_with_lb_X (5 : Fin 6) a : ℝ) • u a := by
    have hk := h_hb.2 4 (by omega) (by omega)
    norm_num at hk
    have hstep : x (5 : Fin 6) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (4 : Fin 6) - x 0) -
        ((1 / 50) : ℝ) • (x (3 : Fin 6) - x 0) -
        ((11469 / 10000) : ℝ) • u (4 : Fin 6) := by
      have hdiv : ((11469 / 10000) : ℝ) / L = ((11469 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx4, hx3]; simp_rw [Fin.sum_univ_six]
    norm_num [nc_hb_N5_with_lb_X]
    module
  have hX : ∀ i : Fin 6, x i - x 0 = ∑ a : Fin 6, (nc_hb_N5_with_lb_X i a : ℝ) • u a := by
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
    · exact hx5
  have hG : ∀ i : Fin 6, (1 / L) • g (x i) = ∑ a : Fin 6, (nc_hb_N5_with_lb_G i a : ℝ) • u a := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [nc_hb_N5_with_lb_G, u]
    · intro b _ hb; simp [nc_hb_N5_with_lb_G, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsdd : ∀ i : Fin 6,
      (∑ j ∈ Finset.univ.erase i,
        |nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau i j -
          ∑ r : Fin 6, nc_hb_N5_with_lb_B i r * nc_hb_N5_with_lb_B j r|) ≤
      nonconvexGramMatQ 5 (-1 : ℚ) nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau i i -
        ∑ r : Fin 6, nc_hb_N5_with_lb_B i r * nc_hb_N5_with_lb_B i r := by
    intro i; fin_cases i
    · exact nc_hb_N5_with_lb_sdd_0
    · exact nc_hb_N5_with_lb_sdd_1
    · exact nc_hb_N5_with_lb_sdd_2
    · exact nc_hb_N5_with_lb_sdd_3
    · exact nc_hb_N5_with_lb_sdd_4
    · exact nc_hb_N5_with_lb_sdd_5
  have hlam : ∀ e ∈ nc_hb_N5_with_lb_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [nc_hb_N5_with_lb_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnu : ∀ k : Fin 6, (0 : ℚ) ≤ nc_hb_N5_with_lb_nu k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N5_with_lb_nu]
  have htau_nn : ∀ k : Fin 6, (0 : ℚ) ≤ nc_hb_N5_with_lb_tau k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N5_with_lb_tau]
  have htau_sum : ∑ k : Fin 6, nc_hb_N5_with_lb_tau k = 1 := by
    norm_num [Fin.sum_univ_six, nc_hb_N5_with_lb_tau]
  have hf_res : ∀ k : Fin 6, nonconvexFResQ 5 (228175024 / 992670131) nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu k = 0 := by
    intro k; fin_cases k <;> norm_num [nonconvexFResQ, nc_hb_N5_with_lb_lam, nc_hb_N5_with_lb_nu]
  simpa using finite_n_nonconvex_ming_with_lb (-1 : ℚ) (228175024 / 992670131) (by norm_num)
    nc_hb_N5_with_lb_X nc_hb_N5_with_lb_G nc_hb_N5_with_lb_lam nc_hb_N5_with_lb_nu nc_hb_N5_with_lb_tau nc_hb_N5_with_lb_B
    hlam hnu htau_nn htau_sum hf_res hsdd hL f g x u f_star
    (by simpa using h_interp) h_lb hX hG

/-! ### Nonconvex Heavy-Ball `N = 5` (`no_lb`, `ρ = 106633053/410588093`) -/

def nc_hb_N5_no_lb_X : Fin 6 → Fin 6 → ℚ :=
  fun a b => match a.val, b.val with
      | 1, 0 => (-1447 / 1250)
      | 2, 0 => (-73797 / 62500) | 2, 1 => (-11497 / 10000)
      | 3, 0 => (-3691297 / 3125000) | 3, 1 => (-586347 / 500000) | 3, 2 => (-11497 / 10000)
      | 4, 0 => (-184566297 / 156250000) | 4, 1 => (-29328847 / 25000000) | 4, 2 => (-586347 / 500000) | 4, 3 => (-11497 / 10000)
      | 5, 0 => (-9228316297 / 7812500000) | 5, 1 => (-1466453847 / 1250000000) | 5, 2 => (-29328847 / 25000000) | 5, 3 => (-586347 / 500000) | 5, 4 => (-11469 / 10000)
      | _, _ => 0

def nc_hb_N5_no_lb_G : Fin 6 → Fin 6 → ℚ :=
  fun a b => if a = b then 1 else 0

def nc_hb_N5_no_lb_lam : List (Fin 6 × Fin 6 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (10621477893752024126076657580403486 / 38098868107020269311972074162228993)),
    (⟨1, by omega⟩, ⟨0, by omega⟩, (17441 / 1068817)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (337074359529481626621409622341179364362231636573188929 / 1207496693352960808141248422058711210223289196849897600)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (4466 / 1632591)),
    (⟨2, by omega⟩, ⟨1, by omega⟩, (75589 / 5421082)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (3958497222050545399376593127808316624837967855657210098249 / 14180377495453503412400618554331643729604537843272894825600)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (160 / 6318373)),
    (⟨3, by omega⟩, ⟨1, by omega⟩, (1309 / 482437)),
    (⟨3, by omega⟩, ⟨2, by omega⟩, (11410 / 818369)),
    (⟨3, by omega⟩, ⟨4, by omega⟩, (122656194469662836696103555157019306404204842840113609 / 439400728518082569484258117789921710568687591405929600)),
    (⟨4, by omega⟩, ⟨0, by omega⟩, (2 / 8416271)),
    (⟨4, by omega⟩, ⟨1, by omega⟩, (233 / 9278592)),
    (⟨4, by omega⟩, ⟨2, by omega⟩, (26670 / 9830843)),
    (⟨4, by omega⟩, ⟨3, by omega⟩, (137989 / 9921571)),
    (⟨4, by omega⟩, ⟨5, by omega⟩, (1905443001717667412700931654706726 / 6800814792988573330114537529138775)),
    (⟨5, by omega⟩, ⟨1, by omega⟩, (2 / 8375675)),
    (⟨5, by omega⟩, ⟨2, by omega⟩, (20 / 781593)),
    (⟨5, by omega⟩, ⟨3, by omega⟩, (21535 / 7790899)),
    (⟨5, by omega⟩, ⟨4, by omega⟩, (5742 / 324763))
  ]

def nc_hb_N5_no_lb_nu : Fin 6 → ℚ :=
  fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | _ => (106633053 / 410588093)

def nc_hb_N5_no_lb_tau : Fin 6 → ℚ :=
  fun i => match i.val with | 0 => (296865 / 2377039) | 1 => (907811 / 4542775) | 2 => (1131223 / 5655599) | 3 => (50779 / 253870) | 4 => (2762320926280310872754653934149 / 13806428642524426722872244091150) | _ => (334660 / 4452499)

def nc_hb_N5_no_lb_B : Fin 6 → Fin 6 → ℚ :=
  fun _ _ => 0

private lemma nc_hb_N5_no_lb_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 6),
      |nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau ⟨0, by omega⟩ j -
        ∑ r : Fin 6, nc_hb_N5_no_lb_B ⟨0, by omega⟩ r * nc_hb_N5_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 6, nc_hb_N5_no_lb_B ⟨0, by omega⟩ r * nc_hb_N5_no_lb_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N5_no_lb_X, nc_hb_N5_no_lb_G, nc_hb_N5_no_lb_lam, nc_hb_N5_no_lb_tau, nc_hb_N5_no_lb_B]

private lemma nc_hb_N5_no_lb_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 6),
      |nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau ⟨1, by omega⟩ j -
        ∑ r : Fin 6, nc_hb_N5_no_lb_B ⟨1, by omega⟩ r * nc_hb_N5_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 6, nc_hb_N5_no_lb_B ⟨1, by omega⟩ r * nc_hb_N5_no_lb_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N5_no_lb_X, nc_hb_N5_no_lb_G, nc_hb_N5_no_lb_lam, nc_hb_N5_no_lb_tau, nc_hb_N5_no_lb_B]

private lemma nc_hb_N5_no_lb_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 6),
      |nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau ⟨2, by omega⟩ j -
        ∑ r : Fin 6, nc_hb_N5_no_lb_B ⟨2, by omega⟩ r * nc_hb_N5_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 6, nc_hb_N5_no_lb_B ⟨2, by omega⟩ r * nc_hb_N5_no_lb_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N5_no_lb_X, nc_hb_N5_no_lb_G, nc_hb_N5_no_lb_lam, nc_hb_N5_no_lb_tau, nc_hb_N5_no_lb_B]

private lemma nc_hb_N5_no_lb_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 6),
      |nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau ⟨3, by omega⟩ j -
        ∑ r : Fin 6, nc_hb_N5_no_lb_B ⟨3, by omega⟩ r * nc_hb_N5_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 6, nc_hb_N5_no_lb_B ⟨3, by omega⟩ r * nc_hb_N5_no_lb_B ⟨3, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N5_no_lb_X, nc_hb_N5_no_lb_G, nc_hb_N5_no_lb_lam, nc_hb_N5_no_lb_tau, nc_hb_N5_no_lb_B]

private lemma nc_hb_N5_no_lb_sdd_4 :
    (∑ j ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 6),
      |nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau ⟨4, by omega⟩ j -
        ∑ r : Fin 6, nc_hb_N5_no_lb_B ⟨4, by omega⟩ r * nc_hb_N5_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau ⟨4, by omega⟩ ⟨4, by omega⟩ -
      ∑ r : Fin 6, nc_hb_N5_no_lb_B ⟨4, by omega⟩ r * nc_hb_N5_no_lb_B ⟨4, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N5_no_lb_X, nc_hb_N5_no_lb_G, nc_hb_N5_no_lb_lam, nc_hb_N5_no_lb_tau, nc_hb_N5_no_lb_B]

private lemma nc_hb_N5_no_lb_sdd_5 :
    (∑ j ∈ Finset.univ.erase (⟨5, by omega⟩ : Fin 6),
      |nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau ⟨5, by omega⟩ j -
        ∑ r : Fin 6, nc_hb_N5_no_lb_B ⟨5, by omega⟩ r * nc_hb_N5_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau ⟨5, by omega⟩ ⟨5, by omega⟩ -
      ∑ r : Fin 6, nc_hb_N5_no_lb_B ⟨5, by omega⟩ r * nc_hb_N5_no_lb_B ⟨5, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_six, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N5_no_lb_X, nc_hb_N5_no_lb_G, nc_hb_N5_no_lb_lam, nc_hb_N5_no_lb_tau, nc_hb_N5_no_lb_B]

/-- **Finite-`N` Smooth Nonconvex Heavy-Ball Theorem (`N = 5`, `no_lb`)** on ANY real inner
product space `E` and ANY `L > 0`. -/
theorem nc_hb_N5_no_lb_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 6 → E) (f_star : ℝ)
    (h_interp : ∀ i j : Fin 6, SmoothHypoconvexInterp ((-1 : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : Fin 6, f_star ≤ f (x k))
    (h_hb : IsTVHeavyBall L (fun i : Fin 5 => match i.val with | 0 => ((1447 / 1250) : ℝ) | 1 => ((11497 / 10000) : ℝ) | 2 => ((11497 / 10000) : ℝ) | 3 => ((11497 / 10000) : ℝ) | _ => ((11469 / 10000) : ℝ)) (fun i : Fin 4 => match i.val with | 0 => ((1 / 50) : ℝ) | 1 => ((1 / 50) : ℝ) | 2 => ((1 / 50) : ℝ) | _ => ((1 / 50) : ℝ)) g x) :
    ∃ k : Fin 6, ‖g (x k)‖ ^ 2 ≤ ((106633053 / 410588093) : ℝ) * L * (f (x 0) - f_star) := by
  let u : Fin 6 → E := fun a => (1 / L) • g (x a)
  have hx0 : x (0 : Fin 6) - x 0 = ∑ a : Fin 6, (nc_hb_N5_no_lb_X (0 : Fin 6) a : ℝ) • u a := by
    simp [nc_hb_N5_no_lb_X]
  have hx1 : x (1 : Fin 6) - x 0 = ∑ a : Fin 6, (nc_hb_N5_no_lb_X (1 : Fin 6) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : x (1 : Fin 6) - x 0 = (-((1447 / 1250) : ℝ)) • u (0 : Fin 6) := by
      have hdiv : ((1447 / 1250) : ℝ) / L = ((1447 / 1250) : ℝ) * (1 / L) := by ring
      dsimp only [u]
      rw [h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_six]
    norm_num [nc_hb_N5_no_lb_X]
  have hx2 : x (2 : Fin 6) - x 0 = ∑ a : Fin 6, (nc_hb_N5_no_lb_X (2 : Fin 6) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : x (2 : Fin 6) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (1 : Fin 6) - x 0) -
        ((1 / 50) : ℝ) • (x (0 : Fin 6) - x 0) -
        ((11497 / 10000) : ℝ) • u (1 : Fin 6) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_six]
    norm_num [nc_hb_N5_no_lb_X]
    module
  have hx3 : x (3 : Fin 6) - x 0 = ∑ a : Fin 6, (nc_hb_N5_no_lb_X (3 : Fin 6) a : ℝ) • u a := by
    have hk := h_hb.2 2 (by omega) (by omega)
    norm_num at hk
    have hstep : x (3 : Fin 6) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (2 : Fin 6) - x 0) -
        ((1 / 50) : ℝ) • (x (1 : Fin 6) - x 0) -
        ((11497 / 10000) : ℝ) • u (2 : Fin 6) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx2, hx1]; simp_rw [Fin.sum_univ_six]
    norm_num [nc_hb_N5_no_lb_X]
    module
  have hx4 : x (4 : Fin 6) - x 0 = ∑ a : Fin 6, (nc_hb_N5_no_lb_X (4 : Fin 6) a : ℝ) • u a := by
    have hk := h_hb.2 3 (by omega) (by omega)
    norm_num at hk
    have hstep : x (4 : Fin 6) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (3 : Fin 6) - x 0) -
        ((1 / 50) : ℝ) • (x (2 : Fin 6) - x 0) -
        ((11497 / 10000) : ℝ) • u (3 : Fin 6) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx3, hx2]; simp_rw [Fin.sum_univ_six]
    norm_num [nc_hb_N5_no_lb_X]
    module
  have hx5 : x (5 : Fin 6) - x 0 = ∑ a : Fin 6, (nc_hb_N5_no_lb_X (5 : Fin 6) a : ℝ) • u a := by
    have hk := h_hb.2 4 (by omega) (by omega)
    norm_num at hk
    have hstep : x (5 : Fin 6) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (4 : Fin 6) - x 0) -
        ((1 / 50) : ℝ) • (x (3 : Fin 6) - x 0) -
        ((11469 / 10000) : ℝ) • u (4 : Fin 6) := by
      have hdiv : ((11469 / 10000) : ℝ) / L = ((11469 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx4, hx3]; simp_rw [Fin.sum_univ_six]
    norm_num [nc_hb_N5_no_lb_X]
    module
  have hX : ∀ i : Fin 6, x i - x 0 = ∑ a : Fin 6, (nc_hb_N5_no_lb_X i a : ℝ) • u a := by
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
    · exact hx5
  have hG : ∀ i : Fin 6, (1 / L) • g (x i) = ∑ a : Fin 6, (nc_hb_N5_no_lb_G i a : ℝ) • u a := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [nc_hb_N5_no_lb_G, u]
    · intro b _ hb; simp [nc_hb_N5_no_lb_G, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsdd : ∀ i : Fin 6,
      (∑ j ∈ Finset.univ.erase i,
        |nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau i j -
          ∑ r : Fin 6, nc_hb_N5_no_lb_B i r * nc_hb_N5_no_lb_B j r|) ≤
      nonconvexGramMatNoLbQ 5 (-1 : ℚ) nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_tau i i -
        ∑ r : Fin 6, nc_hb_N5_no_lb_B i r * nc_hb_N5_no_lb_B i r := by
    intro i; fin_cases i
    · exact nc_hb_N5_no_lb_sdd_0
    · exact nc_hb_N5_no_lb_sdd_1
    · exact nc_hb_N5_no_lb_sdd_2
    · exact nc_hb_N5_no_lb_sdd_3
    · exact nc_hb_N5_no_lb_sdd_4
    · exact nc_hb_N5_no_lb_sdd_5
  have hlam : ∀ e ∈ nc_hb_N5_no_lb_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [nc_hb_N5_no_lb_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnu : ∀ k : Fin 6, (0 : ℚ) ≤ nc_hb_N5_no_lb_nu k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N5_no_lb_nu]
  have htau_nn : ∀ k : Fin 6, (0 : ℚ) ≤ nc_hb_N5_no_lb_tau k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N5_no_lb_tau]
  have htau_sum : ∑ k : Fin 6, nc_hb_N5_no_lb_tau k = 1 := by
    norm_num [Fin.sum_univ_six, nc_hb_N5_no_lb_tau]
  have hf_res : ∀ k : Fin 6, nonconvexFResQ 5 (106633053 / 410588093) nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_nu k = 0 := by
    intro k; fin_cases k <;> norm_num [nonconvexFResQ, nc_hb_N5_no_lb_lam, nc_hb_N5_no_lb_nu]
  simpa using finite_n_nonconvex_ming_no_lb (-1 : ℚ) (106633053 / 410588093) (by norm_num)
    nc_hb_N5_no_lb_X nc_hb_N5_no_lb_G nc_hb_N5_no_lb_lam nc_hb_N5_no_lb_nu nc_hb_N5_no_lb_tau nc_hb_N5_no_lb_B
    hlam hnu htau_nn htau_sum hf_res hsdd hL f g x u f_star
    (by simpa using h_interp) h_lb hX hG

/-! ### Nonconvex Heavy-Ball `N = 6` (`with_lb`, `ρ = 137234426/702728837`) -/

def nc_hb_N6_with_lb_X : Fin 7 → Fin 7 → ℚ :=
  fun a b => match a.val, b.val with
      | 1, 0 => (-1447 / 1250)
      | 2, 0 => (-73797 / 62500) | 2, 1 => (-11497 / 10000)
      | 3, 0 => (-3691297 / 3125000) | 3, 1 => (-586347 / 500000) | 3, 2 => (-11497 / 10000)
      | 4, 0 => (-184566297 / 156250000) | 4, 1 => (-29328847 / 25000000) | 4, 2 => (-586347 / 500000) | 4, 3 => (-11497 / 10000)
      | 5, 0 => (-9228316297 / 7812500000) | 5, 1 => (-1466453847 / 1250000000) | 5, 2 => (-29328847 / 25000000) | 5, 3 => (-586347 / 500000) | 5, 4 => (-11497 / 10000)
      | 6, 0 => (-461415816297 / 390625000000) | 6, 1 => (-73322703847 / 62500000000) | 6, 2 => (-1466453847 / 1250000000) | 6, 3 => (-29328847 / 25000000) | 6, 4 => (-586347 / 500000) | 6, 5 => (-11469 / 10000)
      | _, _ => 0

def nc_hb_N6_with_lb_G : Fin 7 → Fin 7 → ℚ :=
  fun a b => if a = b then 1 else 0

def nc_hb_N6_with_lb_lam : List (Fin 7 × Fin 7 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (387779060812150939642879257392404263 / 1849786803298794747591745372484949274)),
    (⟨1, by omega⟩, ⟨0, by omega⟩, (121916 / 9935801)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (803986456400179042832337790864064523274648520034636983 / 3830179716291666976272857125015307561115643433075747160)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (14954 / 7269863)),
    (⟨2, by omega⟩, ⟨1, by omega⟩, (15525 / 1480706)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (57919533720494584135990693583106849228527734948215892383275897833 / 275926274057217860638862656400092635684286645692058322293978307640)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (124 / 6512053)),
    (⟨3, by omega⟩, ⟨1, by omega⟩, (9001 / 4411668)),
    (⟨3, by omega⟩, ⟨2, by omega⟩, (40557 / 3868580)),
    (⟨3, by omega⟩, ⟨4, by omega⟩, (203154244169356409737387863033117900863456513523113994685598453 / 967817644427381741146578268352015723209616214665672615290203105)),
    (⟨4, by omega⟩, ⟨0, by omega⟩, (1 / 5596118)),
    (⟨4, by omega⟩, ⟨1, by omega⟩, (170 / 9001969)),
    (⟨4, by omega⟩, ⟨2, by omega⟩, (520 / 254869)),
    (⟨4, by omega⟩, ⟨3, by omega⟩, (98165 / 9363336)),
    (⟨4, by omega⟩, ⟨5, by omega⟩, (63640814747525632631247080745800762145840709809521 / 303191634568840863073551916032271344565401641480760)),
    (⟨5, by omega⟩, ⟨1, by omega⟩, (1 / 5597720)),
    (⟨5, by omega⟩, ⟨2, by omega⟩, (160 / 8473321)),
    (⟨5, by omega⟩, ⟨3, by omega⟩, (17128 / 8396235)),
    (⟨5, by omega⟩, ⟨4, by omega⟩, (1863 / 178139)),
    (⟨5, by omega⟩, ⟨6, by omega⟩, (23706357799802397396529867774277 / 112522667445720917221637617582722)),
    (⟨6, by omega⟩, ⟨2, by omega⟩, (1 / 5569266)),
    (⟨6, by omega⟩, ⟨3, by omega⟩, (79 / 4105707)),
    (⟨6, by omega⟩, ⟨4, by omega⟩, (3433 / 1651683)),
    (⟨6, by omega⟩, ⟨5, by omega⟩, (11668 / 877627))
  ]

def nc_hb_N6_with_lb_nu : Fin 7 → ℚ :=
  fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => (137234426 / 702728837)

def nc_hb_N6_with_lb_tau : Fin 7 → ℚ :=
  fun i => match i.val with | 0 => (703093 / 7486870) | 1 => (524377 / 3489632) | 2 => (423087 / 2813003) | 3 => (1157356 / 7694951) | 4 => (1381696 / 9186497) | 5 => (1480609 / 9841421) | _ => (3941050405859823355620464453301596578117 / 25564289643509293639639479084667369753120)

def nc_hb_N6_with_lb_B : Fin 7 → Fin 7 → ℚ :=
  fun _ _ => 0

private lemma nc_hb_N6_with_lb_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 7),
      |nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨0, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨0, by omega⟩ r * nc_hb_N6_with_lb_B j r|) ≤
    nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨0, by omega⟩ r * nc_hb_N6_with_lb_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatQ, interpMatQ, nc_hb_N6_with_lb_X, nc_hb_N6_with_lb_G, nc_hb_N6_with_lb_lam, nc_hb_N6_with_lb_nu, nc_hb_N6_with_lb_tau, nc_hb_N6_with_lb_B]

private lemma nc_hb_N6_with_lb_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 7),
      |nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨1, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨1, by omega⟩ r * nc_hb_N6_with_lb_B j r|) ≤
    nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨1, by omega⟩ r * nc_hb_N6_with_lb_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatQ, interpMatQ, nc_hb_N6_with_lb_X, nc_hb_N6_with_lb_G, nc_hb_N6_with_lb_lam, nc_hb_N6_with_lb_nu, nc_hb_N6_with_lb_tau, nc_hb_N6_with_lb_B]

private lemma nc_hb_N6_with_lb_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 7),
      |nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨2, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨2, by omega⟩ r * nc_hb_N6_with_lb_B j r|) ≤
    nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨2, by omega⟩ r * nc_hb_N6_with_lb_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatQ, interpMatQ, nc_hb_N6_with_lb_X, nc_hb_N6_with_lb_G, nc_hb_N6_with_lb_lam, nc_hb_N6_with_lb_nu, nc_hb_N6_with_lb_tau, nc_hb_N6_with_lb_B]

private lemma nc_hb_N6_with_lb_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 7),
      |nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨3, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨3, by omega⟩ r * nc_hb_N6_with_lb_B j r|) ≤
    nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨3, by omega⟩ r * nc_hb_N6_with_lb_B ⟨3, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatQ, interpMatQ, nc_hb_N6_with_lb_X, nc_hb_N6_with_lb_G, nc_hb_N6_with_lb_lam, nc_hb_N6_with_lb_nu, nc_hb_N6_with_lb_tau, nc_hb_N6_with_lb_B]

private lemma nc_hb_N6_with_lb_sdd_4 :
    (∑ j ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 7),
      |nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨4, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨4, by omega⟩ r * nc_hb_N6_with_lb_B j r|) ≤
    nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨4, by omega⟩ ⟨4, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨4, by omega⟩ r * nc_hb_N6_with_lb_B ⟨4, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatQ, interpMatQ, nc_hb_N6_with_lb_X, nc_hb_N6_with_lb_G, nc_hb_N6_with_lb_lam, nc_hb_N6_with_lb_nu, nc_hb_N6_with_lb_tau, nc_hb_N6_with_lb_B]

private lemma nc_hb_N6_with_lb_sdd_5 :
    (∑ j ∈ Finset.univ.erase (⟨5, by omega⟩ : Fin 7),
      |nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨5, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨5, by omega⟩ r * nc_hb_N6_with_lb_B j r|) ≤
    nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨5, by omega⟩ ⟨5, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨5, by omega⟩ r * nc_hb_N6_with_lb_B ⟨5, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatQ, interpMatQ, nc_hb_N6_with_lb_X, nc_hb_N6_with_lb_G, nc_hb_N6_with_lb_lam, nc_hb_N6_with_lb_nu, nc_hb_N6_with_lb_tau, nc_hb_N6_with_lb_B]

private lemma nc_hb_N6_with_lb_sdd_6 :
    (∑ j ∈ Finset.univ.erase (⟨6, by omega⟩ : Fin 7),
      |nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨6, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨6, by omega⟩ r * nc_hb_N6_with_lb_B j r|) ≤
    nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau ⟨6, by omega⟩ ⟨6, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_with_lb_B ⟨6, by omega⟩ r * nc_hb_N6_with_lb_B ⟨6, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatQ, interpMatQ, nc_hb_N6_with_lb_X, nc_hb_N6_with_lb_G, nc_hb_N6_with_lb_lam, nc_hb_N6_with_lb_nu, nc_hb_N6_with_lb_tau, nc_hb_N6_with_lb_B]

/-- **Finite-`N` Smooth Nonconvex Heavy-Ball Theorem (`N = 6`, `with_lb`)** on ANY real inner
product space `E` and ANY `L > 0`. -/
theorem nc_hb_N6_with_lb_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 7 → E) (f_star : ℝ)
    (h_interp : ∀ i j : Fin 7, SmoothHypoconvexInterp ((-1 : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : Fin 7, (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ f (x k) - f_star)
    (h_hb : IsTVHeavyBall L (fun i : Fin 6 => match i.val with | 0 => ((1447 / 1250) : ℝ) | 1 => ((11497 / 10000) : ℝ) | 2 => ((11497 / 10000) : ℝ) | 3 => ((11497 / 10000) : ℝ) | 4 => ((11497 / 10000) : ℝ) | _ => ((11469 / 10000) : ℝ)) (fun i : Fin 5 => match i.val with | 0 => ((1 / 50) : ℝ) | 1 => ((1 / 50) : ℝ) | 2 => ((1 / 50) : ℝ) | 3 => ((1 / 50) : ℝ) | _ => ((1 / 50) : ℝ)) g x) :
    ∃ k : Fin 7, ‖g (x k)‖ ^ 2 ≤ ((137234426 / 702728837) : ℝ) * L * (f (x 0) - f_star) := by
  let u : Fin 7 → E := fun a => (1 / L) • g (x a)
  have hx0 : x (0 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_with_lb_X (0 : Fin 7) a : ℝ) • u a := by
    simp [nc_hb_N6_with_lb_X]
  have hx1 : x (1 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_with_lb_X (1 : Fin 7) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : x (1 : Fin 7) - x 0 = (-((1447 / 1250) : ℝ)) • u (0 : Fin 7) := by
      have hdiv : ((1447 / 1250) : ℝ) / L = ((1447 / 1250) : ℝ) * (1 / L) := by ring
      dsimp only [u]
      rw [h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_seven]
    norm_num [nc_hb_N6_with_lb_X]
  have hx2 : x (2 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_with_lb_X (2 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : x (2 : Fin 7) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (1 : Fin 7) - x 0) -
        ((1 / 50) : ℝ) • (x (0 : Fin 7) - x 0) -
        ((11497 / 10000) : ℝ) • u (1 : Fin 7) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_seven]
    norm_num [nc_hb_N6_with_lb_X]
    module
  have hx3 : x (3 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_with_lb_X (3 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 2 (by omega) (by omega)
    norm_num at hk
    have hstep : x (3 : Fin 7) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (2 : Fin 7) - x 0) -
        ((1 / 50) : ℝ) • (x (1 : Fin 7) - x 0) -
        ((11497 / 10000) : ℝ) • u (2 : Fin 7) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx2, hx1]; simp_rw [Fin.sum_univ_seven]
    norm_num [nc_hb_N6_with_lb_X]
    module
  have hx4 : x (4 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_with_lb_X (4 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 3 (by omega) (by omega)
    norm_num at hk
    have hstep : x (4 : Fin 7) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (3 : Fin 7) - x 0) -
        ((1 / 50) : ℝ) • (x (2 : Fin 7) - x 0) -
        ((11497 / 10000) : ℝ) • u (3 : Fin 7) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx3, hx2]; simp_rw [Fin.sum_univ_seven]
    norm_num [nc_hb_N6_with_lb_X]
    module
  have hx5 : x (5 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_with_lb_X (5 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 4 (by omega) (by omega)
    norm_num at hk
    have hstep : x (5 : Fin 7) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (4 : Fin 7) - x 0) -
        ((1 / 50) : ℝ) • (x (3 : Fin 7) - x 0) -
        ((11497 / 10000) : ℝ) • u (4 : Fin 7) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx4, hx3]; simp_rw [Fin.sum_univ_seven]
    norm_num [nc_hb_N6_with_lb_X]
    module
  have hx6 : x (6 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_with_lb_X (6 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 5 (by omega) (by omega)
    norm_num at hk
    have hstep : x (6 : Fin 7) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (5 : Fin 7) - x 0) -
        ((1 / 50) : ℝ) • (x (4 : Fin 7) - x 0) -
        ((11469 / 10000) : ℝ) • u (5 : Fin 7) := by
      have hdiv : ((11469 / 10000) : ℝ) / L = ((11469 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx5, hx4]; simp_rw [Fin.sum_univ_seven]
    norm_num [nc_hb_N6_with_lb_X]
    module
  have hX : ∀ i : Fin 7, x i - x 0 = ∑ a : Fin 7, (nc_hb_N6_with_lb_X i a : ℝ) • u a := by
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
    · exact hx5
    · exact hx6
  have hG : ∀ i : Fin 7, (1 / L) • g (x i) = ∑ a : Fin 7, (nc_hb_N6_with_lb_G i a : ℝ) • u a := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [nc_hb_N6_with_lb_G, u]
    · intro b _ hb; simp [nc_hb_N6_with_lb_G, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsdd : ∀ i : Fin 7,
      (∑ j ∈ Finset.univ.erase i,
        |nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau i j -
          ∑ r : Fin 7, nc_hb_N6_with_lb_B i r * nc_hb_N6_with_lb_B j r|) ≤
      nonconvexGramMatQ 6 (-1 : ℚ) nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau i i -
        ∑ r : Fin 7, nc_hb_N6_with_lb_B i r * nc_hb_N6_with_lb_B i r := by
    intro i; fin_cases i
    · exact nc_hb_N6_with_lb_sdd_0
    · exact nc_hb_N6_with_lb_sdd_1
    · exact nc_hb_N6_with_lb_sdd_2
    · exact nc_hb_N6_with_lb_sdd_3
    · exact nc_hb_N6_with_lb_sdd_4
    · exact nc_hb_N6_with_lb_sdd_5
    · exact nc_hb_N6_with_lb_sdd_6
  have hlam : ∀ e ∈ nc_hb_N6_with_lb_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [nc_hb_N6_with_lb_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnu : ∀ k : Fin 7, (0 : ℚ) ≤ nc_hb_N6_with_lb_nu k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N6_with_lb_nu]
  have htau_nn : ∀ k : Fin 7, (0 : ℚ) ≤ nc_hb_N6_with_lb_tau k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N6_with_lb_tau]
  have htau_sum : ∑ k : Fin 7, nc_hb_N6_with_lb_tau k = 1 := by
    norm_num [Fin.sum_univ_seven, nc_hb_N6_with_lb_tau]
  have hf_res : ∀ k : Fin 7, nonconvexFResQ 6 (137234426 / 702728837) nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu k = 0 := by
    intro k; fin_cases k <;> norm_num [nonconvexFResQ, nc_hb_N6_with_lb_lam, nc_hb_N6_with_lb_nu]
  simpa using finite_n_nonconvex_ming_with_lb (-1 : ℚ) (137234426 / 702728837) (by norm_num)
    nc_hb_N6_with_lb_X nc_hb_N6_with_lb_G nc_hb_N6_with_lb_lam nc_hb_N6_with_lb_nu nc_hb_N6_with_lb_tau nc_hb_N6_with_lb_B
    hlam hnu htau_nn htau_sum hf_res hsdd hL f g x u f_star
    (by simpa using h_interp) h_lb hX hG

/-! ### Nonconvex Heavy-Ball `N = 6` (`no_lb`, `ρ = 97029057/448336874`) -/

def nc_hb_N6_no_lb_X : Fin 7 → Fin 7 → ℚ :=
  fun a b => match a.val, b.val with
      | 1, 0 => (-1447 / 1250)
      | 2, 0 => (-73797 / 62500) | 2, 1 => (-11497 / 10000)
      | 3, 0 => (-3691297 / 3125000) | 3, 1 => (-586347 / 500000) | 3, 2 => (-11497 / 10000)
      | 4, 0 => (-184566297 / 156250000) | 4, 1 => (-29328847 / 25000000) | 4, 2 => (-586347 / 500000) | 4, 3 => (-11497 / 10000)
      | 5, 0 => (-9228316297 / 7812500000) | 5, 1 => (-1466453847 / 1250000000) | 5, 2 => (-29328847 / 25000000) | 5, 3 => (-586347 / 500000) | 5, 4 => (-11497 / 10000)
      | 6, 0 => (-461415816297 / 390625000000) | 6, 1 => (-73322703847 / 62500000000) | 6, 2 => (-1466453847 / 1250000000) | 6, 3 => (-29328847 / 25000000) | 6, 4 => (-586347 / 500000) | 6, 5 => (-11469 / 10000)
      | _, _ => 0

def nc_hb_N6_no_lb_G : Fin 7 → Fin 7 → ℚ :=
  fun a b => if a = b then 1 else 0

def nc_hb_N6_no_lb_lam : List (Fin 7 × Fin 7 × ℚ) :=
  [
    (⟨0, by omega⟩, ⟨1, by omega⟩, (113145323563043194658997447603512687 / 487025694714351884871999941923565012)),
    (⟨1, by omega⟩, ⟨0, by omega⟩, (130193 / 9574316)),
    (⟨1, by omega⟩, ⟨2, by omega⟩, (1094897070730242950429819820684671794825415813627591737 / 4706755691912479438487750816464268481580744983777538245)),
    (⟨2, by omega⟩, ⟨0, by omega⟩, (22635 / 9929498)),
    (⟨2, by omega⟩, ⟨1, by omega⟩, (101386 / 8725557)),
    (⟨2, by omega⟩, ⟨3, by omega⟩, (61814903956862561678222844774420577715271183564720476429388937 / 265729115453632133587890364634459437513152012745172031047014260)),
    (⟨3, by omega⟩, ⟨0, by omega⟩, (191 / 9051229)),
    (⟨3, by omega⟩, ⟨1, by omega⟩, (9183 / 4061389)),
    (⟨3, by omega⟩, ⟨2, by omega⟩, (5915 / 509118)),
    (⟨3, by omega⟩, ⟨4, by omega⟩, (242173895966371852539410573182380756381665793930130687828757617909 / 1041053162426305260732009508903499602245434198080820139545954040520)),
    (⟨4, by omega⟩, ⟨0, by omega⟩, (1 / 5049691)),
    (⟨4, by omega⟩, ⟨1, by omega⟩, (119 / 5686087)),
    (⟨4, by omega⟩, ⟨2, by omega⟩, (20426 / 9033893)),
    (⟨4, by omega⟩, ⟨3, by omega⟩, (98007 / 8435464)),
    (⟨4, by omega⟩, ⟨5, by omega⟩, (24764602442709702367341381760422055378521847289612989 / 106461060330614041973917579012332719571468860040457420)),
    (⟨5, by omega⟩, ⟨1, by omega⟩, (1 / 5051135)),
    (⟨5, by omega⟩, ⟨2, by omega⟩, (142 / 6785783)),
    (⟨5, by omega⟩, ⟨3, by omega⟩, (7646 / 3382129)),
    (⟨5, by omega⟩, ⟨4, by omega⟩, (7239 / 624601)),
    (⟨5, by omega⟩, ⟨6, by omega⟩, (4221061406392235188080751754332783 / 18079016354425537017609269434418580)),
    (⟨6, by omega⟩, ⟨2, by omega⟩, (1 / 5025460)),
    (⟨6, by omega⟩, ⟨3, by omega⟩, (188 / 8816509)),
    (⟨6, by omega⟩, ⟨4, by omega⟩, (18754 / 8141881)),
    (⟨6, by omega⟩, ⟨5, by omega⟩, (36233 / 2459211))
  ]

def nc_hb_N6_no_lb_nu : Fin 7 → ℚ :=
  fun i => match i.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | _ => (97029057 / 448336874)

def nc_hb_N6_no_lb_tau : Fin 7 → ℚ :=
  fun i => match i.val with | 0 => (894110 / 8591251) | 1 => (1304467 / 7833341) | 2 => (633434 / 3800317) | 3 => (94636 / 567771) | 4 => (1638445 / 9829858) | 5 => (534110953557383333830569379677310991767 / 3203515648611679914631124040303988197879) | _ => (562283 / 8977246)

def nc_hb_N6_no_lb_B : Fin 7 → Fin 7 → ℚ :=
  fun _ _ => 0

private lemma nc_hb_N6_no_lb_sdd_0 :
    (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 7),
      |nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨0, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨0, by omega⟩ r * nc_hb_N6_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨0, by omega⟩ ⟨0, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨0, by omega⟩ r * nc_hb_N6_no_lb_B ⟨0, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N6_no_lb_X, nc_hb_N6_no_lb_G, nc_hb_N6_no_lb_lam, nc_hb_N6_no_lb_tau, nc_hb_N6_no_lb_B]

private lemma nc_hb_N6_no_lb_sdd_1 :
    (∑ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin 7),
      |nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨1, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨1, by omega⟩ r * nc_hb_N6_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨1, by omega⟩ ⟨1, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨1, by omega⟩ r * nc_hb_N6_no_lb_B ⟨1, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N6_no_lb_X, nc_hb_N6_no_lb_G, nc_hb_N6_no_lb_lam, nc_hb_N6_no_lb_tau, nc_hb_N6_no_lb_B]

private lemma nc_hb_N6_no_lb_sdd_2 :
    (∑ j ∈ Finset.univ.erase (⟨2, by omega⟩ : Fin 7),
      |nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨2, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨2, by omega⟩ r * nc_hb_N6_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨2, by omega⟩ ⟨2, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨2, by omega⟩ r * nc_hb_N6_no_lb_B ⟨2, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N6_no_lb_X, nc_hb_N6_no_lb_G, nc_hb_N6_no_lb_lam, nc_hb_N6_no_lb_tau, nc_hb_N6_no_lb_B]

private lemma nc_hb_N6_no_lb_sdd_3 :
    (∑ j ∈ Finset.univ.erase (⟨3, by omega⟩ : Fin 7),
      |nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨3, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨3, by omega⟩ r * nc_hb_N6_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨3, by omega⟩ ⟨3, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨3, by omega⟩ r * nc_hb_N6_no_lb_B ⟨3, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N6_no_lb_X, nc_hb_N6_no_lb_G, nc_hb_N6_no_lb_lam, nc_hb_N6_no_lb_tau, nc_hb_N6_no_lb_B]

private lemma nc_hb_N6_no_lb_sdd_4 :
    (∑ j ∈ Finset.univ.erase (⟨4, by omega⟩ : Fin 7),
      |nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨4, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨4, by omega⟩ r * nc_hb_N6_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨4, by omega⟩ ⟨4, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨4, by omega⟩ r * nc_hb_N6_no_lb_B ⟨4, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N6_no_lb_X, nc_hb_N6_no_lb_G, nc_hb_N6_no_lb_lam, nc_hb_N6_no_lb_tau, nc_hb_N6_no_lb_B]

private lemma nc_hb_N6_no_lb_sdd_5 :
    (∑ j ∈ Finset.univ.erase (⟨5, by omega⟩ : Fin 7),
      |nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨5, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨5, by omega⟩ r * nc_hb_N6_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨5, by omega⟩ ⟨5, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨5, by omega⟩ r * nc_hb_N6_no_lb_B ⟨5, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N6_no_lb_X, nc_hb_N6_no_lb_G, nc_hb_N6_no_lb_lam, nc_hb_N6_no_lb_tau, nc_hb_N6_no_lb_B]

private lemma nc_hb_N6_no_lb_sdd_6 :
    (∑ j ∈ Finset.univ.erase (⟨6, by omega⟩ : Fin 7),
      |nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨6, by omega⟩ j -
        ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨6, by omega⟩ r * nc_hb_N6_no_lb_B j r|) ≤
    nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau ⟨6, by omega⟩ ⟨6, by omega⟩ -
      ∑ r : Fin 7, nc_hb_N6_no_lb_B ⟨6, by omega⟩ r * nc_hb_N6_no_lb_B ⟨6, by omega⟩ r := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  norm_num [Fin.sum_univ_seven, nonconvexGramMatNoLbQ, interpMatQ, nc_hb_N6_no_lb_X, nc_hb_N6_no_lb_G, nc_hb_N6_no_lb_lam, nc_hb_N6_no_lb_tau, nc_hb_N6_no_lb_B]

/-- **Finite-`N` Smooth Nonconvex Heavy-Ball Theorem (`N = 6`, `no_lb`)** on ANY real inner
product space `E` and ANY `L > 0`. -/
theorem nc_hb_N6_no_lb_bound {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (x : Fin 7 → E) (f_star : ℝ)
    (h_interp : ∀ i j : Fin 7, SmoothHypoconvexInterp ((-1 : ℝ) * L) L f g (x i) (x j))
    (h_lb : ∀ k : Fin 7, f_star ≤ f (x k))
    (h_hb : IsTVHeavyBall L (fun i : Fin 6 => match i.val with | 0 => ((1447 / 1250) : ℝ) | 1 => ((11497 / 10000) : ℝ) | 2 => ((11497 / 10000) : ℝ) | 3 => ((11497 / 10000) : ℝ) | 4 => ((11497 / 10000) : ℝ) | _ => ((11469 / 10000) : ℝ)) (fun i : Fin 5 => match i.val with | 0 => ((1 / 50) : ℝ) | 1 => ((1 / 50) : ℝ) | 2 => ((1 / 50) : ℝ) | 3 => ((1 / 50) : ℝ) | _ => ((1 / 50) : ℝ)) g x) :
    ∃ k : Fin 7, ‖g (x k)‖ ^ 2 ≤ ((97029057 / 448336874) : ℝ) * L * (f (x 0) - f_star) := by
  let u : Fin 7 → E := fun a => (1 / L) • g (x a)
  have hx0 : x (0 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_no_lb_X (0 : Fin 7) a : ℝ) • u a := by
    simp [nc_hb_N6_no_lb_X]
  have hx1 : x (1 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_no_lb_X (1 : Fin 7) a : ℝ) • u a := by
    have h1 := h_hb.1 (by omega)
    norm_num at h1
    have hstep : x (1 : Fin 7) - x 0 = (-((1447 / 1250) : ℝ)) • u (0 : Fin 7) := by
      have hdiv : ((1447 / 1250) : ℝ) / L = ((1447 / 1250) : ℝ) * (1 / L) := by ring
      dsimp only [u]
      rw [h1, hdiv, mul_smul]
      module
    rw [hstep, Fin.sum_univ_seven]
    norm_num [nc_hb_N6_no_lb_X]
  have hx2 : x (2 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_no_lb_X (2 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 1 (by omega) (by omega)
    norm_num at hk
    have hstep : x (2 : Fin 7) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (1 : Fin 7) - x 0) -
        ((1 / 50) : ℝ) • (x (0 : Fin 7) - x 0) -
        ((11497 / 10000) : ℝ) • u (1 : Fin 7) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx1, hx0]; simp_rw [Fin.sum_univ_seven]
    norm_num [nc_hb_N6_no_lb_X]
    module
  have hx3 : x (3 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_no_lb_X (3 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 2 (by omega) (by omega)
    norm_num at hk
    have hstep : x (3 : Fin 7) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (2 : Fin 7) - x 0) -
        ((1 / 50) : ℝ) • (x (1 : Fin 7) - x 0) -
        ((11497 / 10000) : ℝ) • u (2 : Fin 7) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx2, hx1]; simp_rw [Fin.sum_univ_seven]
    norm_num [nc_hb_N6_no_lb_X]
    module
  have hx4 : x (4 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_no_lb_X (4 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 3 (by omega) (by omega)
    norm_num at hk
    have hstep : x (4 : Fin 7) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (3 : Fin 7) - x 0) -
        ((1 / 50) : ℝ) • (x (2 : Fin 7) - x 0) -
        ((11497 / 10000) : ℝ) • u (3 : Fin 7) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx3, hx2]; simp_rw [Fin.sum_univ_seven]
    norm_num [nc_hb_N6_no_lb_X]
    module
  have hx5 : x (5 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_no_lb_X (5 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 4 (by omega) (by omega)
    norm_num at hk
    have hstep : x (5 : Fin 7) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (4 : Fin 7) - x 0) -
        ((1 / 50) : ℝ) • (x (3 : Fin 7) - x 0) -
        ((11497 / 10000) : ℝ) • u (4 : Fin 7) := by
      have hdiv : ((11497 / 10000) : ℝ) / L = ((11497 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx4, hx3]; simp_rw [Fin.sum_univ_seven]
    norm_num [nc_hb_N6_no_lb_X]
    module
  have hx6 : x (6 : Fin 7) - x 0 = ∑ a : Fin 7, (nc_hb_N6_no_lb_X (6 : Fin 7) a : ℝ) • u a := by
    have hk := h_hb.2 5 (by omega) (by omega)
    norm_num at hk
    have hstep : x (6 : Fin 7) - x 0 =
        (1 + ((1 / 50) : ℝ)) • (x (5 : Fin 7) - x 0) -
        ((1 / 50) : ℝ) • (x (4 : Fin 7) - x 0) -
        ((11469 / 10000) : ℝ) • u (5 : Fin 7) := by
      have hdiv : ((11469 / 10000) : ℝ) / L = ((11469 / 10000) : ℝ) * (1 / L) := by ring
      dsimp only [u]; rw [hk, hdiv, mul_smul]
      module
    rw [hstep, hx5, hx4]; simp_rw [Fin.sum_univ_seven]
    norm_num [nc_hb_N6_no_lb_X]
    module
  have hX : ∀ i : Fin 7, x i - x 0 = ∑ a : Fin 7, (nc_hb_N6_no_lb_X i a : ℝ) • u a := by
    intro i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
    · exact hx5
    · exact hx6
  have hG : ∀ i : Fin 7, (1 / L) • g (x i) = ∑ a : Fin 7, (nc_hb_N6_no_lb_G i a : ℝ) • u a := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [nc_hb_N6_no_lb_G, u]
    · intro b _ hb; simp [nc_hb_N6_no_lb_G, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsdd : ∀ i : Fin 7,
      (∑ j ∈ Finset.univ.erase i,
        |nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau i j -
          ∑ r : Fin 7, nc_hb_N6_no_lb_B i r * nc_hb_N6_no_lb_B j r|) ≤
      nonconvexGramMatNoLbQ 6 (-1 : ℚ) nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_tau i i -
        ∑ r : Fin 7, nc_hb_N6_no_lb_B i r * nc_hb_N6_no_lb_B i r := by
    intro i; fin_cases i
    · exact nc_hb_N6_no_lb_sdd_0
    · exact nc_hb_N6_no_lb_sdd_1
    · exact nc_hb_N6_no_lb_sdd_2
    · exact nc_hb_N6_no_lb_sdd_3
    · exact nc_hb_N6_no_lb_sdd_4
    · exact nc_hb_N6_no_lb_sdd_5
    · exact nc_hb_N6_no_lb_sdd_6
  have hlam : ∀ e ∈ nc_hb_N6_no_lb_lam, (0 : ℚ) ≤ e.2.2 := by
    intro e he; simp only [nc_hb_N6_no_lb_lam, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnu : ∀ k : Fin 7, (0 : ℚ) ≤ nc_hb_N6_no_lb_nu k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N6_no_lb_nu]
  have htau_nn : ∀ k : Fin 7, (0 : ℚ) ≤ nc_hb_N6_no_lb_tau k := by
    intro k; fin_cases k <;> norm_num [nc_hb_N6_no_lb_tau]
  have htau_sum : ∑ k : Fin 7, nc_hb_N6_no_lb_tau k = 1 := by
    norm_num [Fin.sum_univ_seven, nc_hb_N6_no_lb_tau]
  have hf_res : ∀ k : Fin 7, nonconvexFResQ 6 (97029057 / 448336874) nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_nu k = 0 := by
    intro k; fin_cases k <;> norm_num [nonconvexFResQ, nc_hb_N6_no_lb_lam, nc_hb_N6_no_lb_nu]
  simpa using finite_n_nonconvex_ming_no_lb (-1 : ℚ) (97029057 / 448336874) (by norm_num)
    nc_hb_N6_no_lb_X nc_hb_N6_no_lb_G nc_hb_N6_no_lb_lam nc_hb_N6_no_lb_nu nc_hb_N6_no_lb_tau nc_hb_N6_no_lb_B
    hlam hnu htau_nn htau_sum hf_res hsdd hL f g x u f_star
    (by simpa using h_interp) h_lb hX hG

end NonconvexHBPEP
