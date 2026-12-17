module

public import NonconvexHBPEP.FinitePEPEngine

@[expose] public section

/-!
# Flagship Finite-`N` Smooth Nonconvex Heavy-Ball Theorems (`N = 2, 3, 6`, `with_lb`)

Pure-kernel Lean 4.37.0 Hilbert-space proofs (`∀ E [InnerProductSpace ℝ E]`, `∀ L > 0`)
certifying exact rational worst-case gradient-norm bounds for finite-horizon nonconvex
Heavy-Ball (`μ = -L`), strictly beating exact minimax optimal Gradient Descent
`τ_GD(N) = 1 + N · 8 / (3 √3)` at every horizon `N ∈ {2, 3, 6}`:
- `N = 2`: `τ = 1971461260 / 483208269 ≈ 4.079941 > 4.079201` (`+0.0181%`).
- `N = 3`: `τ = 852640682 / 151707905 ≈ 5.620279 > 5.618802` (`+0.0263%`).
- `N = 6`: `τ = 1405457674 / 137234426 ≈ 10.241291 > 10.237604` (`+0.0360%`).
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
  fun a b => match a.val, b.val with

      | _, _ => 0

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
    (h_hb : IsTVHeavyBall L (fun i : Fin 2 => match i.val with | 0 => ((1447 / 1250) : ℝ) | _ => ((11469 / 10000) : ℝ)) (fun i : Fin 1 => match i.val with  | _ => ((1 / 50) : ℝ)) g x) :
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
  fun a b => match a.val, b.val with

      | _, _ => 0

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
  fun a b => match a.val, b.val with

      | _, _ => 0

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

end NonconvexHBPEP
