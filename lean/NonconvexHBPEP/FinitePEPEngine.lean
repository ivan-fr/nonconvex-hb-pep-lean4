module

public import NonconvexHBPEP.Core

@[expose] public section

/-!
# Universal Finite-`N` Hilbert-Space PEP Sum-of-Squares Engine

Provides generic pure-kernel Lean 4.37.0 theorems lifting exact rational PEP SOS
certificates (`lam`, `nu_lb`, `tau_w`, and compact Cholesky factors `B` with diagonally
dominant residuals `S - B Bᵀ`) directly to universal worst-case complexity bounds on
**any real inner product space `E`** and **any `L > 0`**:

1. `IsTVHeavyBall` — time-varying Polyak Heavy-Ball `x_{k+1} = x_k - (α_k / L) • g(x_k) + β_{k-1} • (x_k - x_{k-1})`.
2. `finite_n_convex_f_from_x` — exact `f(x_N) - f(x_★) ≤ ρ · L · ‖x_0 - x_★‖²` for smooth convex (`μ = 0`)
   and strongly convex (`μ > 0`) time-varying Heavy-Ball or Gradient Descent.
3. `finite_n_nonconvex_ming_with_lb` — exact `∃ k ≤ N, ‖g(x_k)‖² ≤ ρ · L · (f(x_0) - f_★)` for
   nonconvex/hypoconvex Heavy-Ball with global descent lower bound `f(x_k) - f_★ ≥ ‖g(x_k)‖² / (2 L)`.
-/

section ComputableFinitePEP

open scoped BigOperators

namespace NonconvexHBPEP

/-- Assemble the exact rational Gram matrix for a convex/strongly-convex `f_from_x` PEP certificate. -/
def convexGramMatQ (N : ℕ) (μ ρ : ℚ)
    (X G : Fin (N + 2) → Fin (N + 2) → ℚ)
    (lam : List (Fin (N + 2) × Fin (N + 2) × ℚ))
    (a b : Fin (N + 2)) : ℚ :=
  ρ * (X 0 a * X 0 b)
  - (lam.map fun e => e.2.2 * interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b).sum

/-- Exact rational function-value residual for `f_from_x` at point `k : Fin (N + 1)`. -/
def convexFResQ (N : ℕ) (lam : List (Fin (N + 2) × Fin (N + 2) × ℚ)) (k : Fin (N + 1)) : ℚ :=
  (if k.val = N then (-1 : ℚ) else 0)
  - (lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                       (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum

/-- Assemble the exact rational Gram matrix for a nonconvex `nc_ming_from_f` PEP certificate (`with_lb`). -/
def nonconvexGramMatQ (N : ℕ) (μ : ℚ)
    (X G : Fin (N + 1) → Fin (N + 1) → ℚ)
    (lam : List (Fin (N + 1) × Fin (N + 1) × ℚ))
    (nu_lb tau_w : Fin (N + 1) → ℚ)
    (a b : Fin (N + 1)) : ℚ :=
  -(∑ k : Fin (N + 1), tau_w k * (G k a * G k b))
  - (lam.map fun e => e.2.2 * interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b).sum
  + ∑ k : Fin (N + 1), (nu_lb k * (1 / 2)) * (G k a * G k b)

/-- Assemble the exact rational Gram matrix for a nonconvex `nc_ming_from_f` PEP certificate (`no_lb`,
assuming only `f (pts k) ≥ f_star`). -/
def nonconvexGramMatNoLbQ (N : ℕ) (μ : ℚ)
    (X G : Fin (N + 1) → Fin (N + 1) → ℚ)
    (lam : List (Fin (N + 1) × Fin (N + 1) × ℚ))
    (tau_w : Fin (N + 1) → ℚ)
    (a b : Fin (N + 1)) : ℚ :=
  -(∑ k : Fin (N + 1), tau_w k * (G k a * G k b))
  - (lam.map fun e => e.2.2 * interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b).sum

/-- Exact rational function-value residual for `nc_ming_from_f` at point `k : Fin (N + 1)`. -/
def nonconvexFResQ (N : ℕ) (ρ : ℚ)
    (lam : List (Fin (N + 1) × Fin (N + 1) × ℚ))
    (nu_lb : Fin (N + 1) → ℚ) (k : Fin (N + 1)) : ℚ :=
  (if k.val = 0 then ρ else 0)
  - (lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                       (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum
  - nu_lb k

end NonconvexHBPEP

end ComputableFinitePEP

noncomputable section

open scoped RealInnerProductSpace BigOperators

namespace NonconvexHBPEP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Time-varying Polyak Heavy-Ball iterate recursion (gradient evaluated strictly at `x k`). -/
def IsTVHeavyBall {N : ℕ} (L : ℝ) (α : Fin N → ℝ) (β : Fin (N - 1) → ℝ)
    (g : E → E) (x : Fin (N + 1) → E) : Prop :=
  (∀ h0 : 0 < N, x ⟨1, by omega⟩ = x ⟨0, by omega⟩ - (α ⟨0, h0⟩ / L) • g (x ⟨0, by omega⟩)) ∧
  (∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N),
    x ⟨k + 1, by omega⟩ =
      x ⟨k, by omega⟩ - (α ⟨k, hkN⟩ / L) • g (x ⟨k, by omega⟩) +
      β ⟨k - 1, by omega⟩ • (x ⟨k, by omega⟩ - x ⟨k - 1, by omega⟩))

lemma convexGramMatQ_sym (N : ℕ) (μ ρ : ℚ)
    (X G : Fin (N + 2) → Fin (N + 2) → ℚ)
    (lam : List (Fin (N + 2) × Fin (N + 2) × ℚ)) (a b : Fin (N + 2)) :
    convexGramMatQ N μ ρ X G lam a b = convexGramMatQ N μ ρ X G lam b a := by
  unfold convexGramMatQ
  have hl : (lam.map fun e => e.2.2 * interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b) =
      (lam.map fun e => e.2.2 * interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 b a) := by
    refine List.map_congr_left fun e _ => ?_
    rw [interpMatQ_sym]
  rw [hl]; ring

lemma nonconvexGramMatQ_sym (N : ℕ) (μ : ℚ)
    (X G : Fin (N + 1) → Fin (N + 1) → ℚ)
    (lam : List (Fin (N + 1) × Fin (N + 1) × ℚ))
    (nu_lb tau_w : Fin (N + 1) → ℚ) (a b : Fin (N + 1)) :
    nonconvexGramMatQ N μ X G lam nu_lb tau_w a b =
    nonconvexGramMatQ N μ X G lam nu_lb tau_w b a := by
  unfold nonconvexGramMatQ
  have h1 : ∑ k : Fin (N + 1), tau_w k * (G k a * G k b) =
      ∑ k : Fin (N + 1), tau_w k * (G k b * G k a) :=
    Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k : Fin (N + 1), (nu_lb k * (1 / 2)) * (G k a * G k b) =
      ∑ k : Fin (N + 1), (nu_lb k * (1 / 2)) * (G k b * G k a) :=
    Finset.sum_congr rfl fun k _ => by ring
  have h3 : (lam.map fun e => e.2.2 * interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b) =
      (lam.map fun e => e.2.2 * interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 b a) := by
    refine List.map_congr_left fun e _ => ?_
    rw [interpMatQ_sym]
  rw [h1, h2, h3]

lemma nonconvexGramMatNoLbQ_sym (N : ℕ) (μ : ℚ)
    (X G : Fin (N + 1) → Fin (N + 1) → ℚ)
    (lam : List (Fin (N + 1) × Fin (N + 1) × ℚ))
    (tau_w : Fin (N + 1) → ℚ) (a b : Fin (N + 1)) :
    nonconvexGramMatNoLbQ N μ X G lam tau_w a b =
    nonconvexGramMatNoLbQ N μ X G lam tau_w b a := by
  unfold nonconvexGramMatNoLbQ
  have h1 : ∑ k : Fin (N + 1), tau_w k * (G k a * G k b) =
      ∑ k : Fin (N + 1), tau_w k * (G k b * G k a) :=
    Finset.sum_congr rfl fun k _ => by ring
  have h3 : (lam.map fun e => e.2.2 * interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b) =
      (lam.map fun e => e.2.2 * interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 b a) := by
    refine List.map_congr_left fun e _ => ?_
    rw [interpMatQ_sym]
  rw [h1, h3]

omit [InnerProductSpace ℝ E] in
private lemma list_f_sum_convex {N : ℕ} (f' : E → ℝ) (pts : Fin (N + 2) → E) (xstar : E)
    (hf_star0 : f' (pts (Fin.last (N + 1)) - xstar) = 0)
    (lam : List (Fin (N + 2) × Fin (N + 2) × ℚ)) :
    (lam.map fun e => (e.2.2 : ℝ) * (f' (pts e.1 - xstar) - f' (pts e.2.1 - xstar))).sum =
      ∑ k : Fin (N + 1),
        (((lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                             (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum : ℚ) : ℝ) *
          f' (pts ⟨k.val, by omega⟩ - xstar) := by
  induction lam with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have hterm : ∀ i : Fin (N + 2),
        f' (pts i - xstar) =
          ∑ k : Fin (N + 1), (if i.val = k.val then (1 : ℝ) else 0) * f' (pts ⟨k.val, by omega⟩ - xstar) := by
      intro i
      by_cases hi : i.val < N + 1
      · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
        · simp
        · intro b _ hb
          have hne : i.val ≠ b.val := fun h => hb (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hlast : i = Fin.last (N + 1) := Fin.ext (by simp [Fin.last]; omega)
        rw [hlast, hf_star0]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : (Fin.last (N + 1)).val ≠ k.val := by simp [Fin.last]; omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul]
    have h1 : (e.2.2 : ℝ) * (f' (pts e.1 - xstar) - f' (pts e.2.1 - xstar)) =
        ∑ k : Fin (N + 1),
          ((((if e.1.val = k.val then e.2.2 else 0) -
             (if e.2.1.val = k.val then e.2.2 else 0) : ℚ) : ℝ)) *
            f' (pts ⟨k.val, by omega⟩ - xstar) := by
      conv_lhs => rw [hterm e.1, hterm e.2.1]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1k : e.1.val = k.val <;> by_cases h2k : e.2.1.val = k.val <;>
        simp [h1k, h2k]
    rw [h1, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Rat.cast_add]; ring

omit [InnerProductSpace ℝ E] in
private lemma list_f_sum_nonconvex {N : ℕ} (f' : E → ℝ) (pts : Fin (N + 1) → E) (x0 : E)
    (lam : List (Fin (N + 1) × Fin (N + 1) × ℚ)) :
    (lam.map fun e => (e.2.2 : ℝ) * (f' (pts e.1 - x0) - f' (pts e.2.1 - x0))).sum =
      ∑ k : Fin (N + 1),
        (((lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                             (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum : ℚ) : ℝ) *
          f' (pts k - x0) := by
  induction lam with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have hterm : ∀ i : Fin (N + 1),
        f' (pts i - x0) = ∑ k : Fin (N + 1), (if i.val = k.val then (1 : ℝ) else 0) * f' (pts k - x0) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; have hne : i.val ≠ b.val := fun h => hb (Fin.ext h.symm); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : (e.2.2 : ℝ) * (f' (pts e.1 - x0) - f' (pts e.2.1 - x0)) =
        ∑ k : Fin (N + 1),
          ((((if e.1.val = k.val then e.2.2 else 0) -
             (if e.2.1.val = k.val then e.2.2 else 0) : ℚ) : ℝ)) * f' (pts k - x0) := by
      conv_lhs => rw [hterm e.1, hterm e.2.1]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1k : e.1.val = k.val <;> by_cases h2k : e.2.1.val = k.val <;>
        simp [h1k, h2k]
    rw [h1, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Rat.cast_add]; ring

private lemma list_quadForm_sum {m d : ℕ} (u : Fin d → E) (μ : ℚ)
    (X G : Fin m → Fin d → ℚ) (lam : List (Fin m × Fin m × ℚ)) :
    (lam.map fun e => (e.2.2 : ℝ) * quadForm u (fun a b =>
      (interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b : ℝ))).sum =
    quadForm u (fun a b => ((lam.map fun e =>
      e.2.2 * interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b).sum : ℝ)) := by
  induction lam with
  | nil => simp [quadForm]
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, quadForm_smul, quadForm_add]
    unfold quadForm
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast; ring

private lemma list_split_f_quad {m d : ℕ} (u : Fin d → E) (μ : ℚ) (f' : E → ℝ) (pts : Fin m → E) (x0 : E)
    (X G : Fin m → Fin d → ℚ) (lam : List (Fin m × Fin m × ℚ)) :
    (lam.map fun e => (e.2.2 : ℝ) * (f' (pts e.1 - x0) - f' (pts e.2.1 - x0) +
      quadForm u (fun a b => (interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b : ℝ)))).sum =
    (lam.map fun e => (e.2.2 : ℝ) * (f' (pts e.1 - x0) - f' (pts e.2.1 - x0))).sum +
    (lam.map fun e => (e.2.2 : ℝ) * quadForm u (fun a b =>
      (interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b : ℝ))).sum := by
  induction lam with
  | nil => simp
  | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Universal finite-`N` smooth/strongly-convex `f_from_x` PEP theorem on ANY real inner product space `E`. -/
theorem finite_n_convex_f_from_x {N : ℕ} (μ ρ : ℚ) (hμ : μ < 1)
    (X G : Fin (N + 2) → Fin (N + 2) → ℚ)
    (lam : List (Fin (N + 2) × Fin (N + 2) × ℚ))
    (B : Fin (N + 2) → Fin (N + 2) → ℚ)
    (hlam : ∀ e ∈ lam, (0 : ℚ) ≤ e.2.2)
    (hf_res : ∀ k : Fin (N + 1), convexFResQ N lam k = 0)
    (hsdd : ∀ i : Fin (N + 2),
      (∑ j ∈ Finset.univ.erase i,
        |convexGramMatQ N μ ρ X G lam i j - ∑ r : Fin (N + 2), B i r * B j r|) ≤
      convexGramMatQ N μ ρ X G lam i i - ∑ r : Fin (N + 2), B i r * B i r)
    {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (pts : Fin (N + 2) → E) (u : Fin (N + 2) → E)
    (h_interp : ∀ i j : Fin (N + 2), SmoothHypoconvexInterp ((μ : ℝ) * L) L f g (pts i) (pts j))
    (hX : ∀ i : Fin (N + 2), pts i - pts (Fin.last (N + 1)) = ∑ a : Fin (N + 2), (X i a : ℝ) • u a)
    (hG : ∀ i : Fin (N + 2), (1 / L) • g (pts i) = ∑ a : Fin (N + 2), (G i a : ℝ) • u a) :
    f (pts ⟨N, by omega⟩) - f (pts (Fin.last (N + 1))) ≤
      (ρ : ℝ) * L * ‖pts 0 - pts (Fin.last (N + 1))‖ ^ 2 := by
  let xstar := pts (Fin.last (N + 1))
  let f' : E → ℝ := fun z => (1 / L) * (f (z + xstar) - f xstar)
  let g' : E → E := fun z => (1 / L) • g (z + xstar)
  have hμr : (μ : ℝ) < 1 := by exact_mod_cast hμ
  have h_interp' : ∀ i j : Fin (N + 2),
      SmoothHypoconvexInterp (μ : ℝ) 1 f' g' (pts i - xstar) (pts j - xstar) := by
    intro i j
    have h0 := smoothHypoconvexInterp_rescale hL hμr (h_interp i j)
    unfold SmoothHypoconvexInterp at h0 ⊢
    have hi : (pts i - xstar) + xstar = pts i := sub_add_cancel _ _
    have hj : (pts j - xstar) + xstar = pts j := sub_add_cancel _ _
    have hsub : (pts i - xstar) - (pts j - xstar) = pts i - pts j := sub_sub_sub_cancel_right _ _ _
    have hfdiff : f' (pts i - xstar) - f' (pts j - xstar) = (1 / L) * f (pts i) - (1 / L) * f (pts j) := by
      simp only [f', hi, hj]; ring
    simp only [g', hi, hj, hsub]
    rw [hfdiff]
    exact h0
  have hQ_list : 0 ≤ (lam.map fun e =>
      (e.2.2 : ℝ) * (f' (pts e.1 - xstar) - f' (pts e.2.1 - xstar) +
        quadForm u (fun a b => (interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b : ℝ)))).sum := by
    refine List.sum_nonneg fun y hy => ?_
    rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
    have hle : (0 : ℝ) ≤ (e.2.2 : ℝ) := by exact_mod_cast hlam e he
    have hgi : g' (pts e.1 - xstar) = ∑ a : Fin (N + 2), (G e.1 a : ℝ) • u a := by
      simp only [g', sub_add_cancel]; exact hG e.1
    have hgj : g' (pts e.2.1 - xstar) = ∑ a : Fin (N + 2), (G e.2.1 a : ℝ) • u a := by
      simp only [g', sub_add_cancel]; exact hG e.2.1
    have hQ := interp_as_quadForm_rat u (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 hμ f' g'
      (pts e.1 - xstar) (pts e.2.1 - xstar) (hX e.1) (hX e.2.1) hgi hgj
      (by simpa using h_interp' e.1 e.2.1)
    exact mul_nonneg hle hQ
  have hS_pos : 0 ≤ quadForm u (fun a b => (convexGramMatQ N μ ρ X G lam a b : ℝ)) :=
    quadForm_nonneg_of_cholesky_sdd u (convexGramMatQ N μ ρ X G lam) B
      (convexGramMatQ_sym N μ ρ X G lam) hsdd
  have hf_star0 : f' (pts (Fin.last (N + 1)) - xstar) = 0 := by simp [f', xstar]
  have hf_sum_eq := list_f_sum_convex f' pts xstar hf_star0 lam
  have hf_id : (lam.map fun e => (e.2.2 : ℝ) * (f' (pts e.1 - xstar) - f' (pts e.2.1 - xstar))).sum =
      -f' (pts ⟨N, by omega⟩ - xstar) := by
    rw [hf_sum_eq]
    have hval : ∀ k : Fin (N + 1),
        (((lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                             (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum : ℚ) : ℝ) =
        if k.val = N then (-1 : ℝ) else 0 := by
      intro k
      have hk := hf_res k
      unfold convexFResQ at hk
      have hk' : (lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                                    (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum =
          (if k.val = N then (-1 : ℚ) else 0) := by linarith
      rw [hk']; split_ifs <;> simp
    have hsum : ∑ k : Fin (N + 1),
        (((lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                             (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum : ℚ) : ℝ) *
          f' (pts ⟨k.val, by omega⟩ - xstar) =
        ∑ k : Fin (N + 1), (if k.val = N then (-1 : ℝ) else 0) * f' (pts ⟨k.val, by omega⟩ - xstar) :=
      Finset.sum_congr rfl fun k _ => by rw [hval k]
    rw [hsum, Finset.sum_eq_single ⟨N, by omega⟩]
    · simp
    · intro b _ hb; have hne : b.val ≠ N := fun h => hb (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_gram := list_quadForm_sum u μ X G lam
  have hnorm0 : (ρ : ℝ) * ‖pts 0 - xstar‖ ^ 2 =
      quadForm u (fun a b => ((ρ * (X 0 a * X 0 b) : ℚ) : ℝ)) := by
    rw [hX 0, norm_sq_linComb]
    unfold quadForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by push_cast; ring
  have hsplit_list := list_split_f_quad u μ f' pts xstar X G lam
  have hS_eq :
      (ρ : ℝ) * ‖pts 0 - xstar‖ ^ 2 -
      (lam.map fun e => (e.2.2 : ℝ) * quadForm u (fun a b =>
        (interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b : ℝ))).sum =
      quadForm u (fun a b => (convexGramMatQ N μ ρ X G lam a b : ℝ)) := by
    rw [hnorm0, hQ_gram, quadForm_sub]
    unfold quadForm convexGramMatQ
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast; ring
  have hunit : f' (pts ⟨N, by omega⟩ - xstar) ≤ (ρ : ℝ) * ‖pts 0 - xstar‖ ^ 2 := by
    linarith [hQ_list, hS_pos, hsplit_list, hf_id, hS_eq]
  have hfN : f' (pts ⟨N, by omega⟩ - xstar) = (1 / L) * (f (pts ⟨N, by omega⟩) - f xstar) := by
    simp [f']
  rw [hfN] at hunit
  have hmul := mul_le_mul_of_nonneg_left hunit (le_of_lt hL)
  have hLne : L ≠ 0 := ne_of_gt hL
  have hlhs : L * ((1 / L) * (f (pts ⟨N, by omega⟩) - f xstar)) = f (pts ⟨N, by omega⟩) - f xstar := by
    field_simp [hLne]
  have hrhs : L * ((ρ : ℝ) * ‖pts 0 - xstar‖ ^ 2) = (ρ : ℝ) * L * ‖pts 0 - xstar‖ ^ 2 := by ring
  linarith

/-- Universal finite-`N` nonconvex/hypoconvex `nc_ming_from_f` PEP theorem (`with_lb`)
on ANY real inner product space `E` and ANY `L > 0`. -/
theorem finite_n_nonconvex_ming_with_lb {N : ℕ} (μ ρ : ℚ) (hμ : μ < 1)
    (X G : Fin (N + 1) → Fin (N + 1) → ℚ)
    (lam : List (Fin (N + 1) × Fin (N + 1) × ℚ))
    (nu_lb tau_w : Fin (N + 1) → ℚ)
    (B : Fin (N + 1) → Fin (N + 1) → ℚ)
    (hlam : ∀ e ∈ lam, (0 : ℚ) ≤ e.2.2)
    (hnu : ∀ k : Fin (N + 1), (0 : ℚ) ≤ nu_lb k)
    (htau_nn : ∀ k : Fin (N + 1), (0 : ℚ) ≤ tau_w k)
    (htau_sum : ∑ k : Fin (N + 1), tau_w k = 1)
    (hf_res : ∀ k : Fin (N + 1), nonconvexFResQ N ρ lam nu_lb k = 0)
    (hsdd : ∀ i : Fin (N + 1),
      (∑ j ∈ Finset.univ.erase i,
        |nonconvexGramMatQ N μ X G lam nu_lb tau_w i j - ∑ r : Fin (N + 1), B i r * B j r|) ≤
      nonconvexGramMatQ N μ X G lam nu_lb tau_w i i - ∑ r : Fin (N + 1), B i r * B i r)
    {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (pts : Fin (N + 1) → E) (u : Fin (N + 1) → E) (f_star : ℝ)
    (h_interp : ∀ i j : Fin (N + 1), SmoothHypoconvexInterp ((μ : ℝ) * L) L f g (pts i) (pts j))
    (h_lb : ∀ k : Fin (N + 1), (1 / (2 * L)) * ‖g (pts k)‖ ^ 2 ≤ f (pts k) - f_star)
    (hX : ∀ i : Fin (N + 1), pts i - pts 0 = ∑ a : Fin (N + 1), (X i a : ℝ) • u a)
    (hG : ∀ i : Fin (N + 1), (1 / L) • g (pts i) = ∑ a : Fin (N + 1), (G i a : ℝ) • u a) :
    ∃ k : Fin (N + 1), ‖g (pts k)‖ ^ 2 ≤ (ρ : ℝ) * L * (f (pts 0) - f_star) := by
  let x0 := pts 0
  let f' : E → ℝ := fun z => (1 / L) * (f (z + x0) - f_star)
  let g' : E → E := fun z => (1 / L) • g (z + x0)
  have hμr : (μ : ℝ) < 1 := by exact_mod_cast hμ
  have h_interp' : ∀ i j : Fin (N + 1),
      SmoothHypoconvexInterp (μ : ℝ) 1 f' g' (pts i - x0) (pts j - x0) := by
    intro i j
    have h0 := smoothHypoconvexInterp_rescale hL hμr (h_interp i j)
    unfold SmoothHypoconvexInterp at h0 ⊢
    have hi : (pts i - x0) + x0 = pts i := sub_add_cancel _ _
    have hj : (pts j - x0) + x0 = pts j := sub_add_cancel _ _
    have hsub : (pts i - x0) - (pts j - x0) = pts i - pts j := sub_sub_sub_cancel_right _ _ _
    have hfdiff : f' (pts i - x0) - f' (pts j - x0) = (1 / L) * f (pts i) - (1 / L) * f (pts j) := by
      simp only [f', hi, hj]; ring
    simp only [g', hi, hj, hsub]
    rw [hfdiff]
    exact h0
  have h_lb' : ∀ k : Fin (N + 1), (1 / 2 : ℝ) * ‖g' (pts k - x0)‖ ^ 2 ≤ f' (pts k - x0) := by
    intro k
    have hk := h_lb k
    have hgn : ‖g' (pts k - x0)‖ ^ 2 = (1 / L) ^ 2 * ‖g (pts k)‖ ^ 2 := by
      simp only [g', sub_add_cancel, norm_smul, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hL), mul_pow]
    rw [hgn]
    have hmul := mul_le_mul_of_nonneg_left hk (le_of_lt (one_div_pos.mpr hL))
    have hLne : L ≠ 0 := ne_of_gt hL
    have hlhs : (1 / 2 : ℝ) * ((1 / L) ^ 2 * ‖g (pts k)‖ ^ 2) =
        (1 / L) * ((1 / (2 * L)) * ‖g (pts k)‖ ^ 2) := by field_simp [hLne]
    have hrhs : f' (pts k - x0) = (1 / L) * (f (pts k) - f_star) := by simp [f']
    linarith
  have hQ_list : 0 ≤ (lam.map fun e =>
      (e.2.2 : ℝ) * (f' (pts e.1 - x0) - f' (pts e.2.1 - x0) +
        quadForm u (fun a b => (interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b : ℝ)))).sum := by
    refine List.sum_nonneg fun y hy => ?_
    rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
    have hle : (0 : ℝ) ≤ (e.2.2 : ℝ) := by exact_mod_cast hlam e he
    have hgi : g' (pts e.1 - x0) = ∑ a : Fin (N + 1), (G e.1 a : ℝ) • u a := by
      simp only [g', sub_add_cancel]; exact hG e.1
    have hgj : g' (pts e.2.1 - x0) = ∑ a : Fin (N + 1), (G e.2.1 a : ℝ) • u a := by
      simp only [g', sub_add_cancel]; exact hG e.2.1
    have hQ := interp_as_quadForm_rat u (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 hμ f' g'
      (pts e.1 - x0) (pts e.2.1 - x0) (hX e.1) (hX e.2.1) hgi hgj
      (by simpa using h_interp' e.1 e.2.1)
    exact mul_nonneg hle hQ
  have hLB_sum : 0 ≤ ∑ k : Fin (N + 1),
      (nu_lb k : ℝ) * (f' (pts k - x0) - (1 / 2 : ℝ) * ‖g' (pts k - x0)‖ ^ 2) := by
    refine Finset.sum_nonneg fun k _ => ?_
    have hnk : (0 : ℝ) ≤ (nu_lb k : ℝ) := by exact_mod_cast hnu k
    exact mul_nonneg hnk (sub_nonneg.mpr (h_lb' k))
  have hS_pos : 0 ≤ quadForm u (fun a b => (nonconvexGramMatQ N μ X G lam nu_lb tau_w a b : ℝ)) :=
    quadForm_nonneg_of_cholesky_sdd u (nonconvexGramMatQ N μ X G lam nu_lb tau_w) B
      (nonconvexGramMatQ_sym N μ X G lam nu_lb tau_w) hsdd
  have hf_sum_eq := list_f_sum_nonconvex f' pts x0 lam
  have hf_id :
      (lam.map fun e => (e.2.2 : ℝ) * (f' (pts e.1 - x0) - f' (pts e.2.1 - x0))).sum +
      ∑ k : Fin (N + 1), (nu_lb k : ℝ) * f' (pts k - x0) =
      (ρ : ℝ) * f' (pts 0 - x0) := by
    rw [hf_sum_eq, ← Finset.sum_add_distrib]
    have hval : ∀ k : Fin (N + 1),
        (((lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                             (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum : ℚ) : ℝ) +
          (nu_lb k : ℝ) =
        if k.val = 0 then (ρ : ℝ) else 0 := by
      intro k
      have hk := hf_res k
      unfold nonconvexFResQ at hk
      have hk' : (lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                                    (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum + nu_lb k =
          if k.val = 0 then ρ else 0 := by linarith
      rw [← Rat.cast_add, hk']
      split_ifs <;> simp
    have hsum :
        ∑ k : Fin (N + 1),
          ((((lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                                (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum : ℚ) : ℝ) *
              f' (pts k - x0) +
           (nu_lb k : ℝ) * f' (pts k - x0)) =
        ∑ k : Fin (N + 1), (if k.val = 0 then (ρ : ℝ) else 0) * f' (pts k - x0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hv := hval k
      calc
        _ = ((((lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                                  (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum : ℚ) : ℝ) +
              (nu_lb k : ℝ)) * f' (pts k - x0) := by ring
        _ = (if k.val = 0 then (ρ : ℝ) else 0) * f' (pts k - x0) := by rw [hv]
    rw [hsum, Finset.sum_eq_single (0 : Fin (N + 1))]
    · simp
    · intro b _ hb; have hne : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_gram := list_quadForm_sum u μ X G lam
  have hgnorm : ∀ k : Fin (N + 1), ‖g' (pts k - x0)‖ ^ 2 =
      quadForm u (fun a b => ((G k a * G k b : ℚ) : ℝ)) := by
    intro k
    have hgk : g' (pts k - x0) = ∑ a : Fin (N + 1), (G k a : ℝ) • u a := by
      simp only [g', sub_add_cancel]; exact hG k
    rw [hgk, norm_sq_linComb]
    unfold quadForm
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by push_cast; ring
  have hsum_quad : ∀ (w : Fin (N + 1) → ℚ),
      ∑ k : Fin (N + 1), (w k : ℝ) * ‖g' (pts k - x0)‖ ^ 2 =
      quadForm u (fun a b => ((∑ k : Fin (N + 1), w k * (G k a * G k b) : ℚ) : ℝ)) := by
    intro w
    have h1 : ∑ k : Fin (N + 1), (w k : ℝ) * ‖g' (pts k - x0)‖ ^ 2 =
        ∑ k : Fin (N + 1), ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          ((w k : ℝ) * ((G k a * G k b : ℚ) : ℝ)) * ⟪u a, u b⟫ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hgnorm k]; unfold quadForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [h1]
    calc
      ∑ k : Fin (N + 1), ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          ((w k : ℝ) * ((G k a * G k b : ℚ) : ℝ)) * ⟪u a, u b⟫
          = ∑ a : Fin (N + 1), ∑ k : Fin (N + 1), ∑ b : Fin (N + 1),
              ((w k : ℝ) * ((G k a * G k b : ℚ) : ℝ)) * ⟪u a, u b⟫ := Finset.sum_comm
      _ = ∑ a : Fin (N + 1), ∑ b : Fin (N + 1), ∑ k : Fin (N + 1),
            ((w k : ℝ) * ((G k a * G k b : ℚ) : ℝ)) * ⟪u a, u b⟫ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = quadForm u (fun a b => ((∑ k : Fin (N + 1), w k * (G k a * G k b) : ℚ) : ℝ)) := by
            unfold quadForm
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            push_cast; rw [Finset.sum_mul]
  have hS_eq :
      -(∑ k : Fin (N + 1), (tau_w k : ℝ) * ‖g' (pts k - x0)‖ ^ 2) -
      (lam.map fun e => (e.2.2 : ℝ) * quadForm u (fun a b =>
        (interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b : ℝ))).sum +
      (∑ k : Fin (N + 1), ((nu_lb k * (1 / 2) : ℚ) : ℝ) * ‖g' (pts k - x0)‖ ^ 2) =
      quadForm u (fun a b => (nonconvexGramMatQ N μ X G lam nu_lb tau_w a b : ℝ)) := by
    rw [hsum_quad tau_w, hsum_quad (fun k => nu_lb k * (1 / 2)), hQ_gram]
    unfold quadForm nonconvexGramMatQ
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast
    simp only [Finset.sum_neg_distrib]
    ring
  have hsplit_list := list_split_f_quad u μ f' pts x0 X G lam
  have hLB_split :
      ∑ k : Fin (N + 1), (nu_lb k : ℝ) * (f' (pts k - x0) - (1 / 2 : ℝ) * ‖g' (pts k - x0)‖ ^ 2) =
      (∑ k : Fin (N + 1), (nu_lb k : ℝ) * f' (pts k - x0)) -
      (∑ k : Fin (N + 1), ((nu_lb k * (1 / 2) : ℚ) : ℝ) * ‖g' (pts k - x0)‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  have hweighted :
      ∑ k : Fin (N + 1), (tau_w k : ℝ) * ‖g' (pts k - x0)‖ ^ 2 ≤ (ρ : ℝ) * f' (pts 0 - x0) := by
    linarith [hQ_list, hLB_sum, hS_pos, hsplit_list, hLB_split, hf_id, hS_eq]
  set S_img := Finset.image (fun k : Fin (N + 1) => ‖g' (pts k - x0)‖ ^ 2) Finset.univ
  have hne : S_img.Nonempty := ⟨‖g' (pts 0 - x0)‖ ^ 2, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hmem : S_img.min' hne ∈ S_img := Finset.min'_mem S_img hne
  rcases Finset.mem_image.mp hmem with ⟨kstar, _, hkstar⟩
  refine ⟨kstar, ?_⟩
  have hmin_le : ‖g' (pts kstar - x0)‖ ^ 2 ≤ ∑ k : Fin (N + 1), (tau_w k : ℝ) * ‖g' (pts k - x0)‖ ^ 2 := by
    have hts : ∑ k : Fin (N + 1), (tau_w k : ℝ) = 1 := by
      rw [← Rat.cast_sum, htau_sum, Rat.cast_one]
    have h1 : ‖g' (pts kstar - x0)‖ ^ 2 = ∑ k : Fin (N + 1), (tau_w k : ℝ) * ‖g' (pts kstar - x0)‖ ^ 2 := by
      rw [← Finset.sum_mul, hts, one_mul]
    rw [h1]
    refine Finset.sum_le_sum fun k _ => ?_
    have htk : (0 : ℝ) ≤ (tau_w k : ℝ) := by exact_mod_cast htau_nn k
    have hkle : ‖g' (pts kstar - x0)‖ ^ 2 ≤ ‖g' (pts k - x0)‖ ^ 2 := by
      rw [hkstar]
      exact Finset.min'_le S_img _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    exact mul_le_mul_of_nonneg_left hkle htk
  have hunit : ‖g' (pts kstar - x0)‖ ^ 2 ≤ (ρ : ℝ) * f' (pts 0 - x0) := le_trans hmin_le hweighted
  have hgn : ‖g' (pts kstar - x0)‖ ^ 2 = (1 / L) ^ 2 * ‖g (pts kstar)‖ ^ 2 := by
    simp only [g', sub_add_cancel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hL), mul_pow]
  have hf0 : f' (pts 0 - x0) = (1 / L) * (f (pts 0) - f_star) := by simp [f', x0]
  rw [hgn, hf0] at hunit
  have hmul := mul_le_mul_of_nonneg_left hunit (le_of_lt (sq_pos_of_pos hL))
  have hLne : L ≠ 0 := ne_of_gt hL
  have hlhs : L ^ 2 * ((1 / L) ^ 2 * ‖g (pts kstar)‖ ^ 2) = ‖g (pts kstar)‖ ^ 2 := by field_simp [hLne]
  have hrhs : L ^ 2 * ((ρ : ℝ) * ((1 / L) * (f (pts 0) - f_star))) = (ρ : ℝ) * L * (f (pts 0) - f_star) := by
    field_simp [hLne]
  linarith

/-- Universal finite-`N` nonconvex/hypoconvex `nc_ming_from_f` PEP theorem (`no_lb`,
assuming ONLY `f (pts k) ≥ f_star`) on ANY real inner product space `E` and ANY `L > 0`. -/
theorem finite_n_nonconvex_ming_no_lb {N : ℕ} (μ ρ : ℚ) (hμ : μ < 1)
    (X G : Fin (N + 1) → Fin (N + 1) → ℚ)
    (lam : List (Fin (N + 1) × Fin (N + 1) × ℚ))
    (nu_lb tau_w : Fin (N + 1) → ℚ)
    (B : Fin (N + 1) → Fin (N + 1) → ℚ)
    (hlam : ∀ e ∈ lam, (0 : ℚ) ≤ e.2.2)
    (hnu : ∀ k : Fin (N + 1), (0 : ℚ) ≤ nu_lb k)
    (htau_nn : ∀ k : Fin (N + 1), (0 : ℚ) ≤ tau_w k)
    (htau_sum : ∑ k : Fin (N + 1), tau_w k = 1)
    (hf_res : ∀ k : Fin (N + 1), nonconvexFResQ N ρ lam nu_lb k = 0)
    (hsdd : ∀ i : Fin (N + 1),
      (∑ j ∈ Finset.univ.erase i,
        |nonconvexGramMatNoLbQ N μ X G lam tau_w i j - ∑ r : Fin (N + 1), B i r * B j r|) ≤
      nonconvexGramMatNoLbQ N μ X G lam tau_w i i - ∑ r : Fin (N + 1), B i r * B i r)
    {L : ℝ} (hL : 0 < L)
    (f : E → ℝ) (g : E → E) (pts : Fin (N + 1) → E) (u : Fin (N + 1) → E) (f_star : ℝ)
    (h_interp : ∀ i j : Fin (N + 1), SmoothHypoconvexInterp ((μ : ℝ) * L) L f g (pts i) (pts j))
    (h_lb : ∀ k : Fin (N + 1), f_star ≤ f (pts k))
    (hX : ∀ i : Fin (N + 1), pts i - pts 0 = ∑ a : Fin (N + 1), (X i a : ℝ) • u a)
    (hG : ∀ i : Fin (N + 1), (1 / L) • g (pts i) = ∑ a : Fin (N + 1), (G i a : ℝ) • u a) :
    ∃ k : Fin (N + 1), ‖g (pts k)‖ ^ 2 ≤ (ρ : ℝ) * L * (f (pts 0) - f_star) := by
  let x0 := pts 0
  let f' : E → ℝ := fun z => (1 / L) * (f (z + x0) - f_star)
  let g' : E → E := fun z => (1 / L) • g (z + x0)
  have hμr : (μ : ℝ) < 1 := by exact_mod_cast hμ
  have h_interp' : ∀ i j : Fin (N + 1),
      SmoothHypoconvexInterp (μ : ℝ) 1 f' g' (pts i - x0) (pts j - x0) := by
    intro i j
    have h0 := smoothHypoconvexInterp_rescale hL hμr (h_interp i j)
    unfold SmoothHypoconvexInterp at h0 ⊢
    have hi : (pts i - x0) + x0 = pts i := sub_add_cancel _ _
    have hj : (pts j - x0) + x0 = pts j := sub_add_cancel _ _
    have hsub : (pts i - x0) - (pts j - x0) = pts i - pts j := sub_sub_sub_cancel_right _ _ _
    have hfdiff : f' (pts i - x0) - f' (pts j - x0) = (1 / L) * f (pts i) - (1 / L) * f (pts j) := by
      simp only [f', hi, hj]; ring
    simp only [g', hi, hj, hsub]
    rw [hfdiff]
    exact h0
  have h_lb' : ∀ k : Fin (N + 1), 0 ≤ f' (pts k - x0) := by
    intro k
    have hk : f' (pts k - x0) = (1 / L) * (f (pts k) - f_star) := by simp [f']
    rw [hk]
    exact mul_nonneg (le_of_lt (one_div_pos.mpr hL)) (sub_nonneg.mpr (h_lb k))
  have hQ_list : 0 ≤ (lam.map fun e =>
      (e.2.2 : ℝ) * (f' (pts e.1 - x0) - f' (pts e.2.1 - x0) +
        quadForm u (fun a b => (interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b : ℝ)))).sum := by
    refine List.sum_nonneg fun y hy => ?_
    rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
    have hle : (0 : ℝ) ≤ (e.2.2 : ℝ) := by exact_mod_cast hlam e he
    have hgi : g' (pts e.1 - x0) = ∑ a : Fin (N + 1), (G e.1 a : ℝ) • u a := by
      simp only [g', sub_add_cancel]; exact hG e.1
    have hgj : g' (pts e.2.1 - x0) = ∑ a : Fin (N + 1), (G e.2.1 a : ℝ) • u a := by
      simp only [g', sub_add_cancel]; exact hG e.2.1
    have hQ := interp_as_quadForm_rat u (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 hμ f' g'
      (pts e.1 - x0) (pts e.2.1 - x0) (hX e.1) (hX e.2.1) hgi hgj
      (by simpa using h_interp' e.1 e.2.1)
    exact mul_nonneg hle hQ
  have hLB_sum : 0 ≤ ∑ k : Fin (N + 1), (nu_lb k : ℝ) * f' (pts k - x0) := by
    refine Finset.sum_nonneg fun k _ => ?_
    have hnk : (0 : ℝ) ≤ (nu_lb k : ℝ) := by exact_mod_cast hnu k
    exact mul_nonneg hnk (h_lb' k)
  have hS_pos : 0 ≤ quadForm u (fun a b => (nonconvexGramMatNoLbQ N μ X G lam tau_w a b : ℝ)) :=
    quadForm_nonneg_of_cholesky_sdd u (nonconvexGramMatNoLbQ N μ X G lam tau_w) B
      (nonconvexGramMatNoLbQ_sym N μ X G lam tau_w) hsdd
  have hf_sum_eq := list_f_sum_nonconvex f' pts x0 lam
  have hf_id :
      (lam.map fun e => (e.2.2 : ℝ) * (f' (pts e.1 - x0) - f' (pts e.2.1 - x0))).sum +
      ∑ k : Fin (N + 1), (nu_lb k : ℝ) * f' (pts k - x0) =
      (ρ : ℝ) * f' (pts 0 - x0) := by
    rw [hf_sum_eq, ← Finset.sum_add_distrib]
    have hval : ∀ k : Fin (N + 1),
        (((lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                             (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum : ℚ) : ℝ) +
          (nu_lb k : ℝ) =
        if k.val = 0 then (ρ : ℝ) else 0 := by
      intro k
      have hk := hf_res k
      unfold nonconvexFResQ at hk
      have hk' : (lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                                    (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum + nu_lb k =
          if k.val = 0 then ρ else 0 := by linarith
      rw [← Rat.cast_add, hk']
      split_ifs <;> simp
    have hsum :
        ∑ k : Fin (N + 1),
          ((((lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                                (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum : ℚ) : ℝ) *
              f' (pts k - x0) +
           (nu_lb k : ℝ) * f' (pts k - x0)) =
        ∑ k : Fin (N + 1), (if k.val = 0 then (ρ : ℝ) else 0) * f' (pts k - x0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hv := hval k
      calc
        _ = ((((lam.map fun e => ((if e.1.val = k.val then e.2.2 else 0) -
                                  (if e.2.1.val = k.val then e.2.2 else 0) : ℚ)).sum : ℚ) : ℝ) +
              (nu_lb k : ℝ)) * f' (pts k - x0) := by ring
        _ = (if k.val = 0 then (ρ : ℝ) else 0) * f' (pts k - x0) := by rw [hv]
    rw [hsum, Finset.sum_eq_single (0 : Fin (N + 1))]
    · simp
    · intro b _ hb; have hne : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_gram := list_quadForm_sum u μ X G lam
  have hgnorm : ∀ k : Fin (N + 1), ‖g' (pts k - x0)‖ ^ 2 =
      quadForm u (fun a b => ((G k a * G k b : ℚ) : ℝ)) := by
    intro k
    have hgk : g' (pts k - x0) = ∑ a : Fin (N + 1), (G k a : ℝ) • u a := by
      simp only [g', sub_add_cancel]; exact hG k
    rw [hgk, norm_sq_linComb]
    unfold quadForm
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by push_cast; ring
  have hsum_quad : ∀ (w : Fin (N + 1) → ℚ),
      ∑ k : Fin (N + 1), (w k : ℝ) * ‖g' (pts k - x0)‖ ^ 2 =
      quadForm u (fun a b => ((∑ k : Fin (N + 1), w k * (G k a * G k b) : ℚ) : ℝ)) := by
    intro w
    have h1 : ∑ k : Fin (N + 1), (w k : ℝ) * ‖g' (pts k - x0)‖ ^ 2 =
        ∑ k : Fin (N + 1), ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          ((w k : ℝ) * ((G k a * G k b : ℚ) : ℝ)) * ⟪u a, u b⟫ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hgnorm k]; unfold quadForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [h1]
    calc
      ∑ k : Fin (N + 1), ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          ((w k : ℝ) * ((G k a * G k b : ℚ) : ℝ)) * ⟪u a, u b⟫
          = ∑ a : Fin (N + 1), ∑ k : Fin (N + 1), ∑ b : Fin (N + 1),
              ((w k : ℝ) * ((G k a * G k b : ℚ) : ℝ)) * ⟪u a, u b⟫ := Finset.sum_comm
      _ = ∑ a : Fin (N + 1), ∑ b : Fin (N + 1), ∑ k : Fin (N + 1),
            ((w k : ℝ) * ((G k a * G k b : ℚ) : ℝ)) * ⟪u a, u b⟫ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = quadForm u (fun a b => ((∑ k : Fin (N + 1), w k * (G k a * G k b) : ℚ) : ℝ)) := by
            unfold quadForm
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            push_cast; rw [Finset.sum_mul]
  have hS_eq :
      -(∑ k : Fin (N + 1), (tau_w k : ℝ) * ‖g' (pts k - x0)‖ ^ 2) -
      (lam.map fun e => (e.2.2 : ℝ) * quadForm u (fun a b =>
        (interpMatQ (X e.1) (X e.2.1) (G e.1) (G e.2.1) μ 1 a b : ℝ))).sum =
      quadForm u (fun a b => (nonconvexGramMatNoLbQ N μ X G lam tau_w a b : ℝ)) := by
    rw [hsum_quad tau_w, hQ_gram]
    unfold quadForm nonconvexGramMatNoLbQ
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast
    simp only [Finset.sum_neg_distrib]
    ring
  have hsplit_list := list_split_f_quad u μ f' pts x0 X G lam
  have hweighted :
      ∑ k : Fin (N + 1), (tau_w k : ℝ) * ‖g' (pts k - x0)‖ ^ 2 ≤ (ρ : ℝ) * f' (pts 0 - x0) := by
    linarith [hQ_list, hLB_sum, hS_pos, hsplit_list, hf_id, hS_eq]
  set S_img := Finset.image (fun k : Fin (N + 1) => ‖g' (pts k - x0)‖ ^ 2) Finset.univ
  have hne : S_img.Nonempty := ⟨‖g' (pts 0 - x0)‖ ^ 2, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hmem : S_img.min' hne ∈ S_img := Finset.min'_mem S_img hne
  rcases Finset.mem_image.mp hmem with ⟨kstar, _, hkstar⟩
  refine ⟨kstar, ?_⟩
  have hmin_le : ‖g' (pts kstar - x0)‖ ^ 2 ≤ ∑ k : Fin (N + 1), (tau_w k : ℝ) * ‖g' (pts k - x0)‖ ^ 2 := by
    have hts : ∑ k : Fin (N + 1), (tau_w k : ℝ) = 1 := by
      rw [← Rat.cast_sum, htau_sum, Rat.cast_one]
    have h1 : ‖g' (pts kstar - x0)‖ ^ 2 = ∑ k : Fin (N + 1), (tau_w k : ℝ) * ‖g' (pts kstar - x0)‖ ^ 2 := by
      rw [← Finset.sum_mul, hts, one_mul]
    rw [h1]
    refine Finset.sum_le_sum fun k _ => ?_
    have htk : (0 : ℝ) ≤ (tau_w k : ℝ) := by exact_mod_cast htau_nn k
    have hkle : ‖g' (pts kstar - x0)‖ ^ 2 ≤ ‖g' (pts k - x0)‖ ^ 2 := by
      rw [hkstar]
      exact Finset.min'_le S_img _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    exact mul_le_mul_of_nonneg_left hkle htk
  have hunit : ‖g' (pts kstar - x0)‖ ^ 2 ≤ (ρ : ℝ) * f' (pts 0 - x0) := le_trans hmin_le hweighted
  have hgn : ‖g' (pts kstar - x0)‖ ^ 2 = (1 / L) ^ 2 * ‖g (pts kstar)‖ ^ 2 := by
    simp only [g', sub_add_cancel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hL), mul_pow]
  have hf0 : f' (pts 0 - x0) = (1 / L) * (f (pts 0) - f_star) := by simp [f', x0]
  rw [hgn, hf0] at hunit
  have hmul := mul_le_mul_of_nonneg_left hunit (le_of_lt (sq_pos_of_pos hL))
  have hLne : L ≠ 0 := ne_of_gt hL
  have hlhs : L ^ 2 * ((1 / L) ^ 2 * ‖g (pts kstar)‖ ^ 2) = ‖g (pts kstar)‖ ^ 2 := by field_simp [hLne]
  have hrhs : L ^ 2 * ((ρ : ℝ) * ((1 / L) * (f (pts 0) - f_star))) = (ρ : ℝ) * L * (f (pts 0) - f_star) := by
    field_simp [hLne]
  linarith

end NonconvexHBPEP
