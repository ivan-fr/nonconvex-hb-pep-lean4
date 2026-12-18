module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

/-!
# Exact Algebraic Minimal Polynomials & Irreducibility over `ℚ[X]` for `N = 2` Analytical Optimality Roots

Pure-kernel Lean 4.37.0 proofs of exact real-root existence, strict interval isolation,
closed-form radical identities, algebraic reciprocity, and **exact irreducibility over `ℚ[X]`**
(establishing genuine algebraic degree 2 / degree 4 minimality over `ℚ`) for the analytical
`N = 2` PEP optimality-system roots:

1. **`TV-HB` (`N = 2`, smooth convex `f_from_x`)**:
   - `α₀ = φ = (1 + √5) / 2` satisfies `x² - x - 1 = 0` (irreducible over `ℚ`, degree 2).
   - `α₁ ∈ (1.7867, 1.7868)` satisfies `4 x⁴ - 26 x³ + 19 x² + 24 x + 4 = 0` (irreducible over `ℚ`, degree 4).
   - `β₀ ∈ (0.0830, 0.0831)` satisfies `4 x⁴ - 22 x³ - 95 x² - 4 x + 1 = 0` (irreducible over `ℚ`, degree 4).
   - `τ₂ = 1 / (2 C₂) ∈ (8.0783, 8.0784)` satisfies `x⁴ - 14 x³ + 57 x² - 76 x + 16 = 0` (irreducible over `ℚ`, degree 4).
2. **`OBS-F` (`N = 2`, smooth convex plain GD `f_from_x`)**:
   - `h₁★ ∈ (1.8767, 1.8768)` satisfies `4 x⁴ - 12 x³ + 9 x² - 2 = 0` (irreducible over `ℚ`, degree 4).
   - `τ₂★ ∈ (7.5819, 7.5820)` satisfies `x⁴ - 10 x³ + 17 x² + 8 x + 16 = 0` (irreducible over `ℚ`, degree 4).
   - `C₂★ = 1 / (2 τ₂★)` satisfies `256 x⁴ + 64 x³ + 68 x² - 20 x + 1 = 0` (irreducible over `ℚ`, degree 4).
3. **Smooth Convex GD Gradient Norm (`N = 2`, `g_from_x`)**:
   - Closed-form nested radical `h₁★ = (-√2 + √(10 + 8√2)) / 2` satisfies `x⁴ - 6 x² + 8 x - 4 = 0` (irreducible over `ℚ`, degree 4).
   - `G₂★ ∈ (0.06202, 0.06203)` satisfies `x⁴ - 2 x² - 16 x + 1 = 0` (irreducible over `ℚ`, degree 4).

Note: These theorems formally certify root isolation and exact polynomial irreducibility over `ℚ[X]`
for the analytical `N = 2` KKT/PEP optimality-system polynomials (distinct from proving global
optimality over all non-KKT schedules).
-/

noncomputable section

open Polynomial

namespace NonconvexHBPEP

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 0. Root-Isolation and Pure-Kernel Mod-`p` Irreducibility Infrastructure -/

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

/-- Unique root isolation on `(a, b)` for a continuous, strictly increasing function with `p a < 0 < p b`. -/
lemma existsUnique_root_Ioo_of_strictMonoOn {p : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn p (Set.Icc a b)) (hmono : StrictMonoOn p (Set.Icc a b))
    (hpa : p a < 0) (hpb : 0 < p b) :
    ∃! x : ℝ, a < x ∧ x < b ∧ p x = 0 := by
  rcases exists_root_Ioo_of_sign_change hab hcont hpa hpb with ⟨x, hx, hpx⟩
  refine ⟨x, ⟨hx.1, hx.2, hpx⟩, ?_⟩
  rintro y ⟨hya, hyb, hpy⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' := hmono ⟨le_of_lt hya, le_of_lt hyb⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hlt
    linarith
  · have hlt' := hmono ⟨le_of_lt hx.1, le_of_lt hx.2⟩ ⟨le_of_lt hya, le_of_lt hyb⟩ hgt
    linarith

/-- Unique root isolation on `(a, b)` for a continuous, strictly decreasing function with `p a > 0 > p b`. -/
lemma existsUnique_root_Ioo_of_strictAntiOn {p : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn p (Set.Icc a b)) (hanti : StrictAntiOn p (Set.Icc a b))
    (hpa : 0 < p a) (hpb : p b < 0) :
    ∃! x : ℝ, a < x ∧ x < b ∧ p x = 0 := by
  rcases exists_root_Ioo_of_sign_change_desc hab hcont hpa hpb with ⟨x, hx, hpx⟩
  refine ⟨x, ⟨hx.1, hx.2, hpx⟩, ?_⟩
  rintro y ⟨hya, hyb, hpy⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgt' := hanti ⟨le_of_lt hya, le_of_lt hyb⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hlt
    linarith
  · have hgt' := hanti ⟨le_of_lt hx.1, le_of_lt hx.2⟩ ⟨le_of_lt hya, le_of_lt hyb⟩ hgt
    linarith

/-- Exact algebraic divided-difference enclosure proving `StrictMonoOn` for a quartic
`c₄ x⁴ + c₃ x³ + c₂ x² + c₁ x + c₀` on `[a, b] ⊆ [0, ∞)`. -/
private lemma quartic_strictMonoOn_of_pos_enclosure {c₀ c₁ c₂ c₃ c₄ a b : ℝ} (ha : 0 ≤ a)
    (hpos : 0 < (if 0 ≤ c₄ then 4 * c₄ * a ^ 3 else 4 * c₄ * b ^ 3) +
                (if 0 ≤ c₃ then 3 * c₃ * a ^ 2 else 3 * c₃ * b ^ 2) +
                (if 0 ≤ c₂ then 2 * c₂ * a else 2 * c₂ * b) + c₁) :
    StrictMonoOn (fun x : ℝ => c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) (Set.Icc a b) := by
  intro x hx y hy hxy
  have hxa : a ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  have hya : a ≤ y := hy.1
  have hyb : y ≤ b := hy.2
  have hx0 : 0 ≤ x := le_trans ha hxa
  have hy0 : 0 ≤ y := le_trans ha hya
  have hdiff :
      (c₄ * y ^ 4 + c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀) -
      (c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) =
      (y - x) * (c₄ * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) +
                 c₃ * (y ^ 2 + y * x + x ^ 2) + c₂ * (y + x) + c₁) := by ring
  have h3_lo : 4 * a ^ 3 ≤ y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 := by
    have h1 : a ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ ha hya 3
    have h2 : a ^ 3 ≤ y ^ 2 * x := by nlinarith [pow_le_pow_left₀ ha hya 2]
    have h3 : a ^ 3 ≤ y * x ^ 2 := by nlinarith [pow_le_pow_left₀ ha hxa 2]
    have h4 : a ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ ha hxa 3
    linarith
  have h3_hi : y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 ≤ 4 * b ^ 3 := by
    have h1 : y ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hy0 hyb 3
    have h2 : y ^ 2 * x ≤ b ^ 3 := by nlinarith [pow_le_pow_left₀ hy0 hyb 2]
    have h3 : y * x ^ 2 ≤ b ^ 3 := by nlinarith [pow_le_pow_left₀ hx0 hxb 2]
    have h4 : x ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hx0 hxb 3
    linarith
  have h2_lo : 3 * a ^ 2 ≤ y ^ 2 + y * x + x ^ 2 := by nlinarith
  have h2_hi : y ^ 2 + y * x + x ^ 2 ≤ 3 * b ^ 2 := by nlinarith
  have ht4 : (if 0 ≤ c₄ then 4 * c₄ * a ^ 3 else 4 * c₄ * b ^ 3) ≤
      c₄ * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) := by
    split_ifs with hc4
    · nlinarith
    · nlinarith
  have ht3 : (if 0 ≤ c₃ then 3 * c₃ * a ^ 2 else 3 * c₃ * b ^ 2) ≤
      c₃ * (y ^ 2 + y * x + x ^ 2) := by
    split_ifs with hc3
    · nlinarith
    · nlinarith
  have ht2 : (if 0 ≤ c₂ then 2 * c₂ * a else 2 * c₂ * b) ≤ c₂ * (y + x) := by
    split_ifs with hc2
    · nlinarith
    · nlinarith
  have hslope_pos : 0 < c₄ * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) +
      c₃ * (y ^ 2 + y * x + x ^ 2) + c₂ * (y + x) + c₁ := by linarith
  have hprod : 0 < (y - x) * (c₄ * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) +
      c₃ * (y ^ 2 + y * x + x ^ 2) + c₂ * (y + x) + c₁) :=
    mul_pos (sub_pos.mpr hxy) hslope_pos
  linarith

/-- Exact algebraic divided-difference enclosure proving `StrictAntiOn` for a quartic
`c₄ x⁴ + c₃ x³ + c₂ x² + c₁ x + c₀` on `[a, b] ⊆ [0, ∞)`. -/
private lemma quartic_strictAntiOn_of_neg_enclosure {c₀ c₁ c₂ c₃ c₄ a b : ℝ} (ha : 0 ≤ a)
    (hneg : (if 0 ≤ c₄ then 4 * c₄ * b ^ 3 else 4 * c₄ * a ^ 3) +
            (if 0 ≤ c₃ then 3 * c₃ * b ^ 2 else 3 * c₃ * a ^ 2) +
            (if 0 ≤ c₂ then 2 * c₂ * b else 2 * c₂ * a) + c₁ < 0) :
    StrictAntiOn (fun x : ℝ => c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) (Set.Icc a b) := by
  have hmono : StrictMonoOn
      (fun x : ℝ => (-c₄) * x ^ 4 + (-c₃) * x ^ 3 + (-c₂) * x ^ 2 + (-c₁) * x + (-c₀)) (Set.Icc a b) := by
    refine quartic_strictMonoOn_of_pos_enclosure ha ?_
    have h4 : (if 0 ≤ c₄ then 4 * c₄ * b ^ 3 else 4 * c₄ * a ^ 3) =
        -(if 0 ≤ -c₄ then 4 * (-c₄) * a ^ 3 else 4 * (-c₄) * b ^ 3) := by
      by_cases hc : c₄ = 0
      · simp [hc]
      · split_ifs
        · exact absurd (by linarith) hc
        · ring
        · ring
        · linarith
    have h3 : (if 0 ≤ c₃ then 3 * c₃ * b ^ 2 else 3 * c₃ * a ^ 2) =
        -(if 0 ≤ -c₃ then 3 * (-c₃) * a ^ 2 else 3 * (-c₃) * b ^ 2) := by
      by_cases hc : c₃ = 0
      · simp [hc]
      · split_ifs
        · exact absurd (by linarith) hc
        · ring
        · ring
        · linarith
    have h2 : (if 0 ≤ c₂ then 2 * c₂ * b else 2 * c₂ * a) =
        -(if 0 ≤ -c₂ then 2 * (-c₂) * a else 2 * (-c₂) * b) := by
      by_cases hc : c₂ = 0
      · simp [hc]
      · split_ifs
        · exact absurd (by linarith) hc
        · ring
        · ring
        · linarith
    linarith
  intro x hx y hy hxy
  have hlt := hmono hx hy hxy
  linarith

/-- Any integer polynomial `P : ℤ[X]` whose coefficients admit an integer Bézout combination
equal to `1` is primitive (`P.IsPrimitive`). -/
private lemma isPrimitive_of_bezout {P : ℤ[X]}
    (hbez : ∀ d : ℤ, (∀ k : ℕ, d ∣ P.coeff k) → d ∣ 1) : P.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro d hd
  have hcoeff : ∀ k : ℕ, d ∣ P.coeff k := by
    intro k
    rcases hd with ⟨Q, hQ⟩
    exact ⟨Q.coeff k, by rw [hQ, coeff_C_mul]⟩
  exact isUnit_of_dvd_one (hbez d hcoeff)

/-- Lifting irreducibility from `(ZMod p)[X]` to `ℚ[X]` for a primitive integer polynomial
whose leading coefficient does not vanish modulo `p`. -/
private lemma irreducible_rat_of_mod_prime {p : ℕ} [Fact p.Prime] {P : ℤ[X]}
    (hprim : P.IsPrimitive)
    (hdeg_pos : 0 < P.natDegree)
    (hlead : (P.leadingCoeff : ZMod p) ≠ 0)
    (hirred : Irreducible (P.map (Int.castRingHom (ZMod p)))) :
    Irreducible (P.map (Int.castRingHom ℚ)) := by
  rw [← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hP0 : P ≠ 0 := by
    intro h0; simp [h0] at hdeg_pos
  have hdeg_map : (P.map (Int.castRingHom (ZMod p))).natDegree = P.natDegree := by
    refine le_antisymm Polynomial.natDegree_map_le ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_map]
    exact hlead
  refine ⟨?_, ?_⟩
  · intro hunit
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  · intro A B hAB
    have hA0 : A ≠ 0 := fun h => hP0 (by simp [hAB, h])
    have hB0 : B ≠ 0 := fun h => hP0 (by simp [hAB, h])
    have hmap : P.map (Int.castRingHom (ZMod p)) =
        A.map (Int.castRingHom (ZMod p)) * B.map (Int.castRingHom (ZMod p)) := by
      rw [hAB, Polynomial.map_mul]
    have hAm0 : A.map (Int.castRingHom (ZMod p)) ≠ 0 := by
      intro h; rw [h, zero_mul] at hmap
      exact hirred.ne_zero hmap
    have hBm0 : B.map (Int.castRingHom (ZMod p)) ≠ 0 := by
      intro h; rw [h, mul_zero] at hmap
      exact hirred.ne_zero hmap
    have hdeg_sum : A.natDegree + B.natDegree = P.natDegree := by
      rw [hAB, Polynomial.natDegree_mul hA0 hB0]
    have hdeg_map_sum :
        (A.map (Int.castRingHom (ZMod p))).natDegree +
          (B.map (Int.castRingHom (ZMod p))).natDegree = P.natDegree := by
      rw [← hdeg_map, hmap, Polynomial.natDegree_mul hAm0 hBm0]
    have hAle : (A.map (Int.castRingHom (ZMod p))).natDegree ≤ A.natDegree :=
      Polynomial.natDegree_map_le
    have hBle : (B.map (Int.castRingHom (ZMod p))).natDegree ≤ B.natDegree :=
      Polynomial.natDegree_map_le
    rcases hirred.isUnit_or_isUnit hmap with hAu | hBu
    · left
      have hAm0deg : (A.map (Int.castRingHom (ZMod p))).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hAu
      have hAdeg : A.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hAdeg] at hAB ⊢
      have hdvd : C (A.coeff 0) ∣ P := ⟨B, hAB⟩
      have hu : IsUnit (A.coeff 0) :=
        (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim) (A.coeff 0) hdvd
      exact hu.map C
    · right
      have hBm0deg : (B.map (Int.castRingHom (ZMod p))).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hBu
      have hBdeg : B.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hBdeg] at hAB ⊢
      have hdvd : C (B.coeff 0) ∣ P := ⟨A, by rw [mul_comm]; exact hAB⟩
      have hu : IsUnit (B.coeff 0) :=
        (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim) (B.coeff 0) hdvd
      exact hu.map C

/-- Pure-kernel irreducibility test for a quadratic `f = C c₀ + C c₁ X + C c₂ X²` over `ZMod p`. -/
private lemma irreducible_quadratic_zmod {p : ℕ} [Fact p.Prime] (c₀ c₁ c₂ : ZMod p)
    (hc₂ : c₂ ≠ 0)
    (hroots : ∀ x : ZMod p, c₀ + c₁ * x + c₂ * x ^ 2 ≠ 0) :
    Irreducible (C c₀ + C c₁ * X + C c₂ * X ^ 2 : (ZMod p)[X]) := by
  set f : (ZMod p)[X] := C c₀ + C c₁ * X + C c₂ * X ^ 2
  have hdeg : f.natDegree = 2 := by
    have h1 : (C c₂ * X ^ 2).natDegree = 2 := Polynomial.natDegree_C_mul_X_pow 2 c₂ hc₂
    have h2 : (C c₀ + C c₁ * X).natDegree < 2 := by
      calc (C c₀ + C c₁ * X).natDegree
          ≤ max (C c₀).natDegree (C c₁ * X).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ max 0 1 := max_le_max (by simp) (by
            by_cases h : c₁ = 0
            · simp [h]
            · rw [Polynomial.natDegree_C_mul_X c₁ h])
        _ < 2 := by norm_num
    rw [show f = C c₂ * X ^ 2 + (C c₀ + C c₁ * X) by ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hf0 : f ≠ 0 := by intro h; simp [h] at hdeg
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro g h hgh
  have hg0 : g ≠ 0 := fun h0 => hf0 (by simp [hgh, h0])
  have hh0 : h ≠ 0 := fun h0 => hf0 (by simp [hgh, h0])
  have hsum : g.natDegree + h.natDegree = 2 := by
    rw [← hdeg, hgh, Polynomial.natDegree_mul hg0 hh0]
  by_cases hg : g.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg]
    have hcoeff0 : g.coeff 0 ≠ 0 := by
      intro hc; apply hg0; rw [Polynomial.eq_C_of_natDegree_eq_zero hg, hc, map_zero]
    exact (isUnit_iff_ne_zero.mpr hcoeff0).map C
  · by_cases hh : h.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hh]
      have hcoeff0 : h.coeff 0 ≠ 0 := by
        intro hc; apply hh0; rw [Polynomial.eq_C_of_natDegree_eq_zero hh, hc, map_zero]
      exact (isUnit_iff_ne_zero.mpr hcoeff0).map C
    · exfalso
      have hg1 : g.natDegree = 1 := by omega
      have hlin : g = C (g.coeff 1) * X + C (g.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 2)]
          simp
      have hg1ne : g.coeff 1 ≠ 0 := by
        rw [← hg1]; exact Polynomial.leadingCoeff_ne_zero.mpr hg0
      let r : ZMod p := -g.coeff 0 / g.coeff 1
      have hgr : g.eval r = 0 := by
        rw [hlin]; simp [r, mul_div_cancel₀ _ hg1ne]
      have hfr : f.eval r = 0 := by
        rw [hgh, Polynomial.eval_mul, hgr, zero_mul]
      have hfeval : f.eval r = c₀ + c₁ * r + c₂ * r ^ 2 := by
        simp [f]
      exact hroots r (hfeval ▸ hfr)

private lemma coeff_quartic {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ c₄ : R) (n : ℕ) :
    (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4 : R[X]).coeff n =
      if n = 0 then c₀ else if n = 1 then c₁ else if n = 2 then c₂ else if n = 3 then c₃ else if n = 4 then c₄ else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | n <;> simp

private lemma natDegree_quartic {R : Type*} [CommRing R] [IsDomain R] (c₀ c₁ c₂ c₃ c₄ : R) (hc₄ : c₄ ≠ 0) :
    (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4 : R[X]).natDegree = 4 := by
  set f : R[X] := C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4
  refine le_antisymm ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [coeff_quartic]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
          show n ≠ 3 by omega, show n ≠ 4 by omega]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_quartic]; simpa using hc₄

/-- Pure-kernel irreducibility test for a quartic `f = C c₀ + C c₁ X + C c₂ X² + C c₃ X³ + C c₄ X⁴`
over a prime field `ZMod p`. Only `p` root evaluations and `p²` monic quadratic factorizations
need to be checked (`9` pairs for `p = 3`, `25` pairs for `p = 5`). -/
private lemma irreducible_quartic_zmod {p : ℕ} [Fact p.Prime] (c₀ c₁ c₂ c₃ c₄ inv₄ : ZMod p)
    (hinv : c₄ * inv₄ = 1)
    (hroots : ∀ x : ZMod p, c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 ≠ 0)
    (hquad : ∀ a b : ZMod p,
      let u₃ := c₃ * inv₄
      let u₂ := c₂ * inv₄
      let u₁ := c₁ * inv₄
      let u₀ := c₀ * inv₄
      let c := u₃ - a
      let d := u₂ - b - a * c
      a * d + b * c = u₁ → b * d ≠ u₀) :
    Irreducible (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4 : (ZMod p)[X]) := by
  have hc₄ : c₄ ≠ 0 := fun h => by rw [h, zero_mul] at hinv; exact zero_ne_one hinv
  have hdiv : ∀ z : ZMod p, z / c₄ = z * inv₄ := fun z => by
    rw [div_eq_iff hc₄, mul_assoc, mul_comm inv₄ c₄, hinv, mul_one]
  set f : (ZMod p)[X] := C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4
  have hdeg : f.natDegree = 4 := natDegree_quartic c₀ c₁ c₂ c₃ c₄ hc₄
  have hf0 : f ≠ 0 := by intro h; simp [h] at hdeg
  have hfeval : ∀ x : ZMod p, f.eval x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 := by
    intro x; simp [f]
  have no_deg1 : ∀ g : (ZMod p)[X], g.natDegree = 1 → g ∣ f → False := by
    intro g hg1 ⟨h, hgh⟩
    have hg0 : g ≠ 0 := by intro h0; simp [h0] at hg1
    have hlin : g = C (g.coeff 1) * X + C (g.coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 2)]
        simp
    have hg1ne : g.coeff 1 ≠ 0 := by rw [← hg1]; exact Polynomial.leadingCoeff_ne_zero.mpr hg0
    let r : ZMod p := -g.coeff 0 / g.coeff 1
    have hgr : g.eval r = 0 := by rw [hlin]; simp [r, mul_div_cancel₀ _ hg1ne]
    have hfr : f.eval r = 0 := by rw [hgh, Polynomial.eval_mul, hgr, zero_mul]
    exact hroots r (hfeval r ▸ hfr)
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro g h hgh
  have hg0 : g ≠ 0 := fun h0 => hf0 (by simp [hgh, h0])
  have hh0 : h ≠ 0 := fun h0 => hf0 (by simp [hgh, h0])
  have hsum : g.natDegree + h.natDegree = 4 := by
    rw [← hdeg, hgh, Polynomial.natDegree_mul hg0 hh0]
  by_cases hg : g.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg]
    have hc : g.coeff 0 ≠ 0 := by
      intro hc0; apply hg0; rw [Polynomial.eq_C_of_natDegree_eq_zero hg, hc0, map_zero]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  · by_cases hh : h.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hh]
      have hc : h.coeff 0 ≠ 0 := by
        intro hc0; apply hh0; rw [Polynomial.eq_C_of_natDegree_eq_zero hh, hc0, map_zero]
      exact (isUnit_iff_ne_zero.mpr hc).map C
    · exfalso
      by_cases hg1 : g.natDegree = 1
      · exact no_deg1 g hg1 ⟨h, hgh⟩
      · by_cases hh1 : h.natDegree = 1
        · exact no_deg1 h hh1 ⟨g, by rw [mul_comm]; exact hgh⟩
        · have hg2 : g.natDegree = 2 := by omega
          have hh2 : h.natDegree = 2 := by omega
          have hlg : g.coeff 2 ≠ 0 := by rw [← hg2]; exact Polynomial.leadingCoeff_ne_zero.mpr hg0
          have hlh : h.coeff 2 ≠ 0 := by rw [← hh2]; exact Polynomial.leadingCoeff_ne_zero.mpr hh0
          have hg_eq : g = C (g.coeff 2) * (X ^ 2 + C (g.coeff 1 / g.coeff 2) * X + C (g.coeff 0 / g.coeff 2)) := by
            ext n
            rcases n with _ | _ | _ | n
            · simp [mul_div_cancel₀ _ hlg]
            · simp [mul_div_cancel₀ _ hlg]
            · simp
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 3)]
              simp [Polynomial.coeff_X_pow]
          have hh_eq : h = C (h.coeff 2) * (X ^ 2 + C (h.coeff 1 / h.coeff 2) * X + C (h.coeff 0 / h.coeff 2)) := by
            ext n
            rcases n with _ | _ | _ | n
            · simp [mul_div_cancel₀ _ hlh]
            · simp [mul_div_cancel₀ _ hlh]
            · simp
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < n + 3)]
              simp [Polynomial.coeff_X_pow]
          set a : ZMod p := g.coeff 1 / g.coeff 2
          set b : ZMod p := g.coeff 0 / g.coeff 2
          set c : ZMod p := h.coeff 1 / h.coeff 2
          set d : ZMod p := h.coeff 0 / h.coeff 2
          set κ : ZMod p := g.coeff 2 * h.coeff 2
          have hfac : f =
              C (κ * (b * d)) + C (κ * (a * d + b * c)) * X +
              C (κ * (b + a * c + d)) * X ^ 2 + C (κ * (a + c)) * X ^ 3 + C κ * X ^ 4 := by
            rw [hgh, hg_eq, hh_eq]
            simp only [κ, map_add, map_mul]
            ring
          have hcoeff4 : c₄ = κ := by
            have h4 := congrArg (fun q : (ZMod p)[X] => q.coeff 4) hfac
            dsimp only [f] at h4
            rw [coeff_quartic, coeff_quartic] at h4
            simpa using h4
          rw [← hcoeff4] at hfac
          have hc3 : c₃ = c₄ * (a + c) := by
            have h3 := congrArg (fun q : (ZMod p)[X] => q.coeff 3) hfac
            dsimp only [f] at h3
            rw [coeff_quartic, coeff_quartic] at h3
            simpa using h3
          have hc2 : c₂ = c₄ * (b + a * c + d) := by
            have h2 := congrArg (fun q : (ZMod p)[X] => q.coeff 2) hfac
            dsimp only [f] at h2
            rw [coeff_quartic, coeff_quartic] at h2
            simpa using h2
          have hc1 : c₁ = c₄ * (a * d + b * c) := by
            have h1 := congrArg (fun q : (ZMod p)[X] => q.coeff 1) hfac
            dsimp only [f] at h1
            rw [coeff_quartic, coeff_quartic] at h1
            simpa using h1
          have hc0 : c₀ = c₄ * (b * d) := by
            have h0 := congrArg (fun q : (ZMod p)[X] => q.coeff 0) hfac
            dsimp only [f] at h0
            rw [coeff_quartic, coeff_quartic] at h0
            simpa using h0
          have hc_eq : c = c₃ * inv₄ - a := by
            rw [← hdiv, hc3, mul_div_cancel_left₀ _ hc₄]; ring
          have hd_eq : d = c₂ * inv₄ - b - a * (c₃ * inv₄ - a) := by
            rw [← hdiv, hc2, mul_div_cancel_left₀ _ hc₄, ← hc_eq]; ring
          have hu1 : a * (c₂ * inv₄ - b - a * (c₃ * inv₄ - a)) + b * (c₃ * inv₄ - a) = c₁ * inv₄ := by
            rw [← hd_eq, ← hc_eq, ← hdiv, hc1, mul_div_cancel_left₀ _ hc₄]
          have hu0 : b * (c₂ * inv₄ - b - a * (c₃ * inv₄ - a)) = c₀ * inv₄ := by
            rw [← hd_eq, ← hdiv, hc0, mul_div_cancel_left₀ _ hc₄]
          exact hquad a b hu1 hu0

/-! ### 1. `TV-HB` (`N = 2`) Exact Minimal Polynomials & Irreducibility over `ℚ[X]` -/

/-- Exact minimal polynomial `x² - x - 1 ∈ ℚ[X]` of `α₀ = φ`. -/
def tvhb_N2_alpha0_poly : ℚ[X] := C (-1) + C (-1) * X + C 1 * X ^ 2

/-- Exact minimal polynomial `4 x⁴ - 26 x³ + 19 x² + 24 x + 4 ∈ ℚ[X]` of `α₁`. -/
def tvhb_N2_alpha1_poly : ℚ[X] := C 4 + C 24 * X + C 19 * X ^ 2 + C (-26) * X ^ 3 + C 4 * X ^ 4

/-- Exact minimal polynomial `4 x⁴ - 22 x³ - 95 x² - 4 x + 1 ∈ ℚ[X]` of `β₀`. -/
def tvhb_N2_beta0_poly : ℚ[X] := C 1 + C (-4) * X + C (-95) * X ^ 2 + C (-22) * X ^ 3 + C 4 * X ^ 4

/-- Exact minimal polynomial `x⁴ - 14 x³ + 57 x² - 76 x + 16 ∈ ℚ[X]` of `τ₂`. -/
def tvhb_N2_tau2_poly : ℚ[X] := C 16 + C (-76) * X + C 57 * X ^ 2 + C (-14) * X ^ 3 + C 1 * X ^ 4

/-- Golden ratio `α₀ = (1 + √5) / 2` satisfies `x² - x - 1 = 0`. -/
theorem tvhb_N2_alpha0_golden :
    let α₀ : ℝ := (1 + Real.sqrt 5) / 2
    α₀ ^ 2 - α₀ - 1 = 0 := by
  dsimp only
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

/-- Exact **unique** root isolation of `TV-HB` `N = 2` stepsize `α₁` in `(1.7867, 1.7868)` for
`4 x⁴ - 26 x³ + 19 x² + 24 x + 4 = 0` (via strict monotonicity on `[1.7867, 1.7868]`). -/
theorem tvhb_N2_alpha1_root_unique :
    ∃! x : ℝ, (17867 / 10000 : ℝ) < x ∧ x < (17868 / 10000 : ℝ) ∧
      4 * x ^ 4 - 26 * x ^ 3 + 19 * x ^ 2 + 24 * x + 4 = 0 := by
  have hanti : StrictAntiOn (fun x : ℝ => 4 * x ^ 4 - 26 * x ^ 3 + 19 * x ^ 2 + 24 * x + 4)
      (Set.Icc (17867 / 10000 : ℝ) (17868 / 10000 : ℝ)) := by
    have h := quartic_strictAntiOn_of_neg_enclosure
      (c₀ := 4) (c₁ := 24) (c₂ := 19) (c₃ := -26) (c₄ := 4)
      (a := 17867 / 10000) (b := 17868 / 10000) (by norm_num) (by norm_num)
    convert h using 1; ext x; ring
  exact existsUnique_root_Ioo_of_strictAntiOn (by norm_num) (by fun_prop) hanti (by norm_num) (by norm_num)

/-- `TV-HB` `N = 2` stepsize `α₁` root existence in `(1.7867, 1.7868)` of
`4 x⁴ - 26 x³ + 19 x² + 24 x + 4 = 0`. -/
theorem tvhb_N2_alpha1_root :
    ∃ x ∈ Set.Ioo (17867 / 10000 : ℝ) (17868 / 10000),
      4 * x ^ 4 - 26 * x ^ 3 + 19 * x ^ 2 + 24 * x + 4 = 0 :=
  let ⟨x, ⟨h1, h2, h3⟩, _⟩ := tvhb_N2_alpha1_root_unique; ⟨x, ⟨h1, h2⟩, h3⟩

/-- Exact **unique** root isolation of `TV-HB` `N = 2` momentum `β₀` in `(0.0830, 0.0831)` for
`4 x⁴ - 22 x³ - 95 x² - 4 x + 1 = 0` (via strict monotonicity on `[0.0830, 0.0831]`). -/
theorem tvhb_N2_beta0_root_unique :
    ∃! x : ℝ, (830 / 10000 : ℝ) < x ∧ x < (831 / 10000 : ℝ) ∧
      4 * x ^ 4 - 22 * x ^ 3 - 95 * x ^ 2 - 4 * x + 1 = 0 := by
  have hanti : StrictAntiOn (fun x : ℝ => 4 * x ^ 4 - 22 * x ^ 3 - 95 * x ^ 2 - 4 * x + 1)
      (Set.Icc (830 / 10000 : ℝ) (831 / 10000 : ℝ)) := by
    have h := quartic_strictAntiOn_of_neg_enclosure
      (c₀ := 1) (c₁ := -4) (c₂ := -95) (c₃ := -22) (c₄ := 4)
      (a := 830 / 10000) (b := 831 / 10000) (by norm_num) (by norm_num)
    convert h using 1; ext x; ring
  exact existsUnique_root_Ioo_of_strictAntiOn (by norm_num) (by fun_prop) hanti (by norm_num) (by norm_num)

/-- `TV-HB` `N = 2` momentum `β₀` root existence in `(0.0830, 0.0831)` of
`4 x⁴ - 22 x³ - 95 x² - 4 x + 1 = 0`. -/
theorem tvhb_N2_beta0_root :
    ∃ x ∈ Set.Ioo (830 / 10000 : ℝ) (831 / 10000),
      4 * x ^ 4 - 22 * x ^ 3 - 95 * x ^ 2 - 4 * x + 1 = 0 :=
  let ⟨x, ⟨h1, h2, h3⟩, _⟩ := tvhb_N2_beta0_root_unique; ⟨x, ⟨h1, h2⟩, h3⟩

/-- Exact **unique** root isolation of `TV-HB` `N = 2` rate `τ₂ = 1 / (2 C₂)` in `(8.0783, 8.0784)` for
`x⁴ - 14 x³ + 57 x² - 76 x + 16 = 0` (via strict monotonicity on `[8.0783, 8.0784]`). -/
theorem tvhb_N2_tau2_root_unique :
    ∃! x : ℝ, (80783 / 10000 : ℝ) < x ∧ x < (80784 / 10000 : ℝ) ∧
      x ^ 4 - 14 * x ^ 3 + 57 * x ^ 2 - 76 * x + 16 = 0 := by
  have hmono : StrictMonoOn (fun x : ℝ => x ^ 4 - 14 * x ^ 3 + 57 * x ^ 2 - 76 * x + 16)
      (Set.Icc (80783 / 10000 : ℝ) (80784 / 10000 : ℝ)) := by
    have h := quartic_strictMonoOn_of_pos_enclosure
      (c₀ := 16) (c₁ := -76) (c₂ := 57) (c₃ := -14) (c₄ := 1)
      (a := 80783 / 10000) (b := 80784 / 10000) (by norm_num) (by norm_num)
    convert h using 1; ext x; ring
  exact existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by fun_prop) hmono (by norm_num) (by norm_num)

/-- `TV-HB` `N = 2` exact rate `τ₂ = 1 / (2 C₂)` root existence in `(8.0783, 8.0784)` of
`x⁴ - 14 x³ + 57 x² - 76 x + 16 = 0`. -/
theorem tvhb_N2_tau2_root :
    ∃ x ∈ Set.Ioo (80783 / 10000 : ℝ) (80784 / 10000),
      x ^ 4 - 14 * x ^ 3 + 57 * x ^ 2 - 76 * x + 16 = 0 :=
  let ⟨x, ⟨h1, h2, h3⟩, _⟩ := tvhb_N2_tau2_root_unique; ⟨x, ⟨h1, h2⟩, h3⟩

/-! ### 2. `OBS-F` (`N = 2`) Exact Minimal Polynomials & Reciprocity -/

/-- Exact minimal polynomial `4 x⁴ - 12 x³ + 9 x² - 2 ∈ ℚ[X]` of `OBS-F` `h₁★`. -/
def obsf_N2_h1_poly : ℚ[X] := C (-2) + C 0 * X + C 9 * X ^ 2 + C (-12) * X ^ 3 + C 4 * X ^ 4

/-- Exact minimal polynomial `x⁴ - 10 x³ + 17 x² + 8 x + 16 ∈ ℚ[X]` of `OBS-F` `τ₂★`. -/
def obsf_N2_tau2_poly : ℚ[X] := C 16 + C 8 * X + C 17 * X ^ 2 + C (-10) * X ^ 3 + C 1 * X ^ 4

/-- Exact minimal polynomial `256 x⁴ + 64 x³ + 68 x² - 20 x + 1 ∈ ℚ[X]` of `OBS-F` `C₂★`. -/
def obsf_N2_C2_poly : ℚ[X] := C 1 + C (-20) * X + C 68 * X ^ 2 + C 64 * X ^ 3 + C 256 * X ^ 4

/-- Exact **unique** root isolation of `OBS-F` `N = 2` stepsize `h₁★` in `(1.8767, 1.8768)` for
`4 x⁴ - 12 x³ + 9 x² - 2 = 0` (via strict monotonicity on `[1.8767, 1.8768]`). -/
theorem obsf_N2_h1_root_unique :
    ∃! x : ℝ, (18767 / 10000 : ℝ) < x ∧ x < (18768 / 10000 : ℝ) ∧
      4 * x ^ 4 - 12 * x ^ 3 + 9 * x ^ 2 - 2 = 0 := by
  have hmono : StrictMonoOn (fun x : ℝ => 4 * x ^ 4 - 12 * x ^ 3 + 9 * x ^ 2 - 2)
      (Set.Icc (18767 / 10000 : ℝ) (18768 / 10000 : ℝ)) := by
    have h := quartic_strictMonoOn_of_pos_enclosure
      (c₀ := -2) (c₁ := 0) (c₂ := 9) (c₃ := -12) (c₄ := 4)
      (a := 18767 / 10000) (b := 18768 / 10000) (by norm_num) (by norm_num)
    convert h using 1; ext x; ring
  exact existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by fun_prop) hmono (by norm_num) (by norm_num)

/-- `OBS-F` `N = 2` stepsize `h₁★` root existence in `(1.8767, 1.8768)` of
`4 x⁴ - 12 x³ + 9 x² - 2 = 0`. -/
theorem obsf_N2_h1_root :
    ∃ x ∈ Set.Ioo (18767 / 10000 : ℝ) (18768 / 10000),
      4 * x ^ 4 - 12 * x ^ 3 + 9 * x ^ 2 - 2 = 0 :=
  let ⟨x, ⟨h1, h2, h3⟩, _⟩ := obsf_N2_h1_root_unique; ⟨x, ⟨h1, h2⟩, h3⟩

/-- Exact **unique** root isolation of `OBS-F` `N = 2` rate `τ₂★` in `(7.5819, 7.5820)` for
`x⁴ - 10 x³ + 17 x² + 8 x + 16 = 0` (via strict monotonicity on `[7.5819, 7.5820]`). -/
theorem obsf_N2_tau2_root_unique :
    ∃! x : ℝ, (75819 / 10000 : ℝ) < x ∧ x < (75820 / 10000 : ℝ) ∧
      x ^ 4 - 10 * x ^ 3 + 17 * x ^ 2 + 8 * x + 16 = 0 := by
  have hmono : StrictMonoOn (fun x : ℝ => x ^ 4 - 10 * x ^ 3 + 17 * x ^ 2 + 8 * x + 16)
      (Set.Icc (75819 / 10000 : ℝ) (75820 / 10000 : ℝ)) := by
    have h := quartic_strictMonoOn_of_pos_enclosure
      (c₀ := 16) (c₁ := 8) (c₂ := 17) (c₃ := -10) (c₄ := 1)
      (a := 75819 / 10000) (b := 75820 / 10000) (by norm_num) (by norm_num)
    convert h using 1; ext x; ring
  exact existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by fun_prop) hmono (by norm_num) (by norm_num)

/-- `OBS-F` `N = 2` exact rate `τ₂★` root existence in `(7.5819, 7.5820)` of
`x⁴ - 10 x³ + 17 x² + 8 x + 16 = 0`. -/
theorem obsf_N2_tau2_root :
    ∃ x ∈ Set.Ioo (75819 / 10000 : ℝ) (75820 / 10000),
      x ^ 4 - 10 * x ^ 3 + 17 * x ^ 2 + 8 * x + 16 = 0 :=
  let ⟨x, ⟨h1, h2, h3⟩, _⟩ := obsf_N2_tau2_root_unique; ⟨x, ⟨h1, h2⟩, h3⟩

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

/-- Exact minimal polynomial `x⁴ - 6 x² + 8 x - 4 ∈ ℚ[X]` of `GD g_from_x` `h₁★`. -/
def gd_g_from_x_N2_h1_poly : ℚ[X] := C (-4) + C 8 * X + C (-6) * X ^ 2 + C 0 * X ^ 3 + C 1 * X ^ 4

/-- Exact minimal polynomial `x⁴ - 2 x² - 16 x + 1 ∈ ℚ[X]` of `GD g_from_x` `G₂★`. -/
def gd_g_from_x_N2_G2_poly : ℚ[X] := C 1 + C (-16) * X + C (-2) * X ^ 2 + C 0 * X ^ 3 + C 1 * X ^ 4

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

/-- Exact **unique** root isolation of `GD g_from_x` `N = 2` rate `G₂★` in `(0.06202, 0.06203)` for
`x⁴ - 2 x² - 16 x + 1 = 0` (via strict monotonicity on `[0.06202, 0.06203]`). -/
theorem gd_g_from_x_N2_G2_root_unique :
    ∃! x : ℝ, (6202 / 100000 : ℝ) < x ∧ x < (6203 / 100000 : ℝ) ∧
      x ^ 4 - 2 * x ^ 2 - 16 * x + 1 = 0 := by
  have hanti : StrictAntiOn (fun x : ℝ => x ^ 4 - 2 * x ^ 2 - 16 * x + 1)
      (Set.Icc (6202 / 100000 : ℝ) (6203 / 100000 : ℝ)) := by
    have h := quartic_strictAntiOn_of_neg_enclosure
      (c₀ := 1) (c₁ := -16) (c₂ := -2) (c₃ := 0) (c₄ := 1)
      (a := 6202 / 100000) (b := 6203 / 100000) (by norm_num) (by norm_num)
    convert h using 1; ext x; ring
  exact existsUnique_root_Ioo_of_strictAntiOn (by norm_num) (by fun_prop) hanti (by norm_num) (by norm_num)

/-- `GD g_from_x` `N = 2` exact optimal rate `G₂★` root existence in `(0.06202, 0.06203)` of
`x⁴ - 2 x² - 16 x + 1 = 0`. -/
theorem gd_g_from_x_N2_G2_root :
    ∃ x ∈ Set.Ioo (6202 / 100000 : ℝ) (6203 / 100000),
      x ^ 4 - 2 * x ^ 2 - 16 * x + 1 = 0 :=
  let ⟨x, ⟨h1, h2, h3⟩, _⟩ := gd_g_from_x_N2_G2_root_unique; ⟨x, ⟨h1, h2⟩, h3⟩

/-! ### 4. Pure-Kernel Exact Irreducibility Theorems over `ℚ[X]` (All 9 Minimal Polynomials) -/

private lemma coeff_quadratic {R : Type*} [CommRing R] (c₀ c₁ c₂ : R) (n : ℕ) :
    (C c₀ + C c₁ * X + C c₂ * X ^ 2 : R[X]).coeff n =
      if n = 0 then c₀ else if n = 1 then c₁ else if n = 2 then c₂ else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rcases n with _ | _ | _ | n <;> simp

/-- Exact irreducibility over `ℚ[X]` of `x² - x - 1` (`TV-HB` `N = 2` `α₀ = φ`, mod `2`). -/
theorem tvhb_N2_alpha0_poly_irreducible : Irreducible tvhb_N2_alpha0_poly := by
  let P : ℤ[X] := C (-1) + C (-1) * X + C 1 * X ^ 2
  have hmapQ : P.map (Int.castRingHom ℚ) = tvhb_N2_alpha0_poly := by
    simp [P, tvhb_N2_alpha0_poly]
  rw [← hmapQ]
  have hdeg : P.natDegree = 2 := by
    have h2 : (C (1 : ℤ) * X ^ 2).natDegree = 2 := Polynomial.natDegree_C_mul_X_pow 2 1 (by decide)
    have hlo : (C (-1 : ℤ) + C (-1 : ℤ) * X).natDegree < 2 := by
      calc (C (-1 : ℤ) + C (-1 : ℤ) * X).natDegree
          ≤ max (C (-1 : ℤ)).natDegree (C (-1 : ℤ) * X).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ max 0 1 := max_le_max (by simp) (by rw [Polynomial.natDegree_C_mul_X (-1) (by decide)])
        _ < 2 := by norm_num
    rw [show P = C (1 : ℤ) * X ^ 2 + (C (-1 : ℤ) + C (-1 : ℤ) * X) by simp [P]; ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h2]
  have hlead : P.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hdeg]
    dsimp only [P]
    rw [coeff_quadratic]
    decide
  have hprim : P.IsPrimitive := isPrimitive_of_bezout fun d hd => by
    have h2 := hd 2
    dsimp only [P] at h2
    rw [coeff_quadratic] at h2
    simpa using h2
  refine irreducible_rat_of_mod_prime (p := 2) hprim (by omega) (by rw [hlead]; decide) ?_
  have hmap2 : P.map (Int.castRingHom (ZMod 2)) = C 1 + C 1 * X + C 1 * X ^ 2 := by
    ext n
    dsimp only [P]
    rw [Polynomial.coeff_map, coeff_quadratic, coeff_quadratic]
    rcases n with _ | _ | _ | n <;> simp
  rw [hmap2]
  exact irreducible_quadratic_zmod (p := 2) 1 1 1 (by decide) (by decide)

/-- Helper lifting a primitive integer quartic irreducible modulo a prime `p` to `ℚ[X]`. -/
private lemma irreducible_quartic_rat_of_mod_prime (p : ℕ) [Fact p.Prime]
    (a₀ a₁ a₂ a₃ a₄ : ℤ) (inv₄ : ZMod p) (ha₄ : a₄ ≠ 0)
    (hprim : (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 : ℤ[X]).IsPrimitive)
    (hinv : (a₄ : ZMod p) * inv₄ = 1)
    (hroots : ∀ x : ZMod p,
      (a₀ : ZMod p) + (a₁ : ZMod p) * x + (a₂ : ZMod p) * x ^ 2 +
        (a₃ : ZMod p) * x ^ 3 + (a₄ : ZMod p) * x ^ 4 ≠ 0)
    (hquad : ∀ a b : ZMod p,
      let u₃ := (a₃ : ZMod p) * inv₄
      let u₂ := (a₂ : ZMod p) * inv₄
      let u₁ := (a₁ : ZMod p) * inv₄
      let u₀ := (a₀ : ZMod p) * inv₄
      let c := u₃ - a
      let d := u₂ - b - a * c
      a * d + b * c = u₁ → b * d ≠ u₀) :
    Irreducible (C (a₀ : ℚ) + C (a₁ : ℚ) * X + C (a₂ : ℚ) * X ^ 2 +
      C (a₃ : ℚ) * X ^ 3 + C (a₄ : ℚ) * X ^ 4 : ℚ[X]) := by
  let P : ℤ[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4
  have hmapQ : P.map (Int.castRingHom ℚ) =
      C (a₀ : ℚ) + C (a₁ : ℚ) * X + C (a₂ : ℚ) * X ^ 2 + C (a₃ : ℚ) * X ^ 3 + C (a₄ : ℚ) * X ^ 4 := by
    simp [P]
  rw [← hmapQ]
  have hdeg : P.natDegree = 4 := natDegree_quartic a₀ a₁ a₂ a₃ a₄ ha₄
  have hlc : P.leadingCoeff = a₄ := by
    rw [Polynomial.leadingCoeff, hdeg]
    dsimp only [P]
    rw [coeff_quartic]
    simp
  have hlead : (a₄ : ZMod p) ≠ 0 := fun h => by rw [h, zero_mul] at hinv; exact zero_ne_one hinv
  refine irreducible_rat_of_mod_prime (p := p) hprim (by omega) (by rw [hlc]; exact hlead) ?_
  have hmapP : P.map (Int.castRingHom (ZMod p)) =
      C (a₀ : ZMod p) + C (a₁ : ZMod p) * X + C (a₂ : ZMod p) * X ^ 2 +
        C (a₃ : ZMod p) * X ^ 3 + C (a₄ : ZMod p) * X ^ 4 := by
    simp [P]
  rw [hmapP]
  exact irreducible_quartic_zmod (p := p) _ _ _ _ _ inv₄ hinv hroots hquad

/-- Exact irreducibility over `ℚ[X]` of `4 x⁴ - 26 x³ + 19 x² + 24 x + 4` (`TV-HB` `N = 2` `α₁`, mod `3`). -/
theorem tvhb_N2_alpha1_poly_irreducible : Irreducible tvhb_N2_alpha1_poly := by
  refine irreducible_quartic_rat_of_mod_prime 3 4 24 19 (-26) 4 1 (by decide) ?_
    (by decide) (by decide) (by decide)
  exact isPrimitive_of_bezout fun d hd => by
    have h2 := hd 2; have h4 := hd 4
    simp only [coeff_quartic] at h2 h4; norm_num at h2 h4
    have h1 : d ∣ 5 * 4 - 19 := dvd_sub (dvd_mul_of_dvd_right h4 5) h2
    simpa using h1

/-- Exact irreducibility over `ℚ[X]` of `4 x⁴ - 22 x³ - 95 x² - 4 x + 1` (`TV-HB` `N = 2` `β₀`, mod `3`). -/
theorem tvhb_N2_beta0_poly_irreducible : Irreducible tvhb_N2_beta0_poly := by
  refine irreducible_quartic_rat_of_mod_prime 3 1 (-4) (-95) (-22) 4 1 (by decide) ?_
    (by decide) (by decide) (by decide)
  exact isPrimitive_of_bezout fun d hd => by
    have h0 := hd 0; simp only [coeff_quartic] at h0; simpa using h0

/-- Exact irreducibility over `ℚ[X]` of `x⁴ - 14 x³ + 57 x² - 76 x + 16` (`TV-HB` `N = 2` `τ₂`, mod `3`). -/
theorem tvhb_N2_tau2_poly_irreducible : Irreducible tvhb_N2_tau2_poly := by
  refine irreducible_quartic_rat_of_mod_prime 3 16 (-76) 57 (-14) 1 1 (by decide) ?_
    (by decide) (by decide) (by decide)
  exact isPrimitive_of_bezout fun d hd => by
    have h4 := hd 4; simp only [coeff_quartic] at h4; simpa using h4

/-- Exact irreducibility over `ℚ[X]` of `4 x⁴ - 12 x³ + 9 x² - 2` (`OBS-F` `N = 2` `h₁★`, mod `5`). -/
theorem obsf_N2_h1_poly_irreducible : Irreducible obsf_N2_h1_poly := by
  refine irreducible_quartic_rat_of_mod_prime 5 (-2) 0 9 (-12) 4 4 (by decide) ?_
    (by decide) (by decide) (by decide)
  exact isPrimitive_of_bezout fun d hd => by
    have h2 := hd 2; have h4 := hd 4
    simp only [coeff_quartic] at h2 h4; norm_num at h2 h4
    have h1 : d ∣ 9 - 2 * 4 := dvd_sub h2 (dvd_mul_of_dvd_right h4 2)
    simpa using h1

/-- Exact irreducibility over `ℚ[X]` of `x⁴ - 10 x³ + 17 x² + 8 x + 16` (`OBS-F` `N = 2` `τ₂★`, mod `5`). -/
theorem obsf_N2_tau2_poly_irreducible : Irreducible obsf_N2_tau2_poly := by
  refine irreducible_quartic_rat_of_mod_prime 5 16 8 17 (-10) 1 1 (by decide) ?_
    (by decide) (by decide) (by decide)
  exact isPrimitive_of_bezout fun d hd => by
    have h4 := hd 4; simp only [coeff_quartic] at h4; simpa using h4

/-- Exact irreducibility over `ℚ[X]` of `256 x⁴ + 64 x³ + 68 x² - 20 x + 1` (`OBS-F` `N = 2` `C₂★`, mod `5`). -/
theorem obsf_N2_C2_poly_irreducible : Irreducible obsf_N2_C2_poly := by
  refine irreducible_quartic_rat_of_mod_prime 5 1 (-20) 68 64 256 1 (by decide) ?_
    (by decide) (by decide) (by decide)
  exact isPrimitive_of_bezout fun d hd => by
    have h0 := hd 0; simp only [coeff_quartic] at h0; simpa using h0

/-- Exact irreducibility over `ℚ[X]` of `x⁴ - 6 x² + 8 x - 4` (`GD g_from_x` `N = 2` `h₁★`, mod `3`). -/
theorem gd_g_from_x_N2_h1_poly_irreducible : Irreducible gd_g_from_x_N2_h1_poly := by
  refine irreducible_quartic_rat_of_mod_prime 3 (-4) 8 (-6) 0 1 1 (by decide) ?_
    (by decide) (by decide) (by decide)
  exact isPrimitive_of_bezout fun d hd => by
    have h4 := hd 4; simp only [coeff_quartic] at h4; simpa using h4

/-- Exact irreducibility over `ℚ[X]` of `x⁴ - 2 x² - 16 x + 1` (`GD g_from_x` `N = 2` `G₂★`, mod `3`). -/
theorem gd_g_from_x_N2_G2_poly_irreducible : Irreducible gd_g_from_x_N2_G2_poly := by
  refine irreducible_quartic_rat_of_mod_prime 3 1 (-16) (-2) 0 1 1 (by decide) ?_
    (by decide) (by decide) (by decide)
  exact isPrimitive_of_bezout fun d hd => by
    have h4 := hd 4; simp only [coeff_quartic] at h4; simpa using h4

end NonconvexHBPEP
