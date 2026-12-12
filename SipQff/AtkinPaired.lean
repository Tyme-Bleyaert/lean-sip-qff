/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Self-Initializing Primorial-Strand Quadratic-Form Factoring (SIP-QFF)

This module formally verifies the complete algebraic core of **Atkin-Paired SIP-QFF**
(Theorems 1, 2, and 3, plus Gray-code CRT root preservation and `𝔽₂⁵` relation combining),
providing a standalone algebraic formalization of the algorithm's core invariants and
splitting congruences.

## Main Theorems

1. **Gray-Code CRT Root Step (`gray_code_sqrt_step_sub`, `gray_code_sqrt_step_add`)**:
   If `s² ≡ D [ZMOD m₁ * m₂]` with `m₁.Coprime m₂`, `B ≡ s [ZMOD m₁]` (or `-s`), and
   `m₂ ∣ B`, then `(s ∓ 2B)² ≡ D [ZMOD m₁ * m₂]`. This justifies `O(1)` Gray-code strand
   switching across `2^(k-1)` roots modulo `R²` without further Tonelli-Shanks calls.

2. **Theorem 1 — Step-0 Direct Reduction & Reduced-Cycle Invariant (`sipRun_isReduced`,
   `sipRun_half_width_bounds`)**:
   For any non-square `D`, `sD = ⌊√D⌋`, `R ≥ 2` with `R² < sD`, and `sσ² ≡ D [ZMOD R²]`,
   the shifted start state `P₀ = sD - (sD - sσ) % R²`, `Q₋₁ = R²`, `Q₀ = (D - P₀²)/R²`
   is **already reduced at Step 0**, and every subsequent step `(Pᵢ, Qᵢ₋₁, Qᵢ)` satisfies:
   - Exact discriminant: `Pᵢ² + Qᵢ₋₁ * Qᵢ = D` and `0 < Qᵢ`.
   - Zagier/Lagrange reducedness: `0 < Pᵢ ≤ sD`, `sD < Pᵢ + Qᵢ₋₁`, `sD < Pᵢ + Qᵢ`.
   - Half-width operand bounds: `Qᵢ ≤ 2 * sD` (and strictly `Qᵢ < 2 * sD` at Step 0 and
     whenever `Qᵢ₋₁ ≥ 2` or `D < (sD + 1)² - 1`, noting the exact edge case `D = (sD+1)² - 1,
     Qᵢ₋₁ = 1` where `Qᵢ = 2 * sD`) and `1 ≤ bᵢ ≤ 2 * sD`.

3. **Theorem 2 — Alternating Signed Congruence & `𝔽₂⁵` Relation Combining
   (`sipX_sq_modEq_D`, `sipX_sq_modEq_N`, `f2_5_relation_combine`, `f2_5_zero_mask_splits`)**:
   The additive recurrence `X₋₁ = R²`, `X₀ = P₀`, `Xᵢ₊₁ = Xᵢ₋₁ + bᵢ * Xᵢ` satisfies
   `Xᵢ² ≡ (-1)^(i+1) * R² * Qᵢ [ZMOD D]` for all `i ≥ 0` (and modulo `N` whenever `N ∣ D`).
   Combining two `𝔽₂⁵`-tagged relations XORs their 5-bit exponent vectors over `{-1, 2, 3, 5, 7}`
   while absorbing common prime factors into `Y`, and a zero-mask relation directly splits `N`.

4. **Theorem 3 — 2-Adic Disjoint Mod-8 Euler-Product Cofactor Partition
   (`mod8_cofactor_partition_iff`, `card_sqfree_dvd_210_eq_sum_sqrt`)**:
   For every positive `Q = 2^(v₂ Q) * u` (`u` odd), `Q = d * w²` for some squarefree `d ∣ 210`
   if and only if `u % 8` selects the unique pair of odd cofactors in
   `{1, 105}` (`1 mod 8`), `{3, 35}` (`3 mod 8`), `{5, 21}` (`5 mod 8`), or `{7, 15}` (`7 mod 8`)
   dividing `u` with a square quotient. Moreover, the count of such `Q ≤ X` equals the exact
   sum `∑ d ∈ sqfreeDivisors210, Nat.sqrt (X / d)`.
-/

namespace SipQff

/-! ## Section 1: Gray-Code CRT Root Preservation -/

/-- **Gray-Code Sign-Flip Lemma (subtraction)**: flipping one CRT component `B`
(`B ≡ s [ZMOD m₁]`, `m₂ ∣ B`, `m₁.Coprime m₂`) preserves `s'² ≡ D [ZMOD m₁ * m₂]`. -/
theorem gray_code_sqrt_step_sub {m₁ m₂ : ℕ} {D s B : ℤ}
    (hcop : m₁.Coprime m₂)
    (hsq : ((m₁ * m₂ : ℕ) : ℤ) ∣ s * s - D)
    (hB1 : (m₁ : ℤ) ∣ B - s)
    (hB2 : (m₂ : ℤ) ∣ B) :
    ((m₁ * m₂ : ℕ) : ℤ) ∣ (s - 2 * B) * (s - 2 * B) - D := by
  have hd1 : (m₁ : ℤ) ∣ (s - 2 * B) * (s - 2 * B) - D := by
    have hs1 : (m₁ : ℤ) ∣ s * s - D := dvd_trans (by push_cast; exact dvd_mul_right _ _) hsq
    have hdiff : (s - 2 * B) * (s - 2 * B) - D =
        (s * s - D) + 4 * B * (B - s) := by ring
    rw [hdiff]
    exact dvd_add hs1 (dvd_mul_of_dvd_right hB1 _)
  have hd2 : (m₂ : ℤ) ∣ (s - 2 * B) * (s - 2 * B) - D := by
    have hs2 : (m₂ : ℤ) ∣ s * s - D := dvd_trans (by push_cast; exact dvd_mul_left _ _) hsq
    have hdiff : (s - 2 * B) * (s - 2 * B) - D =
        (s * s - D) + (4 * B - 4 * s) * B := by ring
    rw [hdiff]
    exact dvd_add hs2 (dvd_mul_of_dvd_right hB2 _)
  have hcop_z : IsCoprime (m₁ : ℤ) (m₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  push_cast
  exact hcop_z.mul_dvd hd1 hd2

/-- **Gray-Code Sign-Flip Lemma (addition)**: flipping back (`B ≡ -s [ZMOD m₁]`, `m₂ ∣ B`)
preserves `(s + 2 * B)² ≡ D [ZMOD m₁ * m₂]`. -/
theorem gray_code_sqrt_step_add {m₁ m₂ : ℕ} {D s B : ℤ}
    (hcop : m₁.Coprime m₂)
    (hsq : ((m₁ * m₂ : ℕ) : ℤ) ∣ s * s - D)
    (hB1 : (m₁ : ℤ) ∣ B + s)
    (hB2 : (m₂ : ℤ) ∣ B) :
    ((m₁ * m₂ : ℕ) : ℤ) ∣ (s + 2 * B) * (s + 2 * B) - D := by
  have hsub := gray_code_sqrt_step_sub hcop hsq (B := -B)
    (by
      rcases hB1 with ⟨k, hk⟩
      exact ⟨-k, by linarith⟩)
    (dvd_neg.mpr hB2)
  have heq : s - 2 * (-B) = s + 2 * B := by ring
  rwa [heq] at hsub

/-! ## Section 2: Theorem 1 — Step-0 Direct Reduction & Reduced-Cycle Invariant -/

/-- State `(Pᵢ, Qᵢ₋₁, Qᵢ)` of the continued-fraction reduction loop for
`Fᵢ(u,v) = Qᵢ₋₁ u² + 2 Pᵢ uv - Qᵢ v²`. -/
@[ext]
structure SipState where
  P : ℤ
  Qprev : ℤ
  Q : ℤ
  deriving DecidableEq, Repr

/-- Step-0 initialization from a square root `sσ` of `D` modulo `R²`. -/
def sipInit (D R sσ : ℕ) : SipState :=
  let sD : ℤ := (Nat.sqrt D : ℤ)
  let R2 : ℤ := ((R * R : ℕ) : ℤ)
  let P0 : ℤ := sD - (sD - (sσ : ℤ)) % R2
  let Q0 : ℤ := ((D : ℤ) - P0 * P0) / R2
  ⟨P0, R2, Q0⟩

/-- Partial quotient `bᵢ = ⌊(sD + Pᵢ) / Qᵢ⌋` at state `st`. -/
def sipQuot (sD : ℤ) (st : SipState) : ℤ :=
  (sD + st.P) / st.Q

/-- Single three-operation continued-fraction reduction step (Theorem 1). -/
def sipStep (sD : ℤ) (st : SipState) : SipState :=
  let b := sipQuot sD st
  let P' := b * st.Q - st.P
  let Q' := st.Qprev + b * (st.P - P')
  ⟨P', st.Q, Q'⟩

/-- State after `i` reduction steps (`i = 0` is `sipInit`). -/
def sipRun (D R sσ : ℕ) : ℕ → SipState
  | 0 => sipInit D R sσ
  | i + 1 => sipStep (Nat.sqrt D : ℤ) (sipRun D R sσ i)

/-- Pure-integer Zagier/Lagrange reducedness invariant for an indefinite form
`(Qprev, 2P, -Q)` of discriminant `4D` (`sD = ⌊√D⌋`, `D` non-square). -/
def IsReducedForm (D : ℕ) (st : SipState) : Prop :=
  let sD : ℤ := (Nat.sqrt D : ℤ)
  st.P * st.P + st.Qprev * st.Q = (D : ℤ) ∧
  0 < st.P ∧ st.P ≤ sD ∧
  0 < st.Qprev ∧ 0 < st.Q ∧
  sD < st.P + st.Qprev ∧ sD < st.P + st.Q ∧
  st.Qprev ≤ 2 * sD ∧ st.Q ≤ 2 * sD

private lemma non_square_bounds {D : ℕ} (hnsq : Nat.sqrt D * Nat.sqrt D < D) :
    let sD : ℤ := (Nat.sqrt D : ℤ)
    sD * sD + 1 ≤ (D : ℤ) ∧ (D : ℤ) ≤ sD * sD + 2 * sD := by
  dsimp only
  have h1 : Nat.sqrt D * Nat.sqrt D + 1 ≤ D := hnsq
  have h2 : D < (Nat.sqrt D + 1) * (Nat.sqrt D + 1) := Nat.lt_succ_sqrt D
  have h1z : ((Nat.sqrt D * Nat.sqrt D + 1 : ℕ) : ℤ) ≤ (D : ℤ) := Nat.cast_le.mpr h1
  have h2z : (D : ℤ) < (((Nat.sqrt D + 1) * (Nat.sqrt D + 1) : ℕ) : ℤ) := Nat.cast_lt.mpr h2
  push_cast at h1z h2z
  constructor <;> linarith

/-- **Step-0 Direct Reduction**: if `D` is non-square, `R ≥ 2`, `R² < ⌊√D⌋`, and
`R² ∣ D - sσ²`, then `sipInit D R sσ` is ALREADY reduced at Step 0 (with strict `Q₀ < 2 * sD`). -/
theorem sipInit_isReduced {D R sσ : ℕ}
    (hnsq : Nat.sqrt D * Nat.sqrt D < D)
    (hR2 : 2 ≤ R)
    (hR2lt : R * R < Nat.sqrt D)
    (hroot : ((R * R : ℕ) : ℤ) ∣ (D : ℤ) - (sσ : ℤ) * (sσ : ℤ)) :
    IsReducedForm D (sipInit D R sσ) ∧ (sipInit D R sσ).Q < 2 * (Nat.sqrt D : ℤ) := by
  set sD : ℤ := (Nat.sqrt D : ℤ)
  set R2 : ℤ := ((R * R : ℕ) : ℤ)
  have ⟨hD_lo, hD_hi⟩ := non_square_bounds hnsq
  have hR2_ge4 : 4 ≤ R2 := by
    have : 4 ≤ R * R := Nat.mul_le_mul hR2 hR2
    dsimp only [R2]; exact_mod_cast this
  have hR2_pos : 0 < R2 := by omega
  have hR2_lt_sD : R2 < sD := by dsimp only [R2, sD]; exact_mod_cast hR2lt
  set r := (sD - (sσ : ℤ)) % R2
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hR2_pos)
  have hr_lt : r < R2 := Int.emod_lt_of_pos _ hR2_pos
  set P0 := sD - r
  have hP0_lo : sD - R2 + 1 ≤ P0 := by omega
  have hP0_pos : 0 < P0 := by omega
  have hP0_le : P0 ≤ sD := by omega
  have hP0_mod : R2 ∣ P0 - (sσ : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod (sD - (sσ : ℤ)) R2
    refine ⟨(sD - (sσ : ℤ)) / R2, ?_⟩
    dsimp only [P0, r]; linarith
  have hR2_dvd_num : R2 ∣ (D : ℤ) - P0 * P0 := by
    have hdiff : (D : ℤ) - P0 * P0 =
        ((D : ℤ) - (sσ : ℤ) * (sσ : ℤ)) - (P0 + (sσ : ℤ)) * (P0 - (sσ : ℤ)) := by ring
    rw [hdiff]
    exact dvd_sub hroot (dvd_mul_of_dvd_right hP0_mod _)
  set Q0 := ((D : ℤ) - P0 * P0) / R2
  have hdisc : P0 * P0 + R2 * Q0 = (D : ℤ) := by
    have hm := Int.mul_ediv_cancel' hR2_dvd_num
    linarith
  have hQ0_pos : 0 < Q0 := by
    have hnum_pos : 0 < (D : ℤ) - P0 * P0 := by nlinarith only [hD_lo, hP0_pos, hP0_le]
    nlinarith only [hdisc, hnum_pos, hR2_pos]
  have hQ0_lt : Q0 < 2 * sD := by
    have hnum_lt : (D : ℤ) - P0 * P0 < 2 * sD * R2 := by
      have hsq_ge : (sD - (R2 - 1)) * (sD - (R2 - 1)) ≤ P0 * P0 := by
        nlinarith only [hP0_lo, hP0_pos, hR2_lt_sD]
      nlinarith only [hD_hi, hsq_ge, hR2_ge4]
    nlinarith only [hdisc, hnum_lt, hR2_pos]
  have hsD_lt_PQprev : sD < P0 + R2 := by omega
  have hsD_lt_PQ0 : sD < P0 + Q0 := by
    by_contra h
    push Not at h
    have hQ0_le : Q0 ≤ sD - P0 := by omega
    have hmul : R2 * Q0 ≤ sD * (sD - P0) :=
      mul_le_mul (le_of_lt hR2_lt_sD) hQ0_le (le_of_lt hQ0_pos) (by omega)
    have : (D : ℤ) - P0 * P0 ≤ (sD + P0) * (sD - P0) := by
      nlinarith only [hdisc, hmul, hP0_pos, hP0_le]
    nlinarith only [this, hD_lo]
  refine ⟨⟨hdisc, hP0_pos, hP0_le, hR2_pos, hQ0_pos, hsD_lt_PQprev, hsD_lt_PQ0,
    by change R2 ≤ 2 * sD; omega, by change Q0 ≤ 2 * sD; omega⟩, hQ0_lt⟩

/-- **Reduction Step Invariant**: `sipStep` preserves `IsReducedForm D`, and its partial
quotient satisfies `1 ≤ sipQuot sD st ≤ 2 * sD`. -/
theorem sipStep_isReduced {D : ℕ} {st : SipState}
    (hnsq : Nat.sqrt D * Nat.sqrt D < D)
    (hred : IsReducedForm D st) :
    IsReducedForm D (sipStep (Nat.sqrt D : ℤ) st) ∧
    1 ≤ sipQuot (Nat.sqrt D : ℤ) st ∧ sipQuot (Nat.sqrt D : ℤ) st ≤ 2 * (Nat.sqrt D : ℤ) := by
  set sD : ℤ := (Nat.sqrt D : ℤ)
  have ⟨hD_lo, hD_hi⟩ := non_square_bounds hnsq
  rcases hred with ⟨hdisc, hP_pos, hP_le, hQp_pos, hQ_pos, hs_Qp, hs_Q, hQp_le, hQ_le⟩
  set b := sipQuot sD st
  set r := (sD + st.P) % st.Q
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hQ_pos)
  have hr_lt : r < st.Q := Int.emod_lt_of_pos _ hQ_pos
  have hdiv : st.Q * b + r = sD + st.P := Int.mul_ediv_add_emod (sD + st.P) st.Q
  -- Step 1: `st.Q ≤ sD + st.P`, hence `1 ≤ b`!
  have hQ_le_sP : st.Q ≤ sD + st.P := by
    have hprod_lt : st.Qprev * st.Q < (sD + 1 - st.P) * (sD + 1 + st.P) := by
      have : (sD + 1 - st.P) * (sD + 1 + st.P) = sD * sD + 2 * sD + 1 - st.P * st.P := by ring
      nlinarith only [hdisc, hD_hi, this]
    have h1 : sD + 1 - st.P ≤ st.Qprev := by omega
    have h2 : (sD + 1 - st.P) * st.Q ≤ st.Qprev * st.Q := by
      nlinarith only [h1, hQ_pos]
    have hpos : 0 < sD + 1 - st.P := by omega
    have hlt : st.Q < sD + 1 + st.P := by nlinarith only [h2, hprod_lt, hpos]
    omega
  have hb_ge1 : 1 ≤ b := by
    by_contra h
    push Not at h
    have hb0 : b ≤ 0 := by omega
    nlinarith only [hdiv, hr_lt, hQ_le_sP, hb0, hQ_pos]
  have hb_le : b ≤ 2 * sD := by nlinarith only [hdiv, hr_nn, hQ_pos, hP_le]
  -- Step 2: `P' = b * Q - P = sD - r` satisfies `0 < P' ≤ sD` and `sD < P' + Q`.
  set P' := b * st.Q - st.P
  have hP'_eq : P' = sD - r := by dsimp only [P']; linarith
  have hP'_le : P' ≤ sD := by omega
  have hs_P'Q : sD < P' + st.Q := by omega
  have hP'_pos : 0 < P' := by
    by_cases hQs : st.Q ≤ sD
    · omega
    · have hb1 : b = 1 := by
        have hlt2 : sD + st.P < 2 * st.Q := by omega
        by_contra hne
        have hb2 : 2 ≤ b := by omega
        nlinarith only [hdiv, hr_nn, hlt2, hb2, hQ_pos]
      have : P' = st.Q - st.P := by dsimp only [P']; rw [hb1]; ring
      omega
  -- Step 3: `Q' = Qprev + b * (P - P')` satisfies `P'² + Q * Q' = D` and `0 < Q'`.
  set Q' := st.Qprev + b * (st.P - P')
  have hdisc' : P' * P' + st.Q * Q' = (D : ℤ) := by
    have h1 : st.Q * Q' = st.Qprev * st.Q + (b * st.Q) * (st.P - P') := by
      dsimp only [Q']; ring
    have h2 : b * st.Q = P' + st.P := by dsimp only [P']; ring
    rw [h2] at h1
    nlinarith only [h1, hdisc]
  have hQ'_pos : 0 < Q' := by
    have hnum_pos : 0 < (D : ℤ) - P' * P' := by nlinarith only [hD_lo, hP'_pos, hP'_le]
    nlinarith only [hdisc', hnum_pos, hQ_pos]
  -- Step 4: `sD < P' + Q'` (using `Q ≤ b * Q = P + P' ≤ sD + P'`).
  have hs_P'Q' : sD < P' + Q' := by
    have hQ_le_sP' : st.Q ≤ sD + P' := by
      have : st.Q ≤ b * st.Q := by nlinarith only [hb_ge1, hQ_pos]
      have : b * st.Q = st.P + P' := by dsimp only [P']; ring
      omega
    by_contra h
    push Not at h
    have hQ'_le : Q' ≤ sD - P' := by omega
    have hmul : st.Q * Q' ≤ (sD + P') * (sD - P') :=
      mul_le_mul hQ_le_sP' hQ'_le (le_of_lt hQ'_pos) (by omega)
    have : (D : ℤ) - P' * P' ≤ sD * sD - P' * P' := by nlinarith only [hdisc', hmul]
    linarith
  -- Step 5: `Q' ≤ 2 * sD`.
  have hQ'_le : Q' ≤ 2 * sD := by
    have hprod_lt : st.Q * Q' < (sD + 1 - P') * (sD + 1 + P') := by
      have : (sD + 1 - P') * (sD + 1 + P') = sD * sD + 2 * sD + 1 - P' * P' := by ring
      nlinarith only [hdisc', hD_hi, this]
    have h1 : sD + 1 - P' ≤ st.Q := by omega
    have h2 : (sD + 1 - P') * Q' ≤ st.Q * Q' := by nlinarith only [h1, hQ'_pos]
    have hpos : 0 < sD + 1 - P' := by omega
    have hlt : Q' < sD + 1 + P' := by nlinarith only [h2, hprod_lt, hpos]
    omega
  exact ⟨⟨hdisc', hP'_pos, hP'_le, hQ_pos, hQ'_pos, hs_P'Q, hs_P'Q', hQ_le, hQ'_le⟩, hb_ge1, hb_le⟩

/-- **Theorem 1 (Full Induction)**: for EVERY step `i ≥ 0`, `sipRun D R sσ i` is reduced,
satisfies `Pᵢ² + Qᵢ₋₁ * Qᵢ = D`, and keeps all half-width operands within
`0 < Pᵢ ≤ sD`, `0 < Qᵢ ≤ 2 * sD`, and `1 ≤ bᵢ ≤ 2 * sD`. -/
theorem sipRun_isReduced {D R sσ : ℕ}
    (hnsq : Nat.sqrt D * Nat.sqrt D < D)
    (hR2 : 2 ≤ R)
    (hR2lt : R * R < Nat.sqrt D)
    (hroot : ((R * R : ℕ) : ℤ) ∣ (D : ℤ) - (sσ : ℤ) * (sσ : ℤ)) :
    ∀ i : ℕ, IsReducedForm D (sipRun D R sσ i) := by
  intro i
  induction i with
  | zero => exact (sipInit_isReduced hnsq hR2 hR2lt hroot).1
  | succ k ih => exact (sipStep_isReduced hnsq ih).1

/-- Strict bound `Qᵢ < 2 * sD` holds whenever `Qᵢ₋₁ ≥ 2` (or whenever `D < (sD + 1)² - 1`).
Note: at `D = (sD + 1)² - 1` and `Qᵢ₋₁ = 1, Pᵢ = sD`, `Qᵢ = 2 * sD` is actually attained! -/
theorem sipState_Q_lt_two_sD {D : ℕ} {st : SipState}
    (hnsq : Nat.sqrt D * Nat.sqrt D < D)
    (hred : IsReducedForm D st)
    (hguard : 2 ≤ st.Qprev ∨ (D : ℤ) < (Nat.sqrt D : ℤ) * (Nat.sqrt D : ℤ) + 2 * (Nat.sqrt D : ℤ)) :
    st.Q < 2 * (Nat.sqrt D : ℤ) := by
  set sD : ℤ := (Nat.sqrt D : ℤ)
  have ⟨_, hD_hi⟩ := non_square_bounds hnsq
  rcases hred with ⟨hdisc, hP_pos, hP_le, hQp_pos, hQ_pos, hs_Qp, _, _, hQ_le⟩
  rcases hguard with hQp2 | hD_strict
  · by_contra hge
    have hQeq : st.Q = 2 * sD := by omega
    rw [hQeq] at hdisc
    have hs_pos : 0 < sD := by omega
    have hP_eq : st.P = sD := by
      have h1 : sD + 1 - st.P ≤ st.Qprev := by omega
      have h2 : (sD + 1 - st.P) * (2 * sD) ≤ st.Qprev * (2 * sD) := by
        nlinarith only [h1, hs_pos]
      have hid : st.P * st.P + (sD + 1 - st.P) * (2 * sD) =
          sD * sD + 2 * sD + (sD - st.P) * (sD - st.P) := by ring
      nlinarith only [hdisc, hD_hi, h2, hid, hP_le]
    rw [hP_eq] at hdisc
    nlinarith only [hdisc, hD_hi, hQp2, hs_pos]
  · have hprod_lt : st.Qprev * st.Q < (sD + 1 - st.P) * (sD + 1 + st.P) - 1 := by
      have : (sD + 1 - st.P) * (sD + 1 + st.P) - 1 = sD * sD + 2 * sD - st.P * st.P := by ring
      nlinarith only [hdisc, hD_strict, this]
    have h1 : sD + 1 - st.P ≤ st.Qprev := by omega
    have h2 : (sD + 1 - st.P) * st.Q ≤ st.Qprev * st.Q := by nlinarith only [h1, hQ_pos]
    have hpos : 0 < sD + 1 - st.P := by omega
    have hlt : st.Q < sD + 1 + st.P := by nlinarith only [h2, hprod_lt, hpos]
    by_cases hPs : st.P < sD
    · omega
    · have hPeq : st.P = sD := by omega
      rw [hPeq] at hdisc
      have hQp1 : 1 ≤ st.Qprev := by omega
      nlinarith only [hdisc, hD_strict, hQp1, hQ_pos]

/-! ## Section 3: Theorem 2 — Alternating Signed Congruence & `𝔽₂⁵` Coupling -/

/-- Exact continued-fraction numerator pair `(Xᵢ₋₁, Xᵢ)` tracked alongside `sipRun`.
- At `i = 0`: `(X₋₁, X₀) = (R², P₀)`.
- At `i + 1`: `(Xᵢ, Xᵢ₊₁) = (Xᵢ, Xᵢ₋₁ + bᵢ * Xᵢ)`. -/
def sipXPair (D R sσ : ℕ) : ℕ → ℤ × ℤ
  | 0 => (((R * R : ℕ) : ℤ), (sipInit D R sσ).P)
  | i + 1 =>
    let (Xm1, X0) := sipXPair D R sσ i
    let b := sipQuot (Nat.sqrt D : ℤ) (sipRun D R sσ i)
    (X0, Xm1 + b * X0)

/-- The `i`-th numerator `Xᵢ` (`X₀ = P₀`, `Xᵢ₊₁ = Xᵢ₋₁ + bᵢ * Xᵢ`). -/
def sipX (D R sσ : ℕ) (i : ℕ) : ℤ := (sipXPair D R sσ i).2

/-- Parallel basis-vector pair `(eᵢ₋₁, eᵢ)` in `ℤ²` with `e₋₁ = (1, 0)`, `e₀ = (0, 1)`,
`eᵢ₊₁ = eᵢ₋₁ + bᵢ eᵢ`. -/
private def sipVecPair (D R sσ : ℕ) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (0, 1))
  | i + 1 =>
    let (em1, e0) := sipVecPair D R sσ i
    let b := sipQuot (Nat.sqrt D : ℤ) (sipRun D R sσ i)
    (e0, (em1.1 + b * e0.1, em1.2 + b * e0.2))

/-- Start indefinite binary quadratic form `F₀(u, v) = R² u² + 2 P₀ u v - Q₀ v²`. -/
private def startForm (st0 : SipState) (e : ℤ × ℤ) : ℤ :=
  st0.Qprev * e.1 * e.1 + 2 * st0.P * e.1 * e.2 - st0.Q * e.2 * e.2

/-- Associated symmetric bilinear form
`B₀((u₁,v₁),(u₂,v₂)) = R² u₁u₂ + P₀(u₁v₂ + v₁u₂) - Q₀ v₁v₂`. -/
private def startBilin (st0 : SipState) (e₁ e₂ : ℤ × ℤ) : ℤ :=
  st0.Qprev * e₁.1 * e₂.1 + st0.P * (e₁.1 * e₂.2 + e₁.2 * e₂.1) - st0.Q * e₁.2 * e₂.2

/-- Fundamental quadratic-form identity: `R² * F₀(u, v) = (R² u + P₀ v)² - D v²`. -/
private lemma startForm_identity {D : ℕ} {st0 : SipState}
    (hdisc : st0.P * st0.P + st0.Qprev * st0.Q = (D : ℤ)) (e : ℤ × ℤ) :
    st0.Qprev * startForm st0 e =
      (st0.Qprev * e.1 + st0.P * e.2) ^ 2 - (D : ℤ) * e.2 ^ 2 := by
  unfold startForm
  rw [← hdisc]
  ring

/-- Joint induction proving all five invariants of `(Xᵢ₋₁, Xᵢ)` and `(eᵢ₋₁, eᵢ)` simultaneously. -/
private lemma sipVec_invariants {D R sσ : ℕ} :
    ∀ i : ℕ,
      let st0 := sipInit D R sσ
      let sti := sipRun D R sσ i
      let (Xm1, X0) := sipXPair D R sσ i
      let (em1, e0) := sipVecPair D R sσ i
      Xm1 = st0.Qprev * em1.1 + st0.P * em1.2 ∧
      X0 = st0.Qprev * e0.1 + st0.P * e0.2 ∧
      startForm st0 em1 = (-1 : ℤ) ^ i * sti.Qprev ∧
      startForm st0 e0 = (-1 : ℤ) ^ (i + 1) * sti.Q ∧
      startBilin st0 em1 e0 = (-1 : ℤ) ^ i * sti.P := by
  intro i
  induction i with
  | zero =>
    dsimp only [sipRun, sipXPair, sipVecPair, startForm, startBilin]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [sipInit]
    · ring
    · simp
    · simp
    · simp
  | succ k ih =>
    rcases ih with ⟨hXm1, hX0, hFm1, hF0, hB⟩
    set st0 := sipInit D R sσ
    set stk := sipRun D R sσ k
    set b := sipQuot (Nat.sqrt D : ℤ) stk
    set em1 := (sipVecPair D R sσ k).1
    set e0 := (sipVecPair D R sσ k).2
    set e1 : ℤ × ℤ := (em1.1 + b * e0.1, em1.2 + b * e0.2)
    change (sipXPair D R sσ k).2 = st0.Qprev * e0.1 + st0.P * e0.2 ∧
      (sipXPair D R sσ k).1 + b * (sipXPair D R sσ k).2 = st0.Qprev * e1.1 + st0.P * e1.2 ∧
      startForm st0 e0 = (-1 : ℤ) ^ (k + 1) * (sipStep (Nat.sqrt D : ℤ) stk).Qprev ∧
      startForm st0 e1 = (-1 : ℤ) ^ (k + 2) * (sipStep (Nat.sqrt D : ℤ) stk).Q ∧
      startBilin st0 e0 e1 = (-1 : ℤ) ^ (k + 1) * (sipStep (Nat.sqrt D : ℤ) stk).P
    refine ⟨hX0, ?_, hF0, ?_, ?_⟩
    · rw [hXm1, hX0]; dsimp only [e1]; ring
    · have hF_expand : startForm st0 e1 =
          startForm st0 em1 + 2 * b * startBilin st0 em1 e0 + b * b * startForm st0 e0 := by
        unfold startForm startBilin; dsimp only [e1]; ring
      rw [hF_expand, hFm1, hB, hF0]
      simp only [sipStep]
      have hsign1 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by ring
      have hsign2 : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by ring
      rw [hsign1, hsign2]
      ring
    · have hB_expand : startBilin st0 e0 e1 =
          startBilin st0 em1 e0 + b * startForm st0 e0 := by
        unfold startForm startBilin; dsimp only [e1]; ring
      rw [hB_expand, hB, hF0]
      simp only [sipStep]
      have hsign1 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by ring
      rw [hsign1]
      ring

/-- **Theorem 2 (Exact Alternating Congruence modulo `D`)**:
for every `i ≥ 0`, `Xᵢ² ≡ (-1)^(i+1) * R² * Qᵢ [ZMOD D]`. -/
theorem sipX_sq_modEq_D {D R sσ : ℕ}
    (hnsq : Nat.sqrt D * Nat.sqrt D < D)
    (hR2 : 2 ≤ R)
    (hR2lt : R * R < Nat.sqrt D)
    (hroot : ((R * R : ℕ) : ℤ) ∣ (D : ℤ) - (sσ : ℤ) * (sσ : ℤ))
    (i : ℕ) :
    (D : ℤ) ∣ (sipX D R sσ i) ^ 2 -
      (-1 : ℤ) ^ (i + 1) * ((R * R : ℕ) : ℤ) * (sipRun D R sσ i).Q := by
  have hdisc0 := (sipInit_isReduced hnsq hR2 hR2lt hroot).1.1
  have hinv := sipVec_invariants (D := D) (R := R) (sσ := sσ) i
  rcases hinv with ⟨_, hX0, _, hF0, _⟩
  set e0 := (sipVecPair D R sσ i).2
  have hid := startForm_identity hdisc0 e0
  have hQprev0 : (sipInit D R sσ).Qprev = ((R * R : ℕ) : ℤ) := rfl
  refine ⟨e0.2 ^ 2, ?_⟩
  change (sipXPair D R sσ i).2 ^ 2 - _ = _
  rw [hX0, hQprev0]
  rw [hF0, hQprev0] at hid
  linarith

/-- **Theorem 2 (Modulo `N`)**: whenever `N ∣ D` (i.e. `D = k * N` for any multiplier `k`),
`Xᵢ² ≡ (-1)^(i+1) * R² * Qᵢ [ZMOD N]` holds for every `i ≥ 0`. -/
theorem sipX_sq_modEq_N {N D R sσ : ℕ}
    (hND : N ∣ D)
    (hnsq : Nat.sqrt D * Nat.sqrt D < D)
    (hR2 : 2 ≤ R)
    (hR2lt : R * R < Nat.sqrt D)
    (hroot : ((R * R : ℕ) : ℤ) ∣ (D : ℤ) - (sσ : ℤ) * (sσ : ℤ))
    (i : ℕ) :
    (N : ℤ) ∣ (sipX D R sσ i) ^ 2 - (-1 : ℤ) ^ (i + 1) * ((R * R : ℕ) : ℤ) * (sipRun D R sσ i).Q :=
  dvd_trans (Int.natCast_dvd_natCast.mpr hND) (sipX_sq_modEq_D hnsq hR2 hR2lt hroot i)

/-! ### `𝔽₂⁵` Relation Algebra over `{-1, 2, 3, 5, 7}` -/

/-- A 5-bit exponent vector `(e_neg, e_2, e_3, e_5, e_7) ∈ 𝔽₂⁵`. -/
@[ext]
structure F2Mask5 where
  bNeg : Bool
  b2 : Bool
  b3 : Bool
  b5 : Bool
  b7 : Bool
  deriving DecidableEq, Repr

def F2Mask5.zero : F2Mask5 := ⟨false, false, false, false, false⟩

def F2Mask5.xor (a b : F2Mask5) : F2Mask5 :=
  ⟨Bool.xor a.bNeg b.bNeg, Bool.xor a.b2 b.b2, Bool.xor a.b3 b.b3,
   Bool.xor a.b5 b.b5, Bool.xor a.b7 b.b7⟩

/-- Signed integer value `(-1)^bNeg * 2^b2 * 3^b3 * 5^b5 * 7^b7` of a 5-bit mask. -/
def F2Mask5.val (m : F2Mask5) : ℤ :=
  (if m.bNeg then -1 else 1) *
  (if m.b2 then 2 else 1) *
  (if m.b3 then 3 else 1) *
  (if m.b5 then 5 else 1) *
  (if m.b7 then 7 else 1)

/-- Common prime square factor `sq_f` absorbed into `Y` when combining two `𝔽₂⁵` relations. -/
def F2Mask5.commonSqFactor (a b : F2Mask5) : ℤ :=
  (if a.b2 && b.b2 then 2 else 1) *
  (if a.b3 && b.b3 then 3 else 1) *
  (if a.b5 && b.b5 then 5 else 1) *
  (if a.b7 && b.b7 then 7 else 1)

private lemma mask_val_mul (a b : F2Mask5) :
    a.val * b.val = (a.xor b).val * (a.commonSqFactor b) ^ 2 := by
  unfold F2Mask5.val F2Mask5.xor F2Mask5.commonSqFactor
  have hneg : ∀ x y : Bool, (if x then (-1 : ℤ) else 1) * (if y then -1 else 1) =
      if Bool.xor x y then -1 else 1 := by intro x y; cases x <;> cases y <;> rfl
  have hp : ∀ (p : ℤ) (x y : Bool), (if x then p else 1) * (if y then p else 1) =
      (if Bool.xor x y then p else 1) * (if x && y then p else 1) ^ 2 := by
    intro p x y; cases x <;> cases y <;> simp [sq]
  have h0 := hneg a.bNeg b.bNeg
  have h2 := hp 2 a.b2 b.b2
  have h3 := hp 3 a.b3 b.b3
  have h5 := hp 5 a.b5 b.b5
  have h7 := hp 7 a.b7 b.b7
  calc
    (if a.bNeg then (-1 : ℤ) else 1) * (if a.b2 then 2 else 1) * (if a.b3 then 3 else 1) *
      (if a.b5 then 5 else 1) * (if a.b7 then 7 else 1) *
      ((if b.bNeg then -1 else 1) * (if b.b2 then 2 else 1) * (if b.b3 then 3 else 1) *
      (if b.b5 then 5 else 1) * (if b.b7 then 7 else 1))
        = ((if a.bNeg then (-1 : ℤ) else 1) * (if b.bNeg then -1 else 1)) *
          ((if a.b2 then 2 else 1) * (if b.b2 then 2 else 1)) *
          ((if a.b3 then 3 else 1) * (if b.b3 then 3 else 1)) *
          ((if a.b5 then 5 else 1) * (if b.b5 then 5 else 1)) *
          ((if a.b7 then 7 else 1) * (if b.b7 then 7 else 1)) := by ring
    _ = _ := by rw [h0, h2, h3, h5, h7]; ring

/-- **`𝔽₂⁵` Relation Combination Soundness**: multiplying two relations
`X₁² ≡ m₁.val * Y₁² [ZMOD N]` and `X₂² ≡ m₂.val * Y₂² [ZMOD N]` produces a valid
combined relation with XORed mask `m₁.xor m₂` and `Y' = Y₁ * Y₂ * commonSqFactor m₁ m₂`. -/
theorem f2_5_relation_combine {N : ℕ} {m₁ m₂ : F2Mask5} {X₁ Y₁ X₂ Y₂ : ℤ}
    (h1 : (N : ℤ) ∣ X₁ ^ 2 - m₁.val * Y₁ ^ 2)
    (h2 : (N : ℤ) ∣ X₂ ^ 2 - m₂.val * Y₂ ^ 2) :
    (N : ℤ) ∣ (X₁ * X₂) ^ 2 - (m₁.xor m₂).val * (Y₁ * Y₂ * m₁.commonSqFactor m₂) ^ 2 := by
  have hid : (X₁ * X₂) ^ 2 - (m₁.xor m₂).val * (Y₁ * Y₂ * m₁.commonSqFactor m₂) ^ 2 =
      X₂ ^ 2 * (X₁ ^ 2 - m₁.val * Y₁ ^ 2) +
      m₁.val * Y₁ ^ 2 * (X₂ ^ 2 - m₂.val * Y₂ ^ 2) := by
    have hm := mask_val_mul m₁ m₂
    calc
      (X₁ * X₂) ^ 2 - (m₁.xor m₂).val * (Y₁ * Y₂ * m₁.commonSqFactor m₂) ^ 2
          = X₁ ^ 2 * X₂ ^ 2 -
              ((m₁.xor m₂).val * (m₁.commonSqFactor m₂) ^ 2) * (Y₁ ^ 2 * Y₂ ^ 2) := by ring
      _ = X₁ ^ 2 * X₂ ^ 2 - (m₁.val * m₂.val) * (Y₁ ^ 2 * Y₂ ^ 2) := by rw [← hm]
      _ = X₂ ^ 2 * (X₁ ^ 2 - m₁.val * Y₁ ^ 2) +
            m₁.val * Y₁ ^ 2 * (X₂ ^ 2 - m₂.val * Y₂ ^ 2) := by ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

/-- When Gaussian elimination over `𝔽₂⁵` produces a zero-mask relation `F2Mask5.zero`,
reducing `X, Y` modulo `N` gives `x² ≡ y² [MOD N]`, directly exposing a nontrivial factor
`Nat.gcd (x - y) N` of `N`. -/
theorem f2_5_zero_mask_splits {N x y : ℕ} (hN : 2 ≤ N) (hyx : y ≤ x)
    (hrel : (N : ℤ) ∣ (x : ℤ) ^ 2 - F2Mask5.zero.val * (y : ℤ) ^ 2)
    (hsub : ¬N ∣ x - y) (hadd : ¬N ∣ x + y) :
    1 < Nat.gcd (x - y) N ∧ Nat.gcd (x - y) N < N ∧ Nat.gcd (x - y) N ∣ N := by
  have hval : F2Mask5.zero.val = 1 := rfl
  rw [hval, one_mul] at hrel
  have hprod_z : (N : ℤ) ∣ ((x - y : ℕ) : ℤ) * ((x + y : ℕ) : ℤ) := by
    have heq : ((x - y : ℕ) : ℤ) * ((x + y : ℕ) : ℤ) = (x : ℤ) ^ 2 - (y : ℤ) ^ 2 := by
      have hsub_z : ((x - y : ℕ) : ℤ) = (x : ℤ) - (y : ℤ) := Int.ofNat_sub hyx
      rw [hsub_z]; push_cast; ring
    rw [heq]; exact hrel
  have hprod : N ∣ (x - y) * (x + y) := by
    have : ((N : ℕ) : ℤ) ∣ (((x - y) * (x + y) : ℕ) : ℤ) := by push_cast; exact hprod_z
    exact Int.natCast_dvd_natCast.mp this
  have hdvd : Nat.gcd (x - y) N ∣ N := Nat.gcd_dvd_right (x - y) N
  have hle : Nat.gcd (x - y) N ≤ N := Nat.gcd_le_right (x - y) (by omega)
  have hlt : Nat.gcd (x - y) N < N := by
    by_contra hge
    have heq : Nat.gcd (x - y) N = N := by omega
    exact hsub (heq ▸ Nat.gcd_dvd_left (x - y) N)
  have hgt : 1 < Nat.gcd (x - y) N := by
    by_contra hle1
    have hpos : 0 < Nat.gcd (x - y) N := Nat.gcd_pos_of_pos_right (x - y) (by omega)
    have hcop : N.Coprime (x - y) := by rw [Nat.Coprime, Nat.gcd_comm]; omega
    exact hadd (hcop.dvd_of_dvd_mul_left hprod)
  exact ⟨hgt, hlt, hdvd⟩

/-! ## Section 4: Theorem 3 — 2-Adic Disjoint Mod-8 Euler-Product Cofactor Partition -/

/-- The 8 odd squarefree divisors of `105 = 3 * 5 * 7`. -/
def oddDivisors105 : Finset ℕ := {1, 3, 5, 7, 15, 21, 35, 105}

/-- The 16 squarefree divisors of `210 = 2 * 3 * 5 * 7`. -/
def sqfreeDivisors210 : Finset ℕ := {1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210}

private lemma dvd_prime_mul_cases {p m d : ℕ} (hp : p.Prime) (hd : d ∣ p * m) :
    d ∣ m ∨ ∃ d', d = p * d' ∧ d' ∣ m := by
  by_cases hpd : p ∣ d
  · rcases hpd with ⟨d', rfl⟩
    exact Or.inr ⟨d', rfl, (mul_dvd_mul_iff_left hp.ne_zero).mp hd⟩
  · exact Or.inl ((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd)

lemma mem_oddDivisors105_iff (d : ℕ) :
    d ∈ oddDivisors105 ↔ d ∣ 105 := by
  constructor
  · intro hd
    simp only [oddDivisors105, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hd
    have h105 : (105 : ℕ) = 3 * (5 * (7 * 1)) := by decide
    rw [h105] at hd
    have h7 : Nat.Prime 7 := by norm_num
    rcases dvd_prime_mul_cases Nat.prime_three hd with h1 | ⟨d1, rfl, h1⟩
    · rcases dvd_prime_mul_cases Nat.prime_five h1 with h2 | ⟨d2, rfl, h2⟩
      · rcases dvd_prime_mul_cases h7 h2 with h3 | ⟨d3, rfl, h3⟩
        · rw [Nat.dvd_one.mp h3]; simp [oddDivisors105]
        · rw [Nat.dvd_one.mp h3]; simp [oddDivisors105]
      · rcases dvd_prime_mul_cases h7 h2 with h3 | ⟨d3, rfl, h3⟩
        · rw [Nat.dvd_one.mp h3]; simp [oddDivisors105]
        · rw [Nat.dvd_one.mp h3]; simp [oddDivisors105]
    · rcases dvd_prime_mul_cases Nat.prime_five h1 with h2 | ⟨d2, rfl, h2⟩
      · rcases dvd_prime_mul_cases h7 h2 with h3 | ⟨d3, rfl, h3⟩
        · rw [Nat.dvd_one.mp h3]; simp [oddDivisors105]
        · rw [Nat.dvd_one.mp h3]; simp [oddDivisors105]
      · rcases dvd_prime_mul_cases h7 h2 with h3 | ⟨d3, rfl, h3⟩
        · rw [Nat.dvd_one.mp h3]; simp [oddDivisors105]
        · rw [Nat.dvd_one.mp h3]; simp [oddDivisors105]

/-- Exact characterization of `sqfreeDivisors210`: all positive divisors of `210`. -/
lemma mem_sqfreeDivisors210_iff (d : ℕ) :
    d ∈ sqfreeDivisors210 ↔ d ∣ 210 := by
  constructor
  · intro hd
    simp only [sqfreeDivisors210, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hd
    have h210 : (210 : ℕ) = 2 * 105 := by decide
    rw [h210] at hd
    rcases dvd_prime_mul_cases Nat.prime_two hd with h1 | ⟨d1, rfl, h1⟩
    · have hm := (mem_oddDivisors105_iff d).mpr h1
      simp only [oddDivisors105, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sqfreeDivisors210]
    · have hm := (mem_oddDivisors105_iff d1).mpr h1
      simp only [oddDivisors105, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sqfreeDivisors210]

/-- Every divisor of `210` is squarefree (since `210 = 2 * 3 * 5 * 7`). -/
lemma squarefree_of_dvd_210 {d : ℕ} (hd : d ∣ 210) : Squarefree d := by
  have h210 : Squarefree 210 := by
    have h6 : Squarefree (2 * 3) :=
      Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
    have h30 : Squarefree ((2 * 3) * 5) :=
      Nat.squarefree_mul_iff.mpr ⟨by decide, h6, Nat.prime_five.squarefree⟩
    have h7 : Nat.Prime 7 := by norm_num
    have h210' : Squarefree (((2 * 3) * 5) * 7) :=
      Nat.squarefree_mul_iff.mpr ⟨by decide, h30, h7.squarefree⟩
    exact h210'
  exact h210.squarefree_of_dvd hd

/-- The two odd cofactors assigned to each odd residue class modulo 8. -/
def mod8CofactorPair (r : ℕ) : Finset ℕ :=
  if r = 1 then {1, 105}
  else if r = 3 then {3, 35}
  else if r = 5 then {5, 21}
  else if r = 7 then {7, 15}
  else ∅

/-- Every odd square satisfies `w² % 8 = 1`. -/
lemma odd_sq_mod_eight {w : ℕ} (hw : w % 2 = 1) : (w * w) % 8 = 1 := by
  have hcases : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 := by omega
  rw [Nat.mul_mod]
  rcases hcases with h | h | h | h <;> rw [h]

/-- **Theorem 3a (Disjoint Mod-8 Partition of Odd Cofactors)**:
for any odd `u : ℕ`, `u = d * w²` for some `d ∣ 105` if and only if there is a `d`
in the exact 2-element class `mod8CofactorPair (u % 8)` such that `d ∣ u` and `u / d` is
a square (and any such quotient automatically satisfies `(u / d) % 8 = 1`). -/
theorem mod8_cofactor_partition_iff {u : ℕ} (hu : u % 2 = 1) :
    (∃ d, d ∣ 105 ∧ ∃ w, u = d * (w * w)) ↔
    ∃ d ∈ mod8CofactorPair (u % 8), d ∣ u ∧ ∃ w, u / d = w * w ∧ (u / d) % 8 = 1 := by
  have h105_mem : ∀ d, d ∣ 105 ↔ d ∈ oddDivisors105 := fun d => (mem_oddDivisors105_iff d).symm
  constructor
  · rintro ⟨d, hd105, w, hdw⟩
    have hw_odd : w % 2 = 1 := by
      by_contra h
      have hw2 : w % 2 = 0 := by omega
      have hww2 : (w * w) % 2 = 0 := by rw [Nat.mul_mod, hw2]
      have : u % 2 = 0 := by rw [hdw, Nat.mul_mod, hww2]; simp
      omega
    have hw8 : (w * w) % 8 = 1 := odd_sq_mod_eight hw_odd
    have hu8 : u % 8 = d % 8 := by
      rw [hdw, Nat.mul_mod, hw8, mul_one, Nat.mod_mod]
    have hd_mem := (h105_mem d).mp hd105
    have hd_pair : d ∈ mod8CofactorPair (u % 8) := by
      rw [hu8]
      simp only [oddDivisors105, Finset.mem_insert, Finset.mem_singleton] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [mod8CofactorPair]
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd105 (by decide)
    have hq : u / d = w * w := by rw [hdw, Nat.mul_div_cancel_left _ hd_pos]
    exact ⟨d, hd_pair, ⟨w * w, hdw⟩, w, hq, by rw [hq]; exact hw8⟩
  · rintro ⟨d, hd_pair, hd_u, w, hq, _⟩
    have hd105 : d ∣ 105 := by
      have hu8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
      rcases hu8 with h | h | h | h <;> rw [h] at hd_pair <;>
        simp only [mod8CofactorPair, Finset.mem_insert, Finset.mem_singleton, ↓reduceIte,
          OfNat.ofNat_ne_one, Nat.reduceEqDiff] at hd_pair <;>
        rcases hd_pair with rfl | rfl <;> decide
    refine ⟨d, hd105, w, ?_⟩
    rw [← hq, Nat.mul_div_cancel' hd_u]

/-- **Theorem 3b (2-Adic Lifting)**: every positive `Q = 2^e * u` (`u` odd) has the form
`d * w²` with `d ∣ 210` if and only if `u = d_odd * w_odd²` for some
`d_odd ∈ mod8CofactorPair (u % 8)` (with `d = d_odd` when `Even e`, and `d = 2 * d_odd` when
`Odd e`). -/
theorem two_adic_mod8_iff {Q e u : ℕ} (hu : u % 2 = 1) (hQ : Q = 2 ^ e * u) :
    (∃ d, d ∣ 210 ∧ ∃ w, Q = d * (w * w)) ↔
    ∃ d_odd ∈ mod8CofactorPair (u % 8), d_odd ∣ u ∧ ∃ w_odd, u / d_odd = w_odd * w_odd := by
  constructor
  · rintro ⟨d, hd210, w, hdw⟩
    have hsq_d : Squarefree d := squarefree_of_dvd_210 hd210
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd210 (by decide)
    have hQ_pos : 0 < Q := by
      rw [hQ]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hw_pos : 0 < w := by
      by_contra h0
      have : w = 0 := by omega
      rw [this, mul_zero, mul_zero] at hdw; omega
    -- Factor out the exact power of 2 from `d` and `w`:
    let d_odd := if d % 2 = 0 then d / 2 else d
    have hd_odd_parity : d_odd % 2 = 1 := by
      dsimp only [d_odd]
      split_ifs with h2
      · by_contra h4
        have h4dvd : 2 * 2 ∣ d := by omega
        exact Nat.prime_two.not_isUnit (hsq_d 2 h4dvd)
      · omega
    have hd_odd_dvd : d_odd ∣ 105 := by
      have hd_mem := (mem_sqfreeDivisors210_iff d).mpr hd210
      dsimp only [d_odd]
      simp only [sqfreeDivisors210, Finset.mem_insert, Finset.mem_singleton] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    -- Write `w = 2^a * w_odd` using `Nat.ordProj` / `Nat.ordCompl`.
    set a := w.factorization 2
    set w_odd := w / 2 ^ a
    have h2a_dvd : 2 ^ a ∣ w := Nat.ordProj_dvd w 2
    have hw_eq : w = 2 ^ a * w_odd := (Nat.mul_div_cancel' h2a_dvd).symm
    have hw_odd_parity : w_odd % 2 = 1 := by
      have hndvd : ¬(2 ∣ w_odd) :=
        Nat.not_dvd_ordCompl Nat.prime_two (Nat.pos_iff_ne_zero.mp hw_pos)
      omega
    -- Compare 2-adic parts of `2^e * u = d * w²`:
    have heq_u : u = d_odd * (w_odd * w_odd) := by
      have hd_eq : d = 2 ^ (if d % 2 = 0 then 1 else 0) * d_odd := by
        dsimp only [d_odd]; split_ifs <;> omega
      set e' := (if d % 2 = 0 then 1 else 0) + 2 * a
      have hprod : 2 ^ e * u = 2 ^ e' * (d_odd * (w_odd * w_odd)) := by
        calc
          2 ^ e * u = Q := hQ.symm
          _ = d * (w * w) := hdw
          _ = (2 ^ (if d % 2 = 0 then 1 else 0) * d_odd) * ((2 ^ a * w_odd) * (2 ^ a * w_odd)) := by
            rw [← hd_eq, ← hw_eq]
          _ = (2 ^ (if d % 2 = 0 then 1 else 0) * (2 ^ a * 2 ^ a)) * (d_odd * (w_odd * w_odd)) := by
            ring
          _ = 2 ^ e' * (d_odd * (w_odd * w_odd)) := by
            dsimp only [e']
            rw [← pow_add, ← pow_add, two_mul]
      have hww_odd : (w_odd * w_odd) % 2 = 1 := by rw [Nat.mul_mod, hw_odd_parity]
      have hrhs_odd : (d_odd * (w_odd * w_odd)) % 2 = 1 := by
        rw [Nat.mul_mod, hd_odd_parity, hww_odd]
      have hcop_u : (2 ^ e).Coprime u :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left e
      have hcop_r : (2 ^ e').Coprime (d_odd * (w_odd * w_odd)) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left e'
      have hpow_eq : 2 ^ e = 2 ^ e' := by
        have h1 : 2 ^ e ∣ 2 ^ e' := by
          have hdvd : 2 ^ e ∣ 2 ^ e' * (d_odd * (w_odd * w_odd)) := ⟨u, hprod.symm⟩
          have hcop' : (2 ^ e).Coprime (d_odd * (w_odd * w_odd)) :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left e
          exact hcop'.dvd_of_dvd_mul_right hdvd
        have h2 : 2 ^ e' ∣ 2 ^ e := by
          have hdvd : 2 ^ e' ∣ 2 ^ e * u := ⟨d_odd * (w_odd * w_odd), hprod⟩
          have hcop' : (2 ^ e').Coprime u :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left e'
          exact hcop'.dvd_of_dvd_mul_right hdvd
        exact Nat.dvd_antisymm h1 h2
      rw [hpow_eq] at hprod
      exact Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) hprod
    obtain ⟨d', hd'_pair, hd'_u, w', hq', _⟩ :=
      (mod8_cofactor_partition_iff hu).mp ⟨d_odd, hd_odd_dvd, w_odd, heq_u⟩
    exact ⟨d', hd'_pair, hd'_u, w', hq'⟩
  · rintro ⟨d_odd, hd_pair, hd_u, w_odd, hq⟩
    have ⟨d', hd'105, w', hu_eq⟩ :=
      (mod8_cofactor_partition_iff hu).mpr ⟨d_odd, hd_pair, hd_u, w_odd, hq, by
        have hw_odd : w_odd % 2 = 1 := by
          by_contra h
          have hw0 : w_odd % 2 = 0 := by omega
          have hsq0 : (w_odd * w_odd) % 2 = 0 := by rw [Nat.mul_mod, hw0]
          have hu0 : u % 2 = 0 := by
            have hmul := Nat.mul_div_cancel' hd_u
            rw [← hmul, hq, Nat.mul_mod, hsq0]; simp
          omega
        rw [hq]; exact odd_sq_mod_eight hw_odd⟩
    by_cases he : e % 2 = 0
    · refine ⟨d', dvd_trans hd'105 (by decide), 2 ^ (e / 2) * w', ?_⟩
      rw [hQ, hu_eq]
      have he2 : e = e / 2 + e / 2 := by omega
      calc
        2 ^ e * (d' * (w' * w')) = (2 ^ (e / 2) * 2 ^ (e / 2)) * (d' * (w' * w')) := by
          rw [← pow_add, ← he2]
        _ = d' * (2 ^ (e / 2) * w' * (2 ^ (e / 2) * w')) := by ring
    · refine ⟨2 * d', mul_dvd_mul_left 2 hd'105, 2 ^ (e / 2) * w', ?_⟩
      rw [hQ, hu_eq]
      have he2 : e = (e / 2 + e / 2) + 1 := by omega
      calc
        2 ^ e * (d' * (w' * w')) = (2 * (2 ^ (e / 2) * 2 ^ (e / 2))) * (d' * (w' * w')) := by
          rw [← pow_add, ← pow_succ', ← he2]
        _ = 2 * d' * (2 ^ (e / 2) * w' * (2 ^ (e / 2) * w')) := by ring

/-- Uniqueness of squarefree-times-square decomposition `d₁ * w₁² = d₂ * w₂²` for
squarefree `d₁, d₂`. -/
private lemma sqfree_mul_sq_unique {d₁ d₂ w₁ w₂ : ℕ}
    (hs1 : Squarefree d₁) (hs2 : Squarefree d₂) (hw1 : 0 < w₁) (hw2 : 0 < w₂)
    (heq : d₁ * (w₁ * w₁) = d₂ * (w₂ * w₂)) :
    d₁ = d₂ ∧ w₁ = w₂ := by
  have hd1_pos : 0 < d₁ := Nat.pos_of_ne_zero (fun h => by simp [h] at hs1)
  have hd2_pos : 0 < d₂ := Nat.pos_of_ne_zero (fun h => by simp [h] at hs2)
  have hd_eq : d₁ = d₂ := by
    apply Nat.eq_of_factorization_eq
      (Nat.pos_iff_ne_zero.mp hd1_pos) (Nat.pos_iff_ne_zero.mp hd2_pos)
    intro p
    by_cases hp : p.Prime
    · have hfac := congrArg (fun n => n.factorization p) heq
      rw [Nat.factorization_mul (Nat.pos_iff_ne_zero.mp hd1_pos) (Nat.mul_pos hw1 hw1).ne',
          Nat.factorization_mul (Nat.pos_iff_ne_zero.mp hd2_pos) (Nat.mul_pos hw2 hw2).ne',
          Nat.factorization_mul hw1.ne' hw1.ne',
          Nat.factorization_mul hw2.ne' hw2.ne'] at hfac
      simp only [Finsupp.add_apply] at hfac
      have hle1 : d₁.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ d₁.factorization p := by omega
        have hp2 : p * p ∣ d₁ := by
          have := Nat.ordProj_dvd d₁ p
          have hle : p ^ 2 ∣ p ^ d₁.factorization p := Nat.pow_dvd_pow p h2
          simpa [sq] using dvd_trans hle this
        exact hp.not_isUnit (hs1 p hp2)
      have hle2 : d₂.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ d₂.factorization p := by omega
        have hp2 : p * p ∣ d₂ := by
          have := Nat.ordProj_dvd d₂ p
          have hle : p ^ 2 ∣ p ^ d₂.factorization p := Nat.pow_dvd_pow p h2
          simpa [sq] using dvd_trans hle this
        exact hp.not_isUnit (hs2 p hp2)
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime d₁ hp,
          Nat.factorization_eq_zero_of_not_prime d₂ hp]
  subst hd_eq
  have hwsq : w₁ * w₁ = w₂ * w₂ := Nat.mul_left_cancel hd1_pos heq
  refine ⟨rfl, ?_⟩
  nlinarith only [hwsq, hw1, hw2]

/-- **Theorem 3c (Exact Euler-Product Counting Identity)**:
the number of positive integers `Q ≤ X` of the form `d * w²` with `d ∣ 210` equals
exactly `∑ d ∈ sqfreeDivisors210, Nat.sqrt (X / d)` (asymptotically
`√X * ∏_{r ∈ {2,3,5,7}} (1 + 1/√r) ≈ 5.3698 √X`, doubled to `≈ 10.7396 √X` across both signs). -/
theorem card_sqfree_dvd_210_eq_sum_sqrt (X : ℕ) :
    ((Finset.Icc 1 X).filter (fun Q => ∃ d ∈ sqfreeDivisors210, ∃ w ≤ Q, Q = d * (w * w))).card =
      ∑ d ∈ sqfreeDivisors210, Nat.sqrt (X / d) := by
  let S := sqfreeDivisors210.sigma (fun d => Finset.Icc 1 (Nat.sqrt (X / d)))
  have hS_card : S.card = ∑ d ∈ sqfreeDivisors210, Nat.sqrt (X / d) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    simp
  rw [← hS_card]
  -- Map `(d, w) ∈ S` directly to `d * (w * w)`!
  exact (Finset.card_bij (s := S)
    (t := (Finset.Icc 1 X).filter (fun Q => ∃ d ∈ sqfreeDivisors210, ∃ w ≤ Q, Q = d * (w * w)))
    (fun p _ => p.1 * (p.2 * p.2))
    (by
      rintro ⟨d, w⟩ hp
      simp only [S, Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨hd, hw1, hwle⟩
      have hd210 : d ∣ 210 := (mem_sqfreeDivisors210_iff d).mp hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd210 (by decide)
      have hwsq : w * w ≤ X / d := Nat.le_sqrt.mp hwle
      have hleX : d * (w * w) ≤ X := by
        have := (Nat.le_div_iff_mul_le hd_pos).mp hwsq
        rwa [mul_comm] at this
      have hpos : 1 ≤ d * (w * w) := by
        have : 1 ≤ w * w := Nat.mul_le_mul hw1 hw1
        exact Nat.mul_le_mul hd_pos this
      have hwleQ : w ≤ d * (w * w) :=
        le_trans (Nat.le_mul_self w) (Nat.le_mul_of_pos_left (w * w) hd_pos)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hleX⟩, ⟨d, hd, w, hwleQ, rfl⟩⟩)
    (by
      rintro ⟨d₁, w₁⟩ hp₁ ⟨d₂, w₂⟩ hp₂ heq
      simp only [S, Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
      have hs1 := squarefree_of_dvd_210 ((mem_sqfreeDivisors210_iff d₁).mp hp₁.1)
      have hs2 := squarefree_of_dvd_210 ((mem_sqfreeDivisors210_iff d₂).mp hp₂.1)
      have ⟨hd, hw⟩ := sqfree_mul_sq_unique hs1 hs2 hp₁.2.1 hp₂.2.1 heq
      subst hd; subst hw; rfl)
    (by
      intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_Icc] at hQ
      rcases hQ with ⟨⟨hQ1, hQX⟩, d, hd, w, _, hdw⟩
      have hd210 : d ∣ 210 := (mem_sqfreeDivisors210_iff d).mp hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd210 (by decide)
      have hw1 : 1 ≤ w := by
        by_contra h0
        have : w = 0 := by omega
        rw [this, mul_zero, mul_zero] at hdw; omega
      have hwle : w ≤ Nat.sqrt (X / d) := by
        rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hd_pos, mul_comm, ← hdw]
        exact hQX
      exact ⟨⟨d, w⟩, Finset.mem_sigma.mpr ⟨hd, Finset.mem_Icc.mpr ⟨hw1, hwle⟩⟩, hdw.symm⟩)).symm

end SipQff
