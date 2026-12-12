/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Meet-in-the-Middle Primorial-Strand Collision Factoring (`MitM-SIP-QFF`)

This module formalizes the mathematical core of **MitM-SIP-QFF**, a subexponential
(`L_N[1/2, 1]`) extension of Atkin-Paired SIP-QFF designed for larger semiprimes
(100-160+ bits) without large polynomial sieve arrays.

Instead of walking reduced continued-fraction cycles (bounded by `Q_i < 2 * √D`) or
sieving polynomials of size `M * √D`, MitM-SIP-QFF chooses a squarefree product
`A = ∏ q_j` of `k` odd quadratic-residue primes and splits the `2^(k-1)` CRT square
roots `s_σ = ∑ σ_j B_j (mod A)` into two halves `L` and `R` of size `≈ 2^(k/2)`.
Sorting both halves and merging within a signed window `|r| ≤ Δ` produces exact
dual-sign congruences `P² ≡ A · Q (mod N)` whose cofactors `|Q|` are strictly
compressed *below* `√D`.

## Main Theorems

1. **CRT Signed-Sum & Meet-in-the-Middle Split** (`mitm_crt_sq_modEq`,
   `mitm_split_congruence`): Any sign vector `σ ∈ {-1, +1}^k` gives `s_σ² ≡ D (mod A)`,
   and any left/right collision `L(σ_L) - R(σ_R) ≡ r (mod A)` yields `(s_D + r)² ≡ D (mod A)`.
2. **Exact Dual-Sign Division & QR Factor-Base Restriction**
   (`mitm_collision_exact_div`, `mitm_collision_modEq_N`, `mitm_prime_dvd_Q_isSquare`):
   `Q = (P² - D) / A` is exact in `ℤ`, satisfies `P² ≡ A · Q (mod N)` without any
   replay recurrence, and every prime dividing `|Q|` has `D` as a square modulo `p`.
3. **Sub-`√D` Compression Bound** (`mitm_Q_abs_bound`, `mitm_Q_lt_sqrt_div`):
   For `|r| ≤ Δ ≤ s_D` and `4 K (Δ + 1) ≤ A`, every collision satisfies `|Q| < s_D / K`,
   compressing candidate cofactors strictly below `⌊√D⌋`.
4. **Bernstein Smooth-Part & Iterated-GCD Soundness** (`bernstein_gcd_smooth`,
   `bernstein_prime_pow_dvd_gcd`, `bernstein_cofactor_eq_one_iff`,
   `iterated_gcd_step_preserves_nonsmooth`, `iterated_gcd_termination_coprime`):
   For `P_B = ∏_{p ∈ B} p` and `r ≡ P_B (mod x)`, `gcd(r^(2^e), x)` is always `B`-smooth,
   and equals the exact `B`-smooth part of `x` whenever every `p`-adic valuation `v_p(x) ≤ 2^e`.
5. **1-Large-Prime Combination & Parity-Cancellation Splitting**
   (`one_lp_combine`, `f2_even_exponents_splits`):
   Matching two partial relations on a shared large prime `L` squares out `L` cleanly,
   and any subset of relations with all-even prime exponents produces `X² ≡ Y² (mod N)`
   and a non-trivial factor via `gcd(X - Y, N)`.
-/

namespace SipQff
namespace Mitm

open Finset

/-! ### Section 1: CRT Signed-Sum Square-Root & Meet-in-the-Middle Split (Theorem 1) -/

/-- Helper: if `m` divides every term `f j` for `j ≠ i`, then `(∑ j ∈ s, f j) ≡ f i [ZMOD m]`. -/
lemma sum_modEq_single_of_dvd_others {ι : Type*}
    (s : Finset ι) (f : ι → ℤ) (i : ι) (hi : i ∈ s) (m : ℤ)
    (hothers : ∀ j ∈ s, j ≠ i → m ∣ f j) :
    (∑ j ∈ s, f j) ≡ f i [ZMOD m] := by
  classical
  have hsplit : ∑ j ∈ s, f j = f i + ∑ j ∈ s.erase i, f j :=
    (Finset.add_sum_erase s f hi).symm
  rw [hsplit]
  have hdvd : m ∣ ∑ j ∈ s.erase i, f j :=
    Finset.dvd_sum fun j hj => hothers j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  rw [Int.modEq_iff_dvd]
  have hsub : f i - (f i + ∑ j ∈ s.erase i, f j) = -(∑ j ∈ s.erase i, f j) := by ring
  rw [hsub]
  exact dvd_neg.mpr hdvd

/-- Helper: if pairwise coprime moduli `q i` each divide `x`, then `∏ i ∈ s, q i` divides `x`. -/
lemma prod_dvd_of_pairwise_coprime {ι : Type*}
    (s : Finset ι) (q : ι → ℤ) (x : ℤ)
    (hcop : (s : Set ι).Pairwise fun i j => IsCoprime (q i) (q j))
    (hdvd : ∀ i ∈ s, q i ∣ x) :
    (∏ i ∈ s, q i) ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : q a ∣ x := hdvd a (Finset.mem_insert_self a t)
    have ht_dvd : (∏ i ∈ t, q i) ∣ x :=
      ih (hcop.mono (Finset.subset_insert a t))
         (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    have hcop_prod : IsCoprime (q a) (∏ i ∈ t, q i) := by
      have h' : ∀ j ∈ t, IsCoprime (q a) (q j) := fun j hj =>
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hj)
             (fun h => ha (h ▸ hj))
      clear ih ha_dvd ht_dvd hcop hdvd ha
      induction t using Finset.induction_on with
      | empty => simpa using isCoprime_one_right
      | @insert b u hbu ihu =>
        rw [Finset.prod_insert hbu]
        exact (h' b (Finset.mem_insert_self b u)).mul_right
          (ihu fun j hj => h' j (Finset.mem_insert_of_mem hj))
    exact hcop_prod.mul_dvd ha_dvd ht_dvd

/-- **Theorem 1a (CRT Signed-Sum Square-Root Invariant)**:
Let `q : ι → ℤ` be pairwise coprime moduli on `s`, `A = ∏ i ∈ s, q i`, and let `B : ι → ℤ`
be CRT basis vectors satisfying `B i ≡ sRoot i [ZMOD q i]` (where `(sRoot i)² ≡ D [ZMOD q i]`)
and `q j ∣ B i` for `j ≠ i`. Then for **every** sign vector `σ : ι → ℤ` with `(σ i)² = 1`,
the signed sum `∑ i ∈ s, σ i * B i` is a square root of `D` modulo `A`. -/
theorem mitm_crt_sq_modEq {ι : Type*}
    (s : Finset ι) (q sRoot B σ : ι → ℤ) (D : ℤ)
    (hcop : (s : Set ι).Pairwise fun i j => IsCoprime (q i) (q j))
    (hroot : ∀ i ∈ s, (sRoot i) ^ 2 ≡ D [ZMOD q i])
    (hB_diag : ∀ i ∈ s, B i ≡ sRoot i [ZMOD q i])
    (hB_off : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → q i ∣ B j)
    (hσ : ∀ i ∈ s, (σ i) ^ 2 = 1) :
    (∑ i ∈ s, σ i * B i) ^ 2 ≡ D [ZMOD ∏ i ∈ s, q i] := by
  rw [Int.modEq_iff_dvd]
  apply prod_dvd_of_pairwise_coprime s q (D - (∑ i ∈ s, σ i * B i) ^ 2) hcop
  intro i hi
  rw [← Int.modEq_iff_dvd]
  have hsum : (∑ j ∈ s, σ j * B j) ≡ σ i * B i [ZMOD q i] :=
    sum_modEq_single_of_dvd_others s (fun j => σ j * B j) i hi (q i)
      (fun j hj hne => dvd_mul_of_dvd_right (hB_off i hi j hj hne) (σ j))
  have hsq1 : (∑ j ∈ s, σ j * B j) ^ 2 ≡ (σ i * B i) ^ 2 [ZMOD q i] := hsum.pow 2
  have hsq2 : (σ i * B i) ^ 2 = (B i) ^ 2 := by
    calc (σ i * B i) ^ 2 = (σ i) ^ 2 * (B i) ^ 2 := by ring
      _ = 1 * (B i) ^ 2 := by rw [hσ i hi]
      _ = (B i) ^ 2 := one_mul _
  rw [hsq2] at hsq1
  exact hsq1.trans (((hB_diag i hi).pow 2).trans (hroot i hi))

/-- **Theorem 1b (Meet-in-the-Middle Split Collision Congruence)**:
Splitting `s = sL ∪ sR` (disjoint), define the left partial sum
`L = ∑ i ∈ sL, σ i * B i` and right target `R = sD - ∑ j ∈ sR, σ j * B j`.
Whenever `L - R ≡ r [ZMOD A]`, the shifted integer `P = sD + r` satisfies
`P² ≡ D [ZMOD A]`. -/
theorem mitm_split_congruence {ι : Type*} [DecidableEq ι]
    (sL sR : Finset ι) (hdisj : Disjoint sL sR)
    (q sRoot B σ : ι → ℤ) (D sD r : ℤ)
    (hcop : ((sL ∪ sR : Finset ι) : Set ι).Pairwise fun i j => IsCoprime (q i) (q j))
    (hroot : ∀ i ∈ sL ∪ sR, (sRoot i) ^ 2 ≡ D [ZMOD q i])
    (hB_diag : ∀ i ∈ sL ∪ sR, B i ≡ sRoot i [ZMOD q i])
    (hB_off : ∀ i ∈ sL ∪ sR, ∀ j ∈ sL ∪ sR, j ≠ i → q i ∣ B j)
    (hσ : ∀ i ∈ sL ∪ sR, (σ i) ^ 2 = 1)
    (hcoll : (∑ i ∈ sL, σ i * B i) - (sD - ∑ j ∈ sR, σ j * B j) ≡ r
      [ZMOD ∏ i ∈ sL ∪ sR, q i]) :
    (sD + r) ^ 2 ≡ D [ZMOD ∏ i ∈ sL ∪ sR, q i] := by
  set A := ∏ i ∈ sL ∪ sR, q i
  have hsum_eq : (∑ i ∈ sL, σ i * B i) + (∑ j ∈ sR, σ j * B j) =
      ∑ i ∈ sL ∪ sR, σ i * B i :=
    (Finset.sum_union hdisj).symm
  have hP_mod : sD + r ≡ ∑ i ∈ sL ∪ sR, σ i * B i [ZMOD A] := by
    have h1 : sD + ((∑ i ∈ sL, σ i * B i) - (sD - ∑ j ∈ sR, σ j * B j)) =
        ∑ i ∈ sL ∪ sR, σ i * B i := by
      rw [← hsum_eq]; ring
    calc sD + r ≡ sD + ((∑ i ∈ sL, σ i * B i) - (sD - ∑ j ∈ sR, σ j * B j)) [ZMOD A] :=
          Int.ModEq.add_left sD hcoll.symm
      _ = ∑ i ∈ sL ∪ sR, σ i * B i := h1
  exact (hP_mod.pow 2).trans
    (mitm_crt_sq_modEq (sL ∪ sR) q sRoot B σ D hcop hroot hB_diag hB_off hσ)

/-! ### Section 2: Exact Signed Division, Dual-Sign Congruence & QR Restriction (Theorem 2) -/

/-- **Theorem 2a (Exact Divisibility)**:
Whenever `P² ≡ D [ZMOD A]`, `Q = (P² - D) / A` is exact with zero remainder:
`A * Q = P² - D`. -/
theorem mitm_collision_exact_div (D A P : ℤ) (hmod : P ^ 2 ≡ D [ZMOD A]) :
    A * ((P ^ 2 - D) / A) = P ^ 2 - D := by
  have hdvd : A ∣ P ^ 2 - D := by
    have h := Int.modEq_iff_dvd.mp hmod.symm
    exact h
  exact Int.mul_ediv_cancel' hdvd

/-- **Theorem 2b (Dual-Sign Factoring Congruence Modulo `D` and `N`)**:
Setting `Q = (P² - D) / A`, we obtain `P² ≡ A * Q [ZMOD D]` and `P² ≡ A * Q [ZMOD N]`
for every `N ∣ D`, directly from `P` with zero continued-fraction replay. -/
theorem mitm_collision_modEq_N (D N A P : ℤ) (hN : N ∣ D) (hmod : P ^ 2 ≡ D [ZMOD A]) :
    P ^ 2 ≡ A * ((P ^ 2 - D) / A) [ZMOD N] := by
  have hexact := mitm_collision_exact_div D A P hmod
  rw [Int.modEq_iff_dvd]
  have hsub : A * ((P ^ 2 - D) / A) - P ^ 2 = -D := by linarith
  rw [hsub]
  exact dvd_neg.mpr hN

/-- **Theorem 2c (QR Factor-Base Restriction)**:
For every prime `p : ℕ` dividing `|Q|` (i.e., `(p : ℤ) ∣ Q`), `D` is a square in `ZMod p`.
Thus non-quadratic-residue primes can never divide any MitM-SIP-QFF cofactor `Q`. -/
theorem mitm_prime_dvd_Q_isSquare (D A P : ℤ) (p : ℕ)
    (hmod : P ^ 2 ≡ D [ZMOD A]) (hp : (p : ℤ) ∣ (P ^ 2 - D) / A) :
    IsSquare (D : ZMod p) := by
  have hexact := mitm_collision_exact_div D A P hmod
  have hp_dvd : (p : ℤ) ∣ P ^ 2 - D := by
    rw [← hexact]
    exact dvd_mul_of_dvd_right hp A
  refine ⟨(P : ZMod p), ?_⟩
  have hzero : ((P ^ 2 - D : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (P ^ 2 - D) p).mpr hp_dvd
  push_cast at hzero
  have heq : (P : ZMod p) ^ 2 = (D : ZMod p) := sub_eq_zero.mp hzero
  rw [← heq, sq]

/-! ### Section 3: Exact Sub-`√D` Compression Bound (Theorem 3) -/

/-- **Theorem 3a (General Signed Size Bound for `A * |Q|`)**:
Let `sD = ⌊√D⌋` (modeled by `sD² ≤ D` and `D ≤ sD² + 2 * sD`).
For any signed offset `r` with `|r| ≤ Δ`, the exact cofactor `Q = ((sD + r)² - D) / A`
satisfies `A * |Q| ≤ 2 * sD * Δ + Δ² + 2 * sD`. -/
theorem mitm_Q_abs_bound (D sD A r Δ : ℤ)
    (hsD_nonneg : 0 ≤ sD) (hA_pos : 0 < A)
    (hlo : sD ^ 2 ≤ D) (hhi : D ≤ sD ^ 2 + 2 * sD)
    (hr : |r| ≤ Δ) (hmod : (sD + r) ^ 2 ≡ D [ZMOD A]) :
    A * |( (sD + r) ^ 2 - D ) / A| ≤ 2 * sD * Δ + Δ ^ 2 + 2 * sD := by
  have hexact := mitm_collision_exact_div D A (sD + r) hmod
  have hAq : A * |((sD + r) ^ 2 - D) / A| = |(sD + r) ^ 2 - D| := by
    rw [← abs_of_pos hA_pos, ← abs_mul, abs_of_pos hA_pos, hexact]
  rw [hAq]
  have hr_bounds : -Δ ≤ r ∧ r ≤ Δ := abs_le.mp hr
  have hr_sq : r ^ 2 ≤ Δ ^ 2 := by nlinarith
  have h2sr_hi : 2 * sD * r ≤ 2 * sD * Δ := by nlinarith
  have h2sr_lo : -(2 * sD * Δ) ≤ 2 * sD * r := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- **Theorem 3b (Strict Sub-`√D` Compression Corollary)**:
Whenever `|r| ≤ Δ ≤ sD`, `K ≥ 1`, and `4 * K * (Δ + 1) ≤ A` (achieved by Meet-in-the-Middle
with `C` collisions and `K ≈ 2^(k-3) / C`), the cofactor `|Q|` is strictly compressed below
`sD / K` (i.e. `K * |Q| < sD` when `sD > 0`). -/
theorem mitm_Q_lt_sqrt_div (D sD A r Δ K : ℤ)
    (hsD_pos : 0 < sD) (hA_pos : 0 < A) (hΔ_nonneg : 0 ≤ Δ)
    (hlo : sD ^ 2 ≤ D) (hhi : D ≤ sD ^ 2 + 2 * sD)
    (hr : |r| ≤ Δ) (hΔ_le : Δ ≤ sD)
    (hA_ge : 4 * K * (Δ + 1) ≤ A)
    (hmod : (sD + r) ^ 2 ≡ D [ZMOD A]) :
    K * |((sD + r) ^ 2 - D) / A| < sD := by
  set Qabs := |((sD + r) ^ 2 - D) / A|
  have hQabs_nonneg : 0 ≤ Qabs := abs_nonneg _
  have hbound := mitm_Q_abs_bound D sD A r Δ (le_of_lt hsD_pos) hA_pos hlo hhi hr hmod
  have hnum : 2 * sD * Δ + Δ ^ 2 + 2 * sD ≤ 3 * sD * Δ + 2 * sD := by nlinarith
  have h1 : A * Qabs ≤ 3 * sD * Δ + 2 * sD := le_trans hbound hnum
  have h2 : 4 * K * (Δ + 1) * Qabs ≤ A * Qabs :=
    mul_le_mul_of_nonneg_right hA_ge hQabs_nonneg
  have h3 : 4 * (Δ + 1) * (K * Qabs) ≤ 3 * sD * Δ + 2 * sD := by linarith
  have h4 : 3 * sD * Δ + 2 * sD < 4 * (Δ + 1) * sD := by nlinarith
  have h5 : 4 * (Δ + 1) * (K * Qabs) < 4 * (Δ + 1) * sD := lt_of_le_of_lt h3 h4
  have hpos : 0 < 4 * (Δ + 1) := by linarith
  nlinarith

/-! ### Section 4: Bernstein Repeated-Squaring Smooth-Part Soundness (Theorem 4) -/

/-- A positive natural number `m` is `B`-smooth if every prime factor of `m` lies in `B`. -/
def IsSmoothOver (B : Finset ℕ) (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → p ∈ B

/-- The product of all primes in a finite factor base `B`. -/
def fbProd (B : Finset ℕ) : ℕ := ∏ p ∈ B, p

/-- **Theorem 4a (Bernstein GCD Smoothness Soundness)**:
If every element of `B` is prime and `r ≡ fbProd B [MOD x]`, then for any squaring depth
`e : ℕ`, `gcd(r^(2^e), x)` is guaranteed to be `B`-smooth (no prime outside `B` can divide it). -/
theorem bernstein_gcd_smooth (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (x r e : ℕ) (hrem : r ≡ fbProd B [MOD x]) :
    IsSmoothOver B (Nat.gcd (r ^ (2 ^ e)) x) := by
  intro p hp hpdvd
  have hp_r : p ∣ r ^ (2 ^ e) := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hp_x : p ∣ x := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hp_r1 : p ∣ r := hp.dvd_of_dvd_pow hp_r
  have hmod_p : r ≡ fbProd B [MOD p] := hrem.of_dvd hp_x
  have hp_prod : p ∣ fbProd B := (Nat.ModEq.dvd_iff hmod_p dvd_rfl).mp hp_r1
  have hex : ∃ q ∈ B, p ∣ q := by
    clear hrem hmod_p hp_r hp_x hp_r1
    induction B using Finset.induction_on with
    | empty =>
      simp only [fbProd, Finset.prod_empty, Nat.dvd_one] at hp_prod
      exact absurd hp_prod hp.ne_one
    | @insert a t ha ih =>
      rw [fbProd, Finset.prod_insert ha] at hp_prod
      rcases hp.dvd_mul.mp hp_prod with hpa | hpt
      · exact ⟨a, Finset.mem_insert_self a t, hpa⟩
      · rcases ih (fun q hq => hB q (Finset.mem_insert_of_mem hq)) hpt with ⟨q, hqt, hpq⟩
        exact ⟨q, Finset.mem_insert_of_mem hqt, hpq⟩
  rcases hex with ⟨q, hqB, hpq⟩
  have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp (hB q hqB)).mp hpq
  exact hqp ▸ hqB

/-- **Theorem 4b (Bernstein Prime-Power Capture)**:
If `p ∈ B` and `p ^ a ∣ x` with `a ≤ 2 ^ e`, then `p ^ a` divides `gcd(r^(2^e), x)`
whenever `r ≡ fbProd B [MOD x]`. -/
theorem bernstein_prime_pow_dvd_gcd (B : Finset ℕ) (x r e p a : ℕ)
    (hpB : p ∈ B) (hrem : r ≡ fbProd B [MOD x]) (hdvd : p ^ a ∣ x) (ha : a ≤ 2 ^ e) :
    p ^ a ∣ Nat.gcd (r ^ (2 ^ e)) x := by
  refine Nat.dvd_gcd ?_ hdvd
  have hmod_pow : r ^ (2 ^ e) ≡ (fbProd B) ^ (2 ^ e) [MOD p ^ a] :=
    (hrem.of_dvd hdvd).pow (2 ^ e)
  have hp_prod : p ∣ fbProd B := Finset.dvd_prod_of_mem (fun q => q) hpB
  have hpow_prod : p ^ a ∣ (fbProd B) ^ (2 ^ e) :=
    dvd_trans (Nat.pow_dvd_pow p ha) (pow_dvd_pow_of_dvd hp_prod (2 ^ e))
  exact (Nat.ModEq.dvd_iff hmod_pow dvd_rfl).mpr hpow_prod

/-- Helper: if every prime factor of `m` is in `B` and every prime power `p^a ∣ m` satisfies
`a ≤ k`, then `m ∣ (fbProd B) ^ k`. -/
lemma dvd_fbProd_pow_of_smooth (B : Finset ℕ) (m k : ℕ) (hm : 0 < m)
    (hsmooth : IsSmoothOver B m)
    (hval : ∀ p a : ℕ, p.Prime → p ^ a ∣ m → a ≤ k) :
    m ∣ (fbProd B) ^ k := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact one_dvd _
    · have hn_gt1 : 1 < n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hpB : p ∈ B := hsmooth p hp hpn
      -- Factor out the full p-part of n
      let a := Nat.factorization n p
      have ha_pos : 0 < a := hp.factorization_pos_of_dvd (by omega) hpn
      have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
      have ha_le : a ≤ k := hval p a hp hpa_dvd
      rcases hpa_dvd with ⟨m', hm'eq⟩
      have hm'_pos : 0 < m' := by
        by_contra h0
        have : m' = 0 := by omega
        rw [this, mul_zero] at hm'eq
        omega
      have hm'_lt : m' < n := by
        have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
        calc m' = 1 * m' := (one_mul m').symm
          _ < p ^ a * m' := Nat.mul_lt_mul_of_pos_right hpa_gt1 hm'_pos
          _ = n := hm'eq.symm
      have hp_not_dvd_m' : ¬ (p ∣ m') := by
        intro hpm'
        have hpa1 : p ^ (a + 1) ∣ n := by
          rw [hm'eq, pow_succ]
          rcases hpm' with ⟨t, rfl⟩
          exact ⟨t, by ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpa1
        omega
      have hcop : Nat.Coprime (p ^ a) m' :=
        (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m').pow_left a
      have hm'_smooth : IsSmoothOver B m' := fun q hq hqm' =>
        hsmooth q hq (hm'eq ▸ dvd_mul_of_dvd_right hqm' (p ^ a))
      have hm'_val : ∀ q b : ℕ, q.Prime → q ^ b ∣ m' → b ≤ k := fun q b hq hqb =>
        hval q b hq (hm'eq ▸ dvd_mul_of_dvd_right hqb (p ^ a))
      have hm'_dvd : m' ∣ (fbProd B) ^ k := ih m' hm'_lt hm'_pos hm'_smooth hm'_val
      have hpa_dvd_prod : p ^ a ∣ (fbProd B) ^ k :=
        dvd_trans (Nat.pow_dvd_pow p ha_le)
          (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun q => q) hpB) k)
      rw [hm'eq]
      exact hcop.mul_dvd_of_dvd_of_dvd hpa_dvd_prod hm'_dvd

/-- **Theorem 4c (Exact Bernstein Cofactor Smoothness Characterization)**:
Let `B` be a set of primes, `x > 0`, `r ≡ fbProd B [MOD x]`, and suppose every prime power
`p^a ∣ x` satisfies `a ≤ 2^e` (for instance `e = 6` covers all odd `x < 3^64 ≈ 2^101`).
Then `x / gcd(r^(2^e), x) = 1` if and only if `x` is `B`-smooth. -/
theorem bernstein_cofactor_eq_one_iff (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (x r e : ℕ) (hx : 0 < x) (hrem : r ≡ fbProd B [MOD x])
    (hval : ∀ p a : ℕ, p.Prime → p ^ a ∣ x → a ≤ 2 ^ e) :
    x / Nat.gcd (r ^ (2 ^ e)) x = 1 ↔ IsSmoothOver B x := by
  set g := Nat.gcd (r ^ (2 ^ e)) x
  have hg_dvd : g ∣ x := Nat.gcd_dvd_right _ _
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hx
  constructor
  · intro hdiv
    have hgx : g = x := by
      have hm := Nat.mul_div_cancel' hg_dvd
      rw [hdiv, mul_one] at hm
      exact hm
    rw [← hgx]
    exact bernstein_gcd_smooth B hB x r e hrem
  · intro hsmooth
    have hx_dvd_prod : x ∣ (fbProd B) ^ (2 ^ e) :=
      dvd_fbProd_pow_of_smooth B x (2 ^ e) hx hsmooth hval
    have hmod_pow : r ^ (2 ^ e) ≡ (fbProd B) ^ (2 ^ e) [MOD x] := hrem.pow (2 ^ e)
    have hx_dvd_r : x ∣ r ^ (2 ^ e) := (Nat.ModEq.dvd_iff hmod_pow dvd_rfl).mpr hx_dvd_prod
    have hgx : g = x := Nat.dvd_antisymm hg_dvd (Nat.dvd_gcd hx_dvd_r dvd_rfl)
    rw [hgx, Nat.div_self hx]

/-- **Theorem 4d (Iterated-GCD Smooth-Part Extraction Invariant)**:
In the division-free iterated-GCD loop (`g := gcd(r, rem); rem := rem / g; g := gcd(g, rem)`),
every divisor stripped out is `B`-smooth (when `g` is `B`-smooth), and the loop preserves
the exact non-`B`-smooth cofactor: any prime `p ∉ B` divides `rem / g` iff `p` divides `rem`. -/
theorem iterated_gcd_step_preserves_nonsmooth (B : Finset ℕ) (rem g : ℕ)
    (hg_dvd : g ∣ rem) (hg_smooth : IsSmoothOver B g) :
    IsSmoothOver B g ∧
    ∀ p : ℕ, p.Prime → p ∉ B → (p ∣ rem / g ↔ p ∣ rem) := by
  refine ⟨hg_smooth, fun p hp hpB => ?_⟩
  have hmul : g * (rem / g) = rem := Nat.mul_div_cancel' hg_dvd
  constructor
  · intro h
    rw [← hmul]
    exact dvd_mul_of_dvd_right h g
  · intro h
    rw [← hmul] at h
    rcases hp.dvd_mul.mp h with hpg | hpq
    · exact absurd (hg_smooth p hp hpg) hpB
    · exact hpq

/-- Once the iterated-GCD loop terminates with `gcd(g, rem) = 1` where every `p ∈ B` dividing
the original `x` divided `g`, no prime `p ∈ B` divides `rem`: `rem` is completely coprime
to `fbProd B` (the exact `B`-rough cofactor of `x`). -/
theorem iterated_gcd_termination_coprime (B : Finset ℕ) (rem g : ℕ)
    (hcop : Nat.gcd g rem = 1) (hcov : ∀ p ∈ B, p.Prime → p ∣ rem → p ∣ g) :
    ∀ p ∈ B, p.Prime → ¬ (p ∣ rem) := by
  intro p hpB hp hprem
  have hpg : p ∣ g := hcov p hpB hp hprem
  have hpdvd1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpg hprem
  exact hp.not_dvd_one hpdvd1

/-! ### Section 5: 1-Large-Prime Combination & General `𝔽₂` Splitting (Theorem 5) -/

/-- **Theorem 5a (1-Large-Prime Partial Relation Combination)**:
Two partial relations `P₁² ≡ L · S₁ [ZMOD N]` and `P₂² ≡ L · S₂ [ZMOD N]` sharing the
same large prime `L` combine into `(P₁ · P₂)² ≡ L² · (S₁ · S₂) [ZMOD N]`, eliminating
`L` from the `𝔽₂` parity matrix. -/
theorem one_lp_combine (N L P₁ P₂ S₁ S₂ : ℤ)
    (h1 : P₁ ^ 2 ≡ L * S₁ [ZMOD N]) (h2 : P₂ ^ 2 ≡ L * S₂ [ZMOD N]) :
    (P₁ * P₂) ^ 2 ≡ L ^ 2 * (S₁ * S₂) [ZMOD N] := by
  have hmul : P₁ ^ 2 * P₂ ^ 2 ≡ (L * S₁) * (L * S₂) [ZMOD N] := h1.mul h2
  have hl : (P₁ * P₂) ^ 2 = P₁ ^ 2 * P₂ ^ 2 := by ring
  have hr : L ^ 2 * (S₁ * S₂) = (L * S₁) * (L * S₂) := by ring
  rw [hl, hr]
  exact hmul

/-- **Theorem 5b (General `𝔽₂` Even-Exponent Splitting Theorem)**:
If a combined congruence `X² ≡ (-1)^(2*e₀) * W² * ∏_{p ∈ B} p^(2*e_p) [ZMOD N]` has all
exponents even (an `𝔽₂` kernel vector), then setting `Y = W * ∏_{p ∈ B} p^(e_p)` gives
`X² ≡ Y² [ZMOD N]`, and whenever `N ∤ (X - Y)` and `N ∤ (X + Y)`, `gcd((X - Y).natAbs, N)`
is a non-trivial divisor of `N`. -/
theorem f2_even_exponents_splits (N : ℕ) (B : Finset ℕ) (X W : ℤ) (e₀ : ℕ) (e : ℕ → ℕ)
    (hrel : X ^ 2 ≡ (-1 : ℤ) ^ (2 * e₀) * W ^ 2 * ∏ p ∈ B, (p : ℤ) ^ (2 * e p) [ZMOD N])
    (hne1 : ¬ ((N : ℤ) ∣ X - W * ∏ p ∈ B, (p : ℤ) ^ (e p)))
    (hne2 : ¬ ((N : ℤ) ∣ X + W * ∏ p ∈ B, (p : ℤ) ^ (e p))) :
    1 < Nat.gcd (X - W * ∏ p ∈ B, (p : ℤ) ^ (e p)).natAbs N ∧
    Nat.gcd (X - W * ∏ p ∈ B, (p : ℤ) ^ (e p)).natAbs N < N ∧
    Nat.gcd (X - W * ∏ p ∈ B, (p : ℤ) ^ (e p)).natAbs N ∣ N := by
  set Y : ℤ := W * ∏ p ∈ B, (p : ℤ) ^ (e p)
  have hneg_one : (-1 : ℤ) ^ (2 * e₀) = 1 := by
    rw [pow_mul]
    norm_num
  have hprod_sq : ∏ p ∈ B, (p : ℤ) ^ (2 * e p) = (∏ p ∈ B, (p : ℤ) ^ (e p)) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [mul_comm, pow_mul]
  have hYsq : (-1 : ℤ) ^ (2 * e₀) * W ^ 2 * ∏ p ∈ B, (p : ℤ) ^ (2 * e p) = Y ^ 2 := by
    rw [hneg_one, one_mul, hprod_sq]
    dsimp [Y]
    ring
  rw [hYsq] at hrel
  have hdvd_diff : (N : ℤ) ∣ (X - Y) * (X + Y) := by
    have h := Int.modEq_iff_dvd.mp hrel.symm
    have hfac : X ^ 2 - Y ^ 2 = (X - Y) * (X + Y) := by ring
    rwa [hfac] at h
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp only [Nat.cast_zero, zero_dvd_iff, mul_eq_zero] at hdvd_diff hne1 hne2
    exact hdvd_diff.elim hne1 hne2
  set g := Nat.gcd (X - Y).natAbs N
  have hg_dvd : g ∣ N := Nat.gcd_dvd_right _ _
  have hg_lt : g < N := by
    by_contra hge
    have hge_le : g ≤ N := Nat.le_of_dvd hN_pos hg_dvd
    have hg_eq : g = N := by omega
    have hN_dvd_nat : N ∣ (X - Y).natAbs := hg_eq ▸ Nat.gcd_dvd_left _ _
    exact hne1 (Int.natCast_dvd.mpr hN_dvd_nat)
  have hg_gt1 : 1 < g := by
    by_contra hle1
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hN_pos
    have hg1 : g = 1 := by omega
    have hcop_nat : Nat.Coprime (X - Y).natAbs N := hg1
    have hN_dvd_nat : N ∣ (X - Y).natAbs * (X + Y).natAbs := by
      have := Int.natCast_dvd.mp hdvd_diff
      rwa [Int.natAbs_mul] at this
    have hN_dvd_sum : N ∣ (X + Y).natAbs := hcop_nat.symm.dvd_of_dvd_mul_left hN_dvd_nat
    exact hne2 (Int.natCast_dvd.mpr hN_dvd_sum)
  exact ⟨hg_gt1, hg_lt, hg_dvd⟩

end Mitm
end SipQff
