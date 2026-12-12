# lean-sip-qff

This repository contains a Lean 4 and Mathlib formalization of the **Self-Initializing Primorial-Strand Quadratic-Form Factoring (SIP-QFF)** family, covering both the `O(N^(1/4))` **Atkin-Paired SIP-QFF** reduced-cycle method and its `L_N[1/2, 1]` subexponential **Meet-in-the-Middle (`MitM-SIP-QFF`)** extension.

Author: Tyme Bleyaert. Licensed under the [Apache License 2.0](LICENSE).

Proof drafting and Lean 4 implementation were developed with AI assistance. All 52 public declarations are machine-checked by Lean 4 with zero sorrys and standard axioms only.

## Formalized Results

### `SipQff/AtkinPaired.lean` (33 declarations)

- **Gray-Code CRT Root Stepping** (`gray_code_sqrt_step_sub`, `gray_code_sqrt_step_add`): Proves that flipping a single CRT basis sign updates a square root `s² ≡ D [ZMOD R²]` in `O(1)` additions without extra Tonelli-Shanks computations.
- **Step-0 Direct Reduction & Reduced-Cycle Invariant** (`sipInit_isReduced`, `sipStep_isReduced`, `sipRun_isReduced`, `sipState_Q_lt_two_sD`): For any non-square `D` and `R ≥ 2` with `R² < ⌊√D⌋`, the shifted start state `(P₀, R², Q₀)` is already Zagier/Lagrange-reduced at Step 0, and every subsequent step preserves `Pᵢ² + Qᵢ₋₁ Qᵢ = D`, `0 < Pᵢ ≤ ⌊√D⌋`, and half-width bounds `Qᵢ ≤ 2⌊√D⌋`.
- **Alternating Signed Congruence & `𝔽₂⁵` Combining** (`sipX_sq_modEq_D`, `sipX_sq_modEq_N`, `f2_5_relation_combine`, `f2_5_zero_mask_splits`): Proves `Xᵢ² ≡ (-1)^(i+1) R² Qᵢ [ZMOD D]` along the additive continued-fraction recurrence and shows how combining relations to a zero `𝔽₂⁵` exponent mask yields a congruence of squares modulo `N`.
- **2-Adic Disjoint Mod-8 Cofactor Partition** (`mod8_cofactor_partition_iff`, `two_adic_mod8_iff`, `card_sqfree_dvd_210_eq_sum_sqrt`): Characterizes `Q = d w²` (`d ∣ 210` squarefree) across the four disjoint odd residue classes modulo `8` (`{1, 105}`, `{3, 35}`, `{5, 21}`, `{7, 15}`) and proves its exact square-root counting identity.

### `SipQff/Mitm.lean` (19 declarations)

- **CRT Signed-Sum & Meet-in-the-Middle Split** (`mitm_crt_sq_modEq`, `mitm_split_congruence`): Proves that splitting `2^(k-1)` CRT square roots modulo `A = ∏ qⱼ` into left/right halves colliding within `|r| ≤ Δ` produces exact roots `(s_D + r)² ≡ D [ZMOD A]`.
- **Dual-Sign Congruence, QR Restriction & Sub-`√D` Compression** (`mitm_collision_exact_div`, `mitm_collision_modEq_N`, `mitm_prime_dvd_Q_isSquare`, `mitm_Q_abs_bound`, `mitm_Q_lt_sqrt_div`): Proves exact divisibility `Q = (P² - D)/A`, `P² ≡ A Q [ZMOD N]`, quadratic-residue restriction on prime divisors of `Q`, and strict cofactor compression `|Q| < ⌊√D⌋ / K`.
- **Bernstein Batch Smoothness & `𝔽₂` Splitting** (`bernstein_gcd_smooth`, `bernstein_prime_pow_dvd_gcd`, `bernstein_cofactor_eq_one_iff`, `iterated_gcd_step_preserves_nonsmooth`, `iterated_gcd_termination_coprime`, `one_lp_combine`, `f2_even_exponents_splits`): Proves exactness of repeated-squaring and iterated-GCD smooth-part extraction, 1-large-prime partial-relation combination, and general `𝔽₂` even-exponent splitting.

## Scope & Limitations

- All reduced-cycle invariants, Step-0 reduction, alternating congruences, mod-8 cofactor counting, MitM compression bounds, and Bernstein smoothness soundness theorems are proved unconditionally in Lean 4.
- The `O(N^(1/4))` (Atkin-Paired SIP-QFF) and `L_N[1/2, 1]` (MitM-SIP-QFF) runtime classes are standard heuristic smoothness estimates (not formally proved in Lean). On general CPUs above ~150 bits, production SIMD/bucket-sieved SIQS implementations remain faster in wall-clock time; MitM-SIP-QFF's practical niche is its `~18 KB` SRAM footprint.

## Verification

The library targets `leanprover/lean4:v4.37.0-rc2` with Mathlib `v4.37.0-rc2`. Every public declaration depends only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`, custom axioms, or `native_decide`.

## Building

```bash
lake exe cache get
lake build SipQff
```

## Benchmarks

Standalone benchmarks (no external dependencies) live in `bench/`:

- `bench/sip_qff_bench.rs`: Native Rust benchmark comparing Atkin-Paired SIP-QFF (Full-210 mod-8 disjoint) against racing SQUFOF on 64–100 bit semiprimes (`rustc -O bench/sip_qff_bench.rs -o sip_qff_bench && ./sip_qff_bench`).
- `bench/test_sip_qff.py`: Pure-stdlib Python reference implementation, reduced-cycle invariant checks, and benchmark (`python bench/test_sip_qff.py`).
- `bench/mitm_sip_bench.rs`: Native Rust benchmark comparing MitM-SIP-QFF (Bernstein remainder tree + 1LP) against SIQS on 100–160 bit semiprimes (`rustc -O bench/mitm_sip_bench.rs -o mitm_sip_bench && ./mitm_sip_bench`).
- `bench/test_mitm_sip.py`: Pure-stdlib Python MitM-SIP-QFF cofactor compression and smoothness-rate probe on 80–128 bit semiprimes (`python bench/test_mitm_sip.py`).

## License

Copyright (c) 2026 Tyme Bleyaert. Released under the [Apache License 2.0](LICENSE).
