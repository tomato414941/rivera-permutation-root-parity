# Parity of k-th roots of permutations (Rivera Conjecture 1.4)

This repository contains a standalone Lean 4.35.0 formalization resolving Conjecture 1.4 of Luis Manuel Rivera, *On the parity of $k$th roots of permutations* ([arXiv:2611.38356v1](https://arxiv.org/abs/2611.38356v1), November 2026).

## Main statements

For natural numbers `k` and `c`, define `signedRootCount k c` as the signed number of solutions of `π ^ k = 1` in `Equiv.Perm (Fin c)`:

```text
T_k(c) = ∑_{π ∈ S_c, π^k = 1} sgn(π).
```

Vanishing `T_k(c) = 0` means that `S_c` contains equally many even and odd `k`-th roots of the identity. Rivera proved that `T_k(c) = 0` forces `rad(c(c - 1)) ∣ k` (Corollary 1.3), conjectured that `c(c - 1) ∣ k` holds for every even `k` and `c ≥ 2` (Conjecture 1.4), and verified the conjecture for `c ≤ 40` (Proposition 1.5).

The five compared theorems in `comparator.json` are:

1. `PermRootParity.signedRootCount_eq_zero_dvd`: for every positive integer `k` and every `c ≥ 2`, `signedRootCount k c = 0` implies `c * (c - 1) ∣ k`.
2. `PermRootParity.signedRootCount_pos_of_odd`: for every odd `k` and every `c`, `0 < signedRootCount k c`.
3. `PermRootParity.signedRootCount_eq_zero_iff_dvd_of_mem_small`: for every positive integer `k` and every `c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`, `signedRootCount k c = 0 ↔ c * (c - 1) ∣ k`.
4. `PermRootParity.signedRootCount_two_pow_eq_zero_iff`: for `a ≥ 1` and `c ≥ 2`, `signedRootCount (2 ^ a) c = 0 ↔ c = 2`.
5. `PermRootParity.signedRootCount_two_three_smooth_eq_zero_iff`: for `a ≥ 1` and `c ≥ 2`, `signedRootCount (2 ^ a * 3 ^ b) c = 0` holds if and only if `c = 2`, or `c = 3` and `1 ≤ b`, or `c = 4` and `2 ≤ a` and `1 ≤ b`, or `c = 9` and `3 ≤ a` and `2 ≤ b`.

## Repository layout

- `Challenge.lean`: minimal Mathlib-only statement module defining `signedRootCount` and stating the five compared theorems with `sorry`.
- `Solution.lean`: imports `PermRootParity` and supplies complete, sorry-free proofs using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `PermRootParity.lean`: root library module re-exporting all five proof modules.
- `PermRootParity/Defs.lean`: core definitions (`signedRootCount`, `signedRootEGF`, `signedRootLogPoly`, `IsPIntegral`, `pValFloor`), small values at `c ≤ 2`, odd-`k` positivity, and rational `p`-integrality arithmetic.
- `PermRootParity/Recurrence.lean`: cycle-removal recurrence on `Equiv.Perm (Fin (n + 1))`, explicit values at `c = 3`, formal ODE for `signedRootEGF`, complementary missing-divisor factorization `signedRootEGF k = (1 + X) * exp(missingDivLog k)`, unrepresentability sufficiency theorem, and sufficiency for `c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`.
- `PermRootParity/DworkArtinHasse.lean`: formal power series ODE uniqueness, `formalExp` algebra, Dwork's lemma for every prime `p` (including `p = 2`), `p`-integrality of the Artin-Hasse exponential `artinHasse p`, and exact `p`-adic valuations of `coeff n (E_p(X)^β)` for `β = ±1 / (u * p^(v + 1))` with `¬ p ∣ u`.
- `PermRootParity/PadicValuation.lean`: exponential formula `signedRootEGF k = formalExp (signedRootLogPoly k)`, three-regime Artin-Hasse factorization `signedRootEGF k = G_{p,k}(X) * H_{p,k}(X^{p^(v + 1)})`, Dwork `p`-integrality of `G_{p,k}`, exact valuation `pValFloor p v n` for `H_{p,k}`, and exact `p`-adic valuation theorems for `signedRootCount k c`.
- `PermRootParity/MainTheorems.lean`: proofs of `signedRootCount_eq_zero_dvd`, `signedRootCount_eq_zero_iff_dvd_of_mem_small`, `signedRootCount_two_pow_eq_zero_iff`, `consecutive_two_three_smooth`, `signedRootCount_two_three_smooth_eq_zero_iff`, and conceptual `p`-adic non-sufficiency obstructions at `(k, c) = (56, 8)` (`p = 5`) and `(110, 11)` (`p = 2`).
- `comparator.json`: Palomar Comparator configuration.
- `formalization.yaml`: structured provenance, scope, automation, and review metadata (`version: v0.4`).
- `PROOF.md`: self-contained mathematical proof note with Lean declaration cross-references.

## Proof overview

See [PROOF.md](PROOF.md) for a self-contained mathematical exposition of the full proof.

1. **Exponential generating function:** Partitioning solutions of `π ^ k = 1` in `S_{n+1}` by the cycle length of `n` yields a cycle-removal recurrence (`signedRootCount_succ`), a formal ODE (`derivative_signedRootEGF`), and the exponential formula `signedRootEGF k = exp(∑_{d ∣ k} ((-1)^(d-1) / d) X^d)` in `ℚ⟦X⟧`.
2. **Artin-Hasse factorization and Dwork's lemma:** Fix a prime `p` and write `v = ν_p(k)` and `q = p^(v + 1)`. Telescoping the logarithm over prime-to-`p` divisors `u` of `k / p^v` factors `signedRootEGF k = G_{p,k}(X) * H_{p,k}(X^q)` across three sign regimes (odd `p`, `p = 2` with even `k`, and `p = 2` with odd `k`). Dwork's lemma (`isPIntegral_of_dwork`) proves that `G_{p,k}` has `p`-integral coefficients, while binomial-series expansion shows that every coefficient `[X^n] H_{p,k}` is nonzero with exact `p`-adic valuation `-(n(v + 1) + ν_p(n!))`.
3. **Divisibility from exact valuations:** For `c = R q + r` (`R ≥ 1`, `0 ≤ r < q`) with `r = 0` or `r = 1`, the term `t = R` strictly dominates the convolution sum for `[X^c] signedRootEGF k`. Thus `q ∣ c` or `q ∣ c - 1` implies `T_k(c) ≠ 0` with an exact `p`-adic valuation (`padicValInt_signedRootCount_eq_of_dvd`, `padicValInt_signedRootCount_eq_of_dvd_sub_one`). Since `c` and `c - 1` are coprime, `T_k(c) = 0` forces `ν_p(c(c - 1)) ≤ ν_p(k)` for every prime `p`, hence `c(c - 1) ∣ k`.
4. **Complementary sufficiency and smooth classifications:** The identity `signedRootEGF k = (1 + X) * exp(missingDivLog k)` forces `T_k(c) = 0` whenever neither `c` nor `c - 1` is a sum of positive non-divisors of `k`. Combining this with `signedRootCount_eq_zero_dvd` settles the exact equivalence for `c ∈ {2, 3, 4, 5, 6, 7, 9, 10}` and classifies all zeros for `k = 2^a` and `k = 2^a * 3^b`.

## Prior art and provenance

This package was extracted from [tomato414941/truth-mines](https://github.com/tomato414941/truth-mines/tree/e6d7badb249dfd03f5292ee224945a5435c04f36/TruthMines/PermRootParity) (commit `e6d7badb249dfd03f5292ee224945a5435c04f36`) and ported to Lean 4.35.0 module syntax for Palomar Registry verification.

- Luis Manuel Rivera ([arXiv:2611.38356v1](https://arxiv.org/abs/2611.38356v1), 27 November 2026) proved `rad(c(c - 1)) ∣ k` whenever `T_k(c) = 0`, posed Conjecture 1.4, verified `c ≤ 40`, and classified `{2, 3}`-smooth zeros via Table 1.
- Ron M. Adin, Pál Hegedűs, and Yuval Roichman (*Journal of Algebra* 664, 2025, DOI `10.1016/j.jalgebra.2024.10.013`; *Algebraic Combinatorics* 9, 2026) studied signed root enumerators as virtual characters of `S_n` and classical Weyl groups.
- Hideki Ishihara, Hiroyuki Ochiai, Yugen Takegahara, and Tomoyuki Yoshida (*Annals of Combinatorics* 5, 2001, no. 2, 197-210, DOI `10.1007/PL00001300`) developed the Artin-Hasse and Dwork-lemma `p`-adic valuation analysis for the unsigned root count `r_k(n) = |{π ∈ S_n : π^k = 1}|`.
- An automated prior-work search across eight venues (arXiv, OpenAlex, Palomar, LeftToSolve, GitHub issues, repositories, code, and upstream PRs) on 2026-12-01 returned `arXiv:2611.38356v1` and Adin-Hegedűs-Roichman (2025), and found no prior proof of Conjecture 1.4.

## Building and verifying

Run the following commands to fetch Mathlib caches, build `Challenge` and `Solution`, and run Palomar Comparator:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json --paranoid
```
