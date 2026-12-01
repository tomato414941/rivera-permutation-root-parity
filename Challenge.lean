module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Parity of `k`-th Roots of Permutations (Rivera Conjecture 1.4)

Let `signedRootCount k c` denote the signed number of solutions of `π ^ k = 1` in the symmetric
group `S_c` (realized as `Equiv.Perm (Fin c)`):

  `T_k(c) = ∑_{π ∈ S_c, π^k = 1} sgn(π)`.

In *On the parity of kth roots of permutations* (`arXiv:2611.38356v1`, November 2026), Luis Manuel
Rivera studied the vanishing of `T_k(c)` (equivalently, equality between the numbers of even and
odd `k`-th roots of the identity in `S_c`), proved that `T_k(c) = 0` implies `rad(c(c - 1)) ∣ k`
(Corollary 1.3), conjectured that `T_k(c) = 0` forces `c(c - 1) ∣ k` for even `k` and `c ≥ 2`
(Conjecture 1.4), and verified this conjecture for `c ≤ 40` (Proposition 1.5).

This challenge states five theorems in the `PermRootParity` namespace:
1. `signedRootCount_eq_zero_dvd`: Resolution of Rivera Conjecture 1.4 for every positive integer
   `k` and every `c ≥ 2`: `signedRootCount k c = 0 → c * (c - 1) ∣ k`.
2. `signedRootCount_pos_of_odd`: For every odd `k` and every `c`, `0 < signedRootCount k c`.
3. `signedRootCount_eq_zero_iff_dvd_of_mem_small`: Exact divisibility equivalence
   `signedRootCount k c = 0 ↔ c * (c - 1) ∣ k` for `c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`.
4. `signedRootCount_two_pow_eq_zero_iff`: Exact classification of zeros for `k = 2 ^ a` (`a ≥ 1`,
   `c ≥ 2`): `signedRootCount (2 ^ a) c = 0 ↔ c = 2`.
5. `signedRootCount_two_three_smooth_eq_zero_iff`: Exact classification of zeros for
   `k = 2 ^ a * 3 ^ b` (`a ≥ 1`, `c ≥ 2`).
-/

@[expose] public section

namespace PermRootParity

open scoped BigOperators

/-- Signed number of solutions of `π ^ k = 1` in the symmetric group on `Fin c`. -/
def signedRootCount (k c : ℕ) : ℤ :=
  ∑ π : Equiv.Perm (Fin c), if π ^ k = 1 then (Equiv.Perm.sign π : ℤ) else 0

/-- Resolution of Conjecture 1.4 of L. M. Rivera (`arXiv:2611.38356v1`, stated for even `k` and
`c ≥ 2`), proved here for every positive integer `k` and every `c ≥ 2`: vanishing of
`signedRootCount k c` forces `c * (c - 1) ∣ k`. -/
theorem signedRootCount_eq_zero_dvd {k c : ℕ} (hk : 0 < k) (hc : 2 ≤ c)
    (hT : signedRootCount k c = 0) : c * (c - 1) ∣ k := by
  sorry

/-- For every odd `k` and every `c`, every `k`-th root of the identity in `S_c` is even, so
`signedRootCount k c > 0`. -/
theorem signedRootCount_pos_of_odd {k : ℕ} (hk : Odd k) (c : ℕ) : 0 < signedRootCount k c := by
  sorry

/-- Exact divisibility equivalence `signedRootCount k c = 0 ↔ c * (c - 1) ∣ k` for every
`c ∈ {2, 3, 4, 5, 6, 7, 9, 10}` and every positive `k`. -/
theorem signedRootCount_eq_zero_iff_dvd_of_mem_small {k c : ℕ} (hk : 0 < k)
    (hc : c ∈ ({2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ)) :
    signedRootCount k c = 0 ↔ c * (c - 1) ∣ k := by
  sorry

/-- Exact classification of zeros for `k = 2 ^ a` (`a ≥ 1`): `signedRootCount (2 ^ a) c = 0`
holds for `c ≥ 2` if and only if `c = 2`. -/
theorem signedRootCount_two_pow_eq_zero_iff {a c : ℕ} (ha : 1 ≤ a) (hc : 2 ≤ c) :
    signedRootCount (2 ^ a) c = 0 ↔ c = 2 := by
  sorry

/-- Exact classification of zeros for `k = 2 ^ a * 3 ^ b` (`a ≥ 1`, `c ≥ 2`). -/
theorem signedRootCount_two_three_smooth_eq_zero_iff {a b c : ℕ} (ha : 1 ≤ a) (hc : 2 ≤ c) :
    signedRootCount (2 ^ a * 3 ^ b) c = 0 ↔
      c = 2 ∨ (c = 3 ∧ 1 ≤ b) ∨ (c = 4 ∧ 2 ≤ a ∧ 1 ≤ b) ∨ (c = 9 ∧ 3 ≤ a ∧ 2 ≤ b) := by
  sorry

end PermRootParity
