module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PermRootParity.Defs
public import PermRootParity.PadicValuation
public import PermRootParity.Recurrence

/-!
# Main Theorems on the Parity of `k`-th Roots of Permutations

This file proves:
- Conjecture 1.4 of L. M. Rivera (*"On the parity of $k$th roots of permutations"*,
  `arXiv:2611.38356v1`, stated there for even `k` and `2 ≤ c`), proved here for every positive
  integer `k` and `2 ≤ c`:
  `signedRootCount k c = 0 → c * (c - 1) ∣ k` (for odd `k`, `signedRootCount k c > 0` already
  holds by `signedRootCount_pos_of_odd`),
- exact equivalence `signedRootCount k c = 0 ↔ c * (c - 1) ∣ k` for
  `c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`,
- exact classifications of all zeros for `k = 2 ^ a` and `k = 2 ^ a * 3 ^ b`,
- conceptual `p`-adic non-sufficiency obstructions at `(k, c) = (56, 8)` (`p = 5`) and
  `(k, c) = (110, 11)` (`p = 2`).
-/

set_option autoImplicit false

@[expose] public section

namespace PermRootParity

/-! ### Conjecture 1.4 of Rivera -/

/-- Resolution of Conjecture 1.4 of L. M. Rivera (`arXiv:2611.38356v1`, stated for even `k` and
`c ≥ 2`), proved here for every positive integer `k` and every `c ≥ 2`: vanishing of
`signedRootCount k c` forces `c * (c - 1) ∣ k`. -/
theorem signedRootCount_eq_zero_dvd {k c : ℕ} (hk : 0 < k) (hc : 2 ≤ c)
    (hT : signedRootCount k c = 0) : c * (c - 1) ∣ k := by
  have hm_ne : c * (c - 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
  have hk_ne : k ≠ 0 := Nat.ne_of_gt hk
  rw [← Nat.factorization_le_iff_dvd hm_ne hk_ne]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have hv_le : padicValNat p k ≤ k.factorization p :=
      (hp.pow_dvd_iff_le_factorization hk_ne).mp pow_padicValNat_dvd
    by_contra hnotle
    have hlt : padicValNat p k < (c * (c - 1)).factorization p := by omega
    set q := p ^ (padicValNat p k + 1)
    have hq_dvd_prod : q ∣ c * (c - 1) :=
      dvd_trans (Nat.pow_dvd_pow p hlt) (Nat.ordProj_dvd (c * (c - 1)) p)
    by_cases hpc : p ∣ c
    · have hnp : ¬ p ∣ c - 1 := by
        intro hpc1
        have h1 : p ∣ 1 := by
          have hsub : p ∣ c - (c - 1) := Nat.dvd_sub hpc hpc1
          have hceq : c - (c - 1) = 1 := by omega
          rwa [hceq] at hsub
        exact hp.not_dvd_one h1
      have hcop : Nat.Coprime q (c - 1) := (hp.coprime_iff_not_dvd.mpr hnp).pow_left _
      have hqc : q ∣ c := hcop.dvd_of_dvd_mul_right hq_dvd_prod
      exact (padicValInt_signedRootCount_eq_of_dvd hk (by omega) hqc).1 hT
    · have hcop : Nat.Coprime q c := (hp.coprime_iff_not_dvd.mpr hpc).pow_left _
      have hqc1 : q ∣ c - 1 := hcop.dvd_of_dvd_mul_left hq_dvd_prod
      exact (padicValInt_signedRootCount_eq_of_dvd_sub_one hk hc hqc1).1 hT
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-! ### Exact equivalence for small `c` -/

/-- Exact divisibility equivalence `signedRootCount k c = 0 ↔ c * (c - 1) ∣ k` for every
`c ∈ {2, 3, 4, 5, 6, 7, 9, 10}` and every positive `k`. -/
theorem signedRootCount_eq_zero_iff_dvd_of_mem_small {k c : ℕ} (hk : 0 < k)
    (hc : c ∈ ({2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ)) :
    signedRootCount k c = 0 ↔ c * (c - 1) ∣ k := by
  have hc2 : 2 ≤ c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    omega
  exact ⟨signedRootCount_eq_zero_dvd hk hc2, signedRootCount_eq_zero_of_dvd_small hk hc⟩

/-! ### Exact classifications for `2`-smooth and `{2, 3}`-smooth exponents -/

/-- Exact classification of zeros for `k = 2 ^ a` (`a ≥ 1`): `signedRootCount (2 ^ a) c = 0`
holds for `c ≥ 2` if and only if `c = 2`. -/
theorem signedRootCount_two_pow_eq_zero_iff {a c : ℕ} (ha : 1 ≤ a) (hc : 2 ≤ c) :
    signedRootCount (2 ^ a) c = 0 ↔ c = 2 := by
  constructor
  · intro hT
    have hdvd : c * (c - 1) ∣ 2 ^ a := signedRootCount_eq_zero_dvd (by positivity) hc hT
    obtain ⟨i, -, hi⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (dvd_trans (dvd_mul_right c (c - 1)) hdvd)
    obtain ⟨j, -, hj⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (dvd_trans (dvd_mul_left (c - 1) c) hdvd)
    cases j with
    | zero =>
      simp only [pow_zero] at hj
      omega
    | succ j' =>
      cases i with
      | zero =>
        simp only [pow_zero] at hi
        omega
      | succ i' =>
        rw [pow_succ] at hi hj
        omega
  · rintro rfl
    exact signedRootCount_two (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))

private theorem eq_two_pow_mul_three_pow_of_dvd {a b n : ℕ} (hdvd : n ∣ 2 ^ a * 3 ^ b) :
    ∃ s t : ℕ, n = 2 ^ s * 3 ^ t := by
  rcases Nat.dvd_mul.mp hdvd with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd₁ with ⟨s, -, rfl⟩
  rcases (Nat.dvd_prime_pow Nat.prime_three).mp hd₂ with ⟨t, -, rfl⟩
  exact ⟨s, t, rfl⟩

private theorem two_pow_two_mul_mod_three (m : ℕ) : (2 ^ (2 * m)) % 3 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpow : 2 ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 := by
      rw [mul_add, mul_one, pow_add]
      rfl
    omega

private theorem three_pow_two_mul_mod_four (m : ℕ) : (3 ^ (2 * m)) % 4 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpow : 3 ^ (2 * (m + 1)) = 3 ^ (2 * m) * 9 := by
      rw [mul_add, mul_one, pow_add]
      rfl
    omega

/-- Elementary Størmer classification for `{2, 3}`: if `c ≥ 2` and `c * (c - 1)` divides
`2 ^ a * 3 ^ b`, then `c ∈ {2, 3, 4, 9}`. -/
theorem consecutive_two_three_smooth {a b c : ℕ} (hc : 2 ≤ c)
    (hdvd : c * (c - 1) ∣ 2 ^ a * 3 ^ b) :
    c ∈ ({2, 3, 4, 9} : Finset ℕ) := by
  obtain ⟨s₁, t₁, hc_eq⟩ :=
    eq_two_pow_mul_three_pow_of_dvd (dvd_trans (dvd_mul_right c (c - 1)) hdvd)
  obtain ⟨s₂, t₂, hc1_eq⟩ :=
    eq_two_pow_mul_three_pow_of_dvd (dvd_trans (dvd_mul_left (c - 1) c) hdvd)
  have hs_zero : s₁ = 0 ∨ s₂ = 0 := by
    by_cases hs₁ : s₁ = 0
    · exact Or.inl hs₁
    · by_cases hs₂ : s₂ = 0
      · exact Or.inr hs₂
      · exfalso
        rcases Nat.exists_eq_succ_of_ne_zero hs₁ with ⟨s₁', rfl⟩
        rcases Nat.exists_eq_succ_of_ne_zero hs₂ with ⟨s₂', rfl⟩
        have h1 : c = 2 * (2 ^ s₁' * 3 ^ t₁) := by rw [hc_eq, pow_succ]; ring
        have h2 : c - 1 = 2 * (2 ^ s₂' * 3 ^ t₂) := by rw [hc1_eq, pow_succ]; ring
        omega
  have ht_zero : t₁ = 0 ∨ t₂ = 0 := by
    by_cases ht₁ : t₁ = 0
    · exact Or.inl ht₁
    · by_cases ht₂ : t₂ = 0
      · exact Or.inr ht₂
      · exfalso
        rcases Nat.exists_eq_succ_of_ne_zero ht₁ with ⟨t₁', rfl⟩
        rcases Nat.exists_eq_succ_of_ne_zero ht₂ with ⟨t₂', rfl⟩
        have h1 : c = 3 * (2 ^ s₁ * 3 ^ t₁') := by rw [hc_eq, pow_succ]; ring
        have h2 : c - 1 = 3 * (2 ^ s₂ * 3 ^ t₂') := by rw [hc1_eq, pow_succ]; ring
        omega
  rcases hs_zero with rfl | rfl <;> rcases ht_zero with rfl | rfl
  · simp only [pow_zero, mul_one] at hc_eq
    omega
  · -- Case `c = 3 ^ t₁` and `c - 1 = 2 ^ s₂`.
    simp only [pow_zero, one_mul, mul_one] at hc_eq hc1_eq
    by_cases hs0 : s₂ = 0
    · subst hs0
      simp only [pow_zero] at hc1_eq
      cases t₁ with
      | zero =>
        simp only [pow_zero] at hc_eq
        omega
      | succ t₁' =>
        rw [pow_succ] at hc_eq
        omega
    · by_cases hs1 : s₂ = 1
      · subst hs1
        simp only [pow_one] at hc1_eq
        have : c = 3 := by omega
        subst this
        decide
      · have hs2 : 2 ≤ s₂ := by omega
        have h4dvd : 4 ∣ 2 ^ s₂ := by
          have hseq : s₂ = (s₂ - 2) + 2 := by omega
          rw [hseq, pow_add]
          exact dvd_mul_left 4 (2 ^ (s₂ - 2))
        have hmod : 3 ^ t₁ % 4 = 1 := by
          rcases h4dvd with ⟨q, hq⟩
          omega
        have ht_even : Even t₁ := by
          rcases Nat.even_or_odd t₁ with hev | ⟨m, rfl⟩
          · exact hev
          · exfalso
            have hodd : 3 ^ (2 * m + 1) = 3 ^ (2 * m) * 3 := pow_succ 3 (2 * m)
            have hm := three_pow_two_mul_mod_four m
            rw [hodd] at hmod
            omega
        rcases ht_even with ⟨m, rfl⟩
        have h2m : m + m = 2 * m := by omega
        rw [h2m] at hc_eq
        have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
        have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ s₂ := by
          have hsq : (3 ^ m - 1) * (3 ^ m + 1) + 1 = 3 ^ (2 * m) := by
            set y := 3 ^ m - 1
            have hy : 3 ^ m = y + 1 := (Nat.sub_add_cancel h3m_pos).symm
            have hpow : (3 ^ m) ^ 2 = 3 ^ (2 * m) := by rw [← pow_mul, mul_comm]
            rw [← hpow, hy]
            ring
          omega
        obtain ⟨u, -, hu⟩ :=
          (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ m + 1, hfac.symm⟩
        obtain ⟨v, -, hv⟩ :=
          (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ m - 1, by rw [mul_comm, hfac]⟩
        have huv : 2 ^ v = 2 ^ u + 2 := by omega
        by_cases hu0 : u = 0
        · subst hu0
          simp only [pow_zero] at huv
          cases v with
          | zero => simp only [pow_zero] at huv; omega
          | succ v' => rw [pow_succ] at huv; omega
        · by_cases hu1 : u = 1
          · subst hu1
            simp only [pow_one] at hu
            have h3m_eq : 3 ^ m = 3 := by omega
            have hc9 : c = 9 := by
              have hpow : 3 ^ (2 * m) = (3 ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
              rw [hc_eq, hpow, h3m_eq]
              rfl
            subst hc9
            decide
          · have hu2 : 2 ≤ u := by omega
            have hu_ge : 4 ≤ 2 ^ u := by
              calc
                4 = 2 ^ 2 := rfl
                _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu2
            have h4u : 4 ∣ 2 ^ u := by
              have hueq : u = (u - 2) + 2 := by omega
              rw [hueq, pow_add]
              exact dvd_mul_left 4 (2 ^ (u - 2))
            have hv2 : 2 ≤ v := by
              by_contra hvlt
              have hv_cases : v = 0 ∨ v = 1 := by omega
              rcases hv_cases with rfl | rfl
              · simp only [pow_zero] at huv; omega
              · simp only [pow_one] at huv; omega
            have h4v : 4 ∣ 2 ^ v := by
              have hveq : v = (v - 2) + 2 := by omega
              rw [hveq, pow_add]
              exact dvd_mul_left 4 (2 ^ (v - 2))
            rcases h4u with ⟨qu, hqu⟩
            rcases h4v with ⟨qv, hqv⟩
            omega
  · -- Case `c = 2 ^ s₁` and `c - 1 = 3 ^ t₂`.
    simp only [pow_zero, one_mul, mul_one] at hc_eq hc1_eq
    by_cases ht0 : t₂ = 0
    · subst ht0
      simp only [pow_zero] at hc1_eq
      have : c = 2 := by omega
      subst this
      decide
    · have h3dvd : 3 ∣ 3 ^ t₂ := by
        have hteq : t₂ = (t₂ - 1) + 1 := by omega
        rw [hteq, pow_succ]
        exact dvd_mul_left 3 (3 ^ (t₂ - 1))
      have hmod : 2 ^ s₁ % 3 = 1 := by
        rcases h3dvd with ⟨q, hq⟩
        omega
      have hs_even : Even s₁ := by
        rcases Nat.even_or_odd s₁ with hev | ⟨m, rfl⟩
        · exact hev
        · exfalso
          have hodd : 2 ^ (2 * m + 1) = 2 ^ (2 * m) * 2 := pow_succ 2 (2 * m)
          have hm := two_pow_two_mul_mod_three m
          rw [hodd] at hmod
          omega
      rcases hs_even with ⟨m, rfl⟩
      have h2m : m + m = 2 * m := by omega
      rw [h2m] at hc_eq
      have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have hfac : (2 ^ m - 1) * (2 ^ m + 1) = 3 ^ t₂ := by
        have hsq : (2 ^ m - 1) * (2 ^ m + 1) + 1 = 2 ^ (2 * m) := by
          set y := 2 ^ m - 1
          have hy : 2 ^ m = y + 1 := (Nat.sub_add_cancel h2m_pos).symm
          have hpow : (2 ^ m) ^ 2 = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm]
          rw [← hpow, hy]
          ring
        omega
      obtain ⟨u, -, hu⟩ :=
        (Nat.dvd_prime_pow Nat.prime_three).mp ⟨2 ^ m + 1, hfac.symm⟩
      obtain ⟨v, -, hv⟩ :=
        (Nat.dvd_prime_pow Nat.prime_three).mp ⟨2 ^ m - 1, by rw [mul_comm, hfac]⟩
      have huv : 3 ^ v = 3 ^ u + 2 := by omega
      cases u with
      | zero =>
        simp only [pow_zero] at hu
        have h2m_eq : 2 ^ m = 2 := by omega
        have hc4 : c = 4 := by
          have hpow : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
          rw [hc_eq, hpow, h2m_eq]
          rfl
        subst hc4
        decide
      | succ u' =>
        cases v with
        | zero =>
          simp only [pow_zero] at huv
          omega
        | succ v' =>
          rw [pow_succ, pow_succ] at huv
          omega
  · simp only [pow_zero, mul_one] at hc1_eq
    have : c = 2 := by omega
    subst this
    decide

private theorem le_of_two_pow_dvd_two_pow_mul_three_pow {e a b : ℕ}
    (hdvd : 2 ^ e ∣ 2 ^ a * 3 ^ b) : e ≤ a := by
  have hcop : Nat.Coprime (2 ^ e) (3 ^ b) :=
    ((by decide : Nat.Coprime 2 3).pow_left e).pow_right b
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right hdvd)

private theorem le_of_three_pow_dvd_two_pow_mul_three_pow {e a b : ℕ}
    (hdvd : 3 ^ e ∣ 2 ^ a * 3 ^ b) : e ≤ b := by
  have hcop : Nat.Coprime (3 ^ e) (2 ^ a) :=
    ((by decide : Nat.Coprime 3 2).pow_left e).pow_right a
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp (hcop.dvd_of_dvd_mul_left hdvd)

/-- Exact classification of zeros for `k = 2 ^ a * 3 ^ b` (`a ≥ 1`, `c ≥ 2`). -/
theorem signedRootCount_two_three_smooth_eq_zero_iff {a b c : ℕ} (ha : 1 ≤ a) (hc : 2 ≤ c) :
    signedRootCount (2 ^ a * 3 ^ b) c = 0 ↔
      c = 2 ∨ (c = 3 ∧ 1 ≤ b) ∨ (c = 4 ∧ 2 ≤ a ∧ 1 ≤ b) ∨ (c = 9 ∧ 3 ≤ a ∧ 2 ≤ b) := by
  have hk : 0 < 2 ^ a * 3 ^ b := by positivity
  constructor
  · intro hT
    have hdvd : c * (c - 1) ∣ 2 ^ a * 3 ^ b := signedRootCount_eq_zero_dvd hk hc hT
    have hmem : c ∈ ({2, 3, 4, 9} : Finset ℕ) := consecutive_two_three_smooth hc hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      exact le_of_three_pow_dvd_two_pow_mul_three_pow
        (dvd_trans (by decide : 3 ^ 1 ∣ 3 * (3 - 1)) hdvd)
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_⟩))
      · exact le_of_two_pow_dvd_two_pow_mul_three_pow
          (dvd_trans (by decide : 2 ^ 2 ∣ 4 * (4 - 1)) hdvd)
      · exact le_of_three_pow_dvd_two_pow_mul_three_pow
          (dvd_trans (by decide : 3 ^ 1 ∣ 4 * (4 - 1)) hdvd)
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_⟩))
      · exact le_of_two_pow_dvd_two_pow_mul_three_pow
          (dvd_trans (by decide : 2 ^ 3 ∣ 9 * (9 - 1)) hdvd)
      · exact le_of_three_pow_dvd_two_pow_mul_three_pow
          (dvd_trans (by decide : 3 ^ 2 ∣ 9 * (9 - 1)) hdvd)
  · rintro (rfl | ⟨rfl, hb⟩ | ⟨rfl, ha2, hb⟩ | ⟨rfl, ha3, hb2⟩)
    · have hdvd : 2 * (2 - 1) ∣ 2 ^ a * 3 ^ b := by
        simpa using mul_dvd_mul (Nat.pow_dvd_pow 2 ha) (one_dvd (3 ^ b))
      exact signedRootCount_eq_zero_of_dvd_small hk (by decide) hdvd
    · have hdvd : 3 * (3 - 1) ∣ 2 ^ a * 3 ^ b := by
        simpa using mul_dvd_mul (Nat.pow_dvd_pow 2 ha) (Nat.pow_dvd_pow 3 hb)
      exact signedRootCount_eq_zero_of_dvd_small hk (by decide) hdvd
    · have hdvd : 4 * (4 - 1) ∣ 2 ^ a * 3 ^ b := by
        simpa using mul_dvd_mul (Nat.pow_dvd_pow 2 ha2) (Nat.pow_dvd_pow 3 hb)
      exact signedRootCount_eq_zero_of_dvd_small hk (by decide) hdvd
    · have hdvd : 9 * (9 - 1) ∣ 2 ^ a * 3 ^ b := by
        simpa using mul_dvd_mul (Nat.pow_dvd_pow 2 ha3) (Nat.pow_dvd_pow 3 hb2)
      exact signedRootCount_eq_zero_of_dvd_small hk (by decide) hdvd

/-! ### Non-sufficiency obstructions at `c = 8` and `c = 11` -/

/-- Non-sufficiency obstruction at `c = 8`: although `8 * 7 = 56 ∣ 56`, the remainder-valuation
theorem at `p = 5` (`8 = 1 * 5 + 3`) shows `signedRootCount 56 8 ≠ 0` with `ν_5 = 0`. -/
theorem signedRootCount_56_8_ne_zero_and_val :
    signedRootCount 56 8 ≠ 0 ∧ padicValInt 5 (signedRootCount 56 8) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hv56 : padicValNat 5 56 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hT3 : signedRootCount 56 3 = -2 :=
    signedRootCount_three_of_not_dvd (by decide) (by decide) (by decide)
  have hT3_ne : signedRootCount 56 3 ≠ 0 := by rw [hT3]; decide
  have hvT3 : padicValInt 5 (signedRootCount 56 3) = 0 := by
    rw [hT3]
    unfold padicValInt
    exact padicValNat.eq_zero_of_not_dvd (by decide)
  have hv3f : padicValNat 5 (Nat.factorial 3) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by decide)
  have hv1 : padicValNat 5 1 = 0 := padicValNat_one_right 5
  have hr : 3 < 5 ^ (padicValNat 5 56 + 1) := by rw [hv56]; decide
  have hgap :
      (padicValInt 5 (signedRootCount 56 3) : ℤ) - (padicValNat 5 (Nat.factorial 3) : ℤ) <
        ((padicValNat 5 56 + 1 + padicValNat 5 1 : ℕ) : ℤ) := by
    rw [hvT3, hv3f, hv56, hv1]
    decide
  have hres :=
    padicValInt_signedRootCount_eq_of_rem (k := 56) (by decide) (p := 5) (R := 1) (r := 3)
      le_rfl hr hT3_ne hgap
  have hc8 : 1 * 5 ^ (padicValNat 5 56 + 1) + 3 = 8 := by rw [hv56]; decide
  have hv8f : padicValNat 5 (Nat.factorial 8) = 1 := by
    have hfac : Nat.factorial 8 = 5 * 8064 := by decide
    rw [hfac, padicValNat.mul (by decide) (by decide), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by decide)]
  have hfloor : pValFloor 5 (padicValNat 5 56) 1 = -1 := by
    rw [pValFloor, hv56, Nat.factorial_one, padicValNat_one_right]
    decide
  rw [hc8, hv8f, hfloor, hvT3, hv3f] at hres
  exact ⟨hres.1, by omega⟩

/-- Non-sufficiency obstruction at `c = 11`: although `11 * 10 = 110 ∣ 110`, the
remainder-valuation theorem at `p = 2` (`11 = 2 * 4 + 3`) shows `signedRootCount 110 11 ≠ 0`
with `ν_2 = 3`. -/
theorem signedRootCount_110_11_ne_zero_and_val :
    signedRootCount 110 11 ≠ 0 ∧ padicValInt 2 (signedRootCount 110 11) = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv110 : padicValNat 2 110 = 1 := by
    have h110 : (110 : ℕ) = 2 * 55 := by decide
    rw [h110, padicValNat.mul (by decide) (by decide), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by decide)]
  have hT3 : signedRootCount 110 3 = -2 :=
    signedRootCount_three_of_not_dvd (by decide) (by decide) (by decide)
  have hT3_ne : signedRootCount 110 3 ≠ 0 := by rw [hT3]; decide
  have hvT3 : padicValInt 2 (signedRootCount 110 3) = 1 := by
    rw [hT3]
    unfold padicValInt
    exact padicValNat_self
  have hv3f : padicValNat 2 (Nat.factorial 3) = 1 := by
    have h3f : Nat.factorial 3 = 2 * 3 := by decide
    rw [h3f, padicValNat.mul (by decide) (by decide), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by decide)]
  have hv2 : padicValNat 2 2 = 1 := padicValNat_self
  have hr : 3 < 2 ^ (padicValNat 2 110 + 1) := by rw [hv110]; decide
  have hgap :
      (padicValInt 2 (signedRootCount 110 3) : ℤ) - (padicValNat 2 (Nat.factorial 3) : ℤ) <
        ((padicValNat 2 110 + 1 + padicValNat 2 2 : ℕ) : ℤ) := by
    rw [hvT3, hv3f, hv110, hv2]
    decide
  have hres :=
    padicValInt_signedRootCount_eq_of_rem (k := 110) (by decide) (p := 2) (R := 2) (r := 3)
      (by decide) hr hT3_ne hgap
  have hc11 : 2 * 2 ^ (padicValNat 2 110 + 1) + 3 = 11 := by rw [hv110]; decide
  have hv11f : padicValNat 2 (Nat.factorial 11) = 8 := by
    have hfac : Nat.factorial 11 = 2 ^ 8 * 155925 := by decide
    rw [hfac, padicValNat.mul (by decide) (by decide), padicValNat.pow, padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by decide)]
  have hfloor : pValFloor 2 (padicValNat 2 110) 2 = -5 := by
    rw [pValFloor, hv110, Nat.factorial_two, padicValNat_self]
    decide
  rw [hc11, hv11f, hfloor, hvT3, hv3f] at hres
  exact ⟨hres.1, by omega⟩

end PermRootParity
