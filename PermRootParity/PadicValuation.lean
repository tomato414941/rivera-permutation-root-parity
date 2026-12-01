module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import PermRootParity.Defs
public import PermRootParity.DworkArtinHasse
public import PermRootParity.Recurrence

/-!
# Artin–Hasse Factorization and Exact `p`-adic Valuations of `signedRootCount`

This file establishes:
- the exponential identity `signedRootEGF k = formalExp (signedRootLogPoly k)`,
- the `p`-adic Artin–Hasse factorization
  `signedRootEGF k = G_{p,k}(X) * H_{p,k}(X^{p^{v + 1}})`
  across all three sign regimes (`FactorizationMode`), where `G_{p,k} ∈ ℤ_(p)⟦X⟧` by Dwork's
  Lemma and every coefficient of `H_{p,k}` has exact `p`-adic valuation `pValFloor p v n`,
- `p`-integrality of the first `p^{v + 1}` coefficients of `signedRootEGF k`,
- the exact `p`-adic valuation theorems for `signedRootCount k c` whenever `c` is congruent
  modulo `p^{v + 1}` to a remainder `r` satisfying the gap bound, and in particular whenever
  `p^{v + 1} ∣ c` or `p^{v + 1} ∣ c - 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace PermRootParity

open scoped BigOperators
open PowerSeries

/-! ### Exponential identity for `signedRootEGF` -/

/-- Formal exponential formula `signedRootEGF k = exp(signedRootLogPoly k)` for positive `k`. -/
theorem signedRootEGF_eq_formalExp {k : ℕ} (hk : 0 < k) :
    signedRootEGF k = formalExp (signedRootLogPoly k) :=
  powerSeries_eq_of_derivative_eq_mul
    (constantCoeff_signedRootEGF k)
    (constantCoeff_formalExp (constantCoeff_signedRootLogPoly k))
    (derivative_signedRootEGF hk)
    (derivative_formalExp (constantCoeff_signedRootLogPoly k))

/-! ### Three-regime domain model for the Artin–Hasse factorization -/

/-- The three sign regimes governing the Artin–Hasse decomposition of `signedRootLogPoly k` at
a prime `p`. -/
inductive FactorizationMode
  | oddPrime
  | evenPrimeEvenK
  | evenPrimeOddK

/-- Selects the sign regime of `(p, k)` for the Artin–Hasse factorization. -/
def factorizationMode (p k : ℕ) : FactorizationMode :=
  if p ≠ 2 then .oddPrime
  else if Even k then .evenPrimeEvenK
  else .evenPrimeOddK

/-- Sign coefficient `ε ∈ {1, -1}` in the Artin–Hasse tail term for prime-to-`p` divisor `u`. -/
def tailSign (mode : FactorizationMode) (u : ℕ) : ℤ :=
  match mode with
  | .oddPrime => (-1 : ℤ) ^ u
  | .evenPrimeEvenK => 1
  | .evenPrimeOddK => -1

theorem tailSign_eq_one_or_neg_one (mode : FactorizationMode) (u : ℕ) :
    tailSign mode u = 1 ∨ tailSign mode u = -1 := by
  cases mode with
  | oddPrime =>
    rcases Nat.even_or_odd u with hu | hu
    · exact Or.inl (Even.neg_one_pow hu)
    · exact Or.inr (Odd.neg_one_pow hu)
  | evenPrimeEvenK => exact Or.inl rfl
  | evenPrimeOddK => exact Or.inr rfl

/-- Prime-to-`p` summand of the `p`-integral base logarithm `log G_{p,k}(X)`. -/
noncomputable def baseLogTerm (mode : FactorizationMode) (p u : ℕ) : PowerSeries ℚ :=
  if hu0 : u = 0 then 0
  else
    match mode with
    | .oddPrime =>
        (((-1 : ℚ) ^ (u - 1)) / (u : ℚ)) • PowerSeries.expand u hu0 (artinHasseLog p)
    | .evenPrimeEvenK =>
        ((2 : ℚ) / (u : ℚ)) • (PowerSeries.X : PowerSeries ℚ) ^ u -
          ((1 : ℚ) / (u : ℚ)) • PowerSeries.expand u hu0 (artinHasseLog 2)
    | .evenPrimeOddK =>
        ((1 : ℚ) / (u : ℚ)) • PowerSeries.expand u hu0 (artinHasseLog 2)

/-- Prime-to-`p` summand of the tail logarithm `log H_{p,k}(X)`. -/
noncomputable def tailLogTerm (mode : FactorizationMode) (p v u : ℕ) : PowerSeries ℚ :=
  if hu0 : u = 0 then 0
  else
    ((tailSign mode u : ℚ) / ((u : ℚ) * (p : ℚ) ^ (v + 1))) •
      PowerSeries.expand u hu0 (artinHasseLog p)

/-- Dwork remainder `p • baseLogTerm - expand p (baseLogTerm)` for a single divisor `u`. -/
noncomputable def baseDworkRemainder (mode : FactorizationMode) (p u : ℕ) : PowerSeries ℚ :=
  match mode with
  | .oddPrime =>
      ((((-1 : ℚ) ^ (u - 1)) / (u : ℚ)) * (p : ℚ)) • (PowerSeries.X : PowerSeries ℚ) ^ u
  | .evenPrimeEvenK =>
      (((1 : ℚ) / (u : ℚ)) * (2 : ℚ)) • (PowerSeries.X : PowerSeries ℚ) ^ u +
        (((-1 : ℚ) / (u : ℚ)) * (2 : ℚ)) • (PowerSeries.X : PowerSeries ℚ) ^ (2 * u)
  | .evenPrimeOddK =>
      (((1 : ℚ) / (u : ℚ)) * (2 : ℚ)) • (PowerSeries.X : PowerSeries ℚ) ^ u

/-- The `p`-integral base factor `G_{p,k}(X)` in the Artin–Hasse factorization of
`signedRootEGF k`. -/
noncomputable def artinHasseBaseFactor (p k : ℕ) : PowerSeries ℚ :=
  let v := padicValNat p k
  let m := k / p ^ v
  formalExp (∑ u ∈ m.divisors, baseLogTerm (factorizationMode p k) p u)

/-- The singular tail factor `H_{p,k}(X)` in the Artin–Hasse factorization of
`signedRootEGF k`. -/
noncomputable def artinHasseTailFactor (p k : ℕ) : PowerSeries ℚ :=
  let v := padicValNat p k
  let m := k / p ^ v
  formalExp (∑ u ∈ m.divisors, tailLogTerm (factorizationMode p k) p v u)

/-! ### Elementary `PowerSeries.expand` and ultrametric helpers -/

private theorem expand_one_eq (f : PowerSeries ℚ) :
    PowerSeries.expand 1 one_ne_zero f = f := by
  ext n
  simp

private theorem expand_X_pow {d u : ℕ} (hd : d ≠ 0) :
    PowerSeries.expand d hd ((PowerSeries.X : PowerSeries ℚ) ^ u) =
      (PowerSeries.X : PowerSeries ℚ) ^ (d * u) := by
  ext n
  rw [PowerSeries.coeff_expand, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  by_cases h : n = d * u
  · subst h
    rw [ite_eq_left (dvd_mul_right d u), Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hd),
      ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h]
    split_ifs with hdvd hdiv
    · exfalso
      apply h
      rw [← hdiv, Nat.mul_div_cancel' hdvd]
    · rfl
    · rfl

private theorem expand_comm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (f : PowerSeries ℚ) :
    PowerSeries.expand a ha (PowerSeries.expand b hb f) =
      PowerSeries.expand b hb (PowerSeries.expand a ha f) := by
  ext n
  simp only [PowerSeries.coeff_expand]
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
  by_cases hab : a * b ∣ n
  · rcases hab with ⟨q, rfl⟩
    have ha_dvd : a ∣ a * b * q := ⟨b * q, by ring⟩
    have hb_dvd : b ∣ a * b * q := ⟨a * q, by ring⟩
    have hda : a * b * q / a = b * q := by
      have : a * b * q = a * (b * q) := by ring
      rw [this, Nat.mul_div_cancel_left _ ha_pos]
    have hdb : a * b * q / b = a * q := by
      have : a * b * q = b * (a * q) := by ring
      rw [this, Nat.mul_div_cancel_left _ hb_pos]
    rw [ite_eq_left ha_dvd, ite_eq_left hb_dvd, hda, hdb,
      ite_eq_left (dvd_mul_right b q), ite_eq_left (dvd_mul_right a q),
      Nat.mul_div_cancel_left q hb_pos, Nat.mul_div_cancel_left q ha_pos]
  · have hnotL : ¬ (a ∣ n ∧ b ∣ n / a) := by
      rintro ⟨ha_dvd, hb_dvd⟩
      apply hab
      rcases hb_dvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      calc
        n = a * (n / a) := (Nat.mul_div_cancel' ha_dvd).symm
        _ = a * (b * q) := by rw [hq]
        _ = a * b * q := by ring
    have hnotR : ¬ (b ∣ n ∧ a ∣ n / b) := by
      rintro ⟨hb_dvd, ha_dvd⟩
      apply hab
      rcases ha_dvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      calc
        n = b * (n / b) := (Nat.mul_div_cancel' hb_dvd).symm
        _ = b * (a * q) := by rw [hq]
        _ = a * b * q := by ring
    have hL :
        (if a ∣ n then if b ∣ n / a then PowerSeries.coeff (n / a / b) f else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hnotL
      · rfl
      · rfl
    have hR :
        (if b ∣ n then if a ∣ n / b then PowerSeries.coeff (n / b / a) f else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hnotR
      · rfl
      · rfl
    rw [hL, hR]

open Classical in
private theorem coeff_expand_artinHasseLog {p u : ℕ} (hp : p.Prime) (hu0 : u ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.expand u hu0 (artinHasseLog p)) =
      if ∃ j : ℕ, n = u * p ^ j then (u : ℚ) / (n : ℚ) else 0 := by
  rw [PowerSeries.coeff_expand]
  simp only [artinHasseLog, PowerSeries.coeff_mk]
  by_cases h : ∃ j : ℕ, n = u * p ^ j
  · rcases h with ⟨j, rfl⟩
    have hdvd : u ∣ u * p ^ j := dvd_mul_right u (p ^ j)
    have hdiv : u * p ^ j / u = p ^ j := Nat.mul_div_cancel_left (p ^ j) (Nat.pos_of_ne_zero hu0)
    rw [ite_eq_left hdvd, hdiv, ite_eq_left ⟨j, rfl⟩, ite_eq_left ⟨j, rfl⟩]
    have hu_q : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
    have hpj_q : ((p ^ j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero j hp.ne_zero)
    rw [Nat.cast_mul]
    field_simp [hu_q, hpj_q]
  · rw [ite_eq_right h]
    split_ifs with hdvd hpow
    · exfalso
      rcases hpow with ⟨j, hj⟩
      exact h ⟨j, by rw [← hj, Nat.mul_div_cancel' hdvd]⟩
    · rfl
    · rfl

open Classical in
private theorem coeff_expand_pow_expand_artinHasseLog {p v u : ℕ} (hp : p.Prime)
    (hu0 : u ≠ 0) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.expand (p ^ (v + 1)) (pow_ne_zero (v + 1) hp.ne_zero)
          (PowerSeries.expand u hu0 (artinHasseLog p))) =
      if ∃ j : ℕ, n = u * p ^ (v + 1 + j) then ((u : ℚ) * (p : ℚ) ^ (v + 1)) / (n : ℚ) else 0 := by
  rw [PowerSeries.coeff_expand, coeff_expand_artinHasseLog hp hu0]
  by_cases h : ∃ j : ℕ, n = u * p ^ (v + 1 + j)
  · rcases h with ⟨j, rfl⟩
    have hrew : u * p ^ (v + 1 + j) = p ^ (v + 1) * (u * p ^ j) := by
      rw [pow_add]
      ring
    have hdvd : p ^ (v + 1) ∣ u * p ^ (v + 1 + j) := ⟨u * p ^ j, hrew⟩
    have hdiv : u * p ^ (v + 1 + j) / p ^ (v + 1) = u * p ^ j := by
      rw [hrew, Nat.mul_div_cancel_left _ (pow_pos hp.pos (v + 1))]
    rw [ite_eq_left hdvd, hdiv, ite_eq_left ⟨j, rfl⟩, ite_eq_left ⟨j, rfl⟩]
    have hu_q : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
    have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    field_simp [hu_q, hp_q]
    rw [pow_add, pow_succ]
    ring
  · rw [ite_eq_right h]
    split_ifs with hdvd hpow
    · exfalso
      rcases hpow with ⟨j, hj⟩
      apply h
      refine ⟨j, ?_⟩
      calc
        n = p ^ (v + 1) * (n / p ^ (v + 1)) := (Nat.mul_div_cancel' hdvd).symm
        _ = p ^ (v + 1) * (u * p ^ j) := by rw [hj]
        _ = u * p ^ (v + 1 + j) := by rw [pow_add]; ring
    · rfl
    · rfl

private theorem padicValRat_sum_ge_of_forall {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (b : ℤ)
    (hf : ∀ i ∈ s, f i = 0 ∨ b ≤ padicValRat p (f i)) :
    (∑ i ∈ s, f i) = 0 ∨ b ≤ padicValRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rcases hfa with hfa0 | hfa_le
    · simpa [hfa0] using hfs
    · rcases hfs with hfs0 | hfs_le
      · simpa [hfs0] using Or.inr hfa_le
      · by_cases hsum0 : f a + ∑ i ∈ s, f i = 0
        · exact Or.inl hsum0
        · refine Or.inr ?_
          exact le_trans (le_min hfa_le hfs_le)
            (padicValRat.min_le_padicValRat_add hsum0)

private theorem coeff_mul_expand {G H : PowerSeries ℚ} {q : ℕ} (hq0 : q ≠ 0)
    {R r : ℕ} (hr : r < q) :
    PowerSeries.coeff (R * q + r) (G * PowerSeries.expand q hq0 H) =
      ∑ t ∈ Finset.range (R + 1),
        PowerSeries.coeff ((R - t) * q + r) G * PowerSeries.coeff t H := by
  rw [PowerSeries.coeff_mul]
  have hfilt :
      ∑ ij ∈ Finset.antidiagonal (R * q + r),
        PowerSeries.coeff ij.1 G * PowerSeries.coeff ij.2 (PowerSeries.expand q hq0 H) =
      ∑ ij ∈ (Finset.antidiagonal (R * q + r)).filter (fun ij => q ∣ ij.2),
        PowerSeries.coeff ij.1 G * PowerSeries.coeff ij.2 (PowerSeries.expand q hq0 H) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ij hij hnot
    have hndvd : ¬ q ∣ ij.2 := fun hd => hnot (Finset.mem_filter.mpr ⟨hij, hd⟩)
    rw [PowerSeries.coeff_expand, ite_eq_right hndvd, mul_zero]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun t _ => ((R - t) * q + r, t * q)) ?_ ?_ ?_ ?_
  · intro t ht
    have htR : t ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [Finset.mem_filter, Finset.mem_antidiagonal]
    refine ⟨?_, dvd_mul_left q t⟩
    have hmul : (R - t) * q + t * q = R * q := by
      rw [← add_mul, Nat.sub_add_cancel htR]
    omega
  · intro t₁ _ t₂ _ heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h2
    exact mul_right_cancel₀ hq0 h2
  · intro ij hij
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
    rcases hij with ⟨hsum, ⟨t, ht⟩⟩
    have ht_le : t ≤ R := by
      by_contra hgt
      have hge : (R + 1) * q ≤ t * q := Nat.mul_le_mul_right q (by omega)
      have hij2 : ij.2 = t * q := by rw [ht, mul_comm]
      nlinarith
    refine ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
    apply Prod.ext
    · dsimp only
      have hmul : (R - t) * q + t * q = R * q := by
        rw [← add_mul, Nat.sub_add_cancel ht_le]
      have hij2 : ij.2 = t * q := by rw [ht, mul_comm]
      omega
    · dsimp only
      rw [ht, mul_comm]
  · intro t _
    dsimp only
    rw [PowerSeries.coeff_expand, ite_eq_left (dvd_mul_left q t),
      Nat.mul_div_cancel t (Nat.pos_of_ne_zero hq0)]

/-! ### Telescoping identity and Artin–Hasse factorization -/

private theorem not_dvd_div_pow_padicValNat {k p : ℕ} (hk : 0 < k) [Fact p.Prime] :
    ¬ p ∣ k / p ^ padicValNat p k := by
  intro hdvd
  have hpow : p ^ padicValNat p k ∣ k := pow_padicValNat_dvd
  have hnext : p ^ (padicValNat p k + 1) ∣ k := by
    rw [pow_succ]
    calc
      p ^ padicValNat p k * p ∣ p ^ padicValNat p k * (k / p ^ padicValNat p k) :=
        mul_dvd_mul_left _ hdvd
      _ = k := Nat.mul_div_cancel' hpow
  have hle : padicValNat p k + 1 ≤ padicValNat p k :=
    (padicValNat_dvd_iff_le (Nat.ne_of_gt hk)).mp hnext
  omega

private theorem div_pow_padicValNat_pos {k p : ℕ} (hk : 0 < k) [Fact p.Prime] :
    0 < k / p ^ padicValNat p k := by
  have hpow : p ^ padicValNat p k ∣ k := pow_padicValNat_dvd
  have hmul : p ^ padicValNat p k * (k / p ^ padicValNat p k) = k := Nat.mul_div_cancel' hpow
  rcases Nat.eq_zero_or_pos (k / p ^ padicValNat p k) with hzero | hpos
  · rw [hzero, mul_zero] at hmul
    omega
  · exact hpos

private theorem signedRootLogPoly_eq_double_sum {k p : ℕ} (hk : 0 < k) [Fact p.Prime] :
    signedRootLogPoly k =
      ∑ u ∈ (k / p ^ padicValNat p k).divisors, ∑ j ∈ Finset.range (padicValNat p k + 1),
        (((-1 : ℚ) ^ (u * p ^ j - 1)) / ((u * p ^ j : ℕ) : ℚ)) •
          (PowerSeries.X : PowerSeries ℚ) ^ (u * p ^ j) := by
  have hp : p.Prime := Fact.out
  set v := padicValNat p k
  set m := k / p ^ v
  have hm_pos : 0 < m := div_pow_padicValNat_pos hk
  have hm_not_dvd : ¬ p ∣ m := not_dvd_div_pow_padicValNat hk
  have hkm : p ^ v * m = k := Nat.mul_div_cancel' pow_padicValNat_dvd
  unfold signedRootLogPoly
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun uj _ => uj.1 * p ^ uj.2) ?_ ?_ ?_ ?_
  · intro uj huj
    rcases uj with ⟨u, j⟩
    rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_range] at huj
    rcases huj with ⟨⟨hum, _⟩, hjv⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, Nat.ne_of_gt hk⟩
    have hjp : p ^ j ∣ p ^ v := Nat.pow_dvd_pow p (Nat.lt_succ_iff.mp hjv)
    calc
      u * p ^ j ∣ m * p ^ v := mul_dvd_mul hum hjp
      _ = p ^ v * m := mul_comm m (p ^ v)
      _ = k := hkm
  · intro uj₁ huj₁ uj₂ huj₂ heq
    rcases uj₁ with ⟨u₁, j₁⟩
    rcases uj₂ with ⟨u₂, j₂⟩
    dsimp only at heq
    rw [Finset.mem_product, Nat.mem_divisors] at huj₁ huj₂
    have hu₁_ne : u₁ ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos huj₁.1.1 hm_pos)
    have hu₂_ne : u₂ ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos huj₂.1.1 hm_pos)
    have hu₁_ndvd : ¬ p ∣ u₁ := fun h => hm_not_dvd (dvd_trans h huj₁.1.1)
    have hu₂_ndvd : ¬ p ∣ u₂ := fun h => hm_not_dvd (dvd_trans h huj₂.1.1)
    have hv₁ : padicValNat p (u₁ * p ^ j₁) = j₁ := by
      rw [padicValNat.mul hu₁_ne (pow_ne_zero j₁ hp.ne_zero),
        padicValNat.eq_zero_of_not_dvd hu₁_ndvd, zero_add, padicValNat.pow p j₁,
        padicValNat_self, mul_one]
    have hv₂ : padicValNat p (u₂ * p ^ j₂) = j₂ := by
      rw [padicValNat.mul hu₂_ne (pow_ne_zero j₂ hp.ne_zero),
        padicValNat.eq_zero_of_not_dvd hu₂_ndvd, zero_add, padicValNat.pow p j₂,
        padicValNat_self, mul_one]
    have hj_eq : j₁ = j₂ := by rw [← hv₁, ← hv₂, heq]
    subst hj_eq
    have hu_eq : u₁ = u₂ := mul_right_cancel₀ (pow_ne_zero j₁ hp.ne_zero) heq
    exact Prod.ext hu_eq rfl
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hk
    have hd_ne : d ≠ 0 := Nat.ne_of_gt hd_pos
    let j := padicValNat p d
    let u := d / p ^ j
    have hj_dvd : p ^ j ∣ d := pow_padicValNat_dvd
    have huj_eq : u * p ^ j = d := Nat.div_mul_cancel hj_dvd
    have hj_le : j ≤ v :=
      (padicValNat_dvd_iff_le (Nat.ne_of_gt hk)).mp (dvd_trans hj_dvd hd.1)
    have hu_ndvd : ¬ p ∣ u := not_dvd_div_pow_padicValNat hd_pos
    have hcop : Nat.Coprime (p ^ v) u :=
      ((hp.coprime_iff_not_dvd.mpr hu_ndvd).pow_left v)
    have hu_dvd_k : u ∣ p ^ v * m := by
      rw [hkm]
      exact dvd_trans ⟨p ^ j, huj_eq.symm⟩ hd.1
    have hu_dvd_m : u ∣ m := hcop.symm.dvd_of_dvd_mul_left hu_dvd_k
    refine ⟨(u, j), ?_, huj_eq⟩
    rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_range]
    exact ⟨⟨hu_dvd_m, Nat.ne_of_gt hm_pos⟩, Nat.lt_succ_of_le hj_le⟩
  · intro _ _
    rfl

private theorem neg_one_pow_pred_mul_odd {u w : ℕ} (hu : 1 ≤ u) (hw : Odd w) :
    (-1 : ℚ) ^ (u * w - 1) = (-1 : ℚ) ^ (u - 1) := by
  have hw1 : 1 ≤ w := by
    rcases hw with ⟨t, rfl⟩
    omega
  have huw1 : 1 ≤ u * w := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  rcases Nat.even_or_odd u with hu_ev | hu_odd
  · have huw_ev : Even (u * w) := hu_ev.mul_right w
    have h1 : Odd (u - 1) := by
      rcases hu_ev with ⟨t, rfl⟩
      exact ⟨t - 1, by omega⟩
    have h2 : Odd (u * w - 1) := by
      rcases huw_ev with ⟨t, ht⟩
      exact ⟨t - 1, by omega⟩
    rw [Odd.neg_one_pow h1, Odd.neg_one_pow h2]
  · have huw_odd : Odd (u * w) := hu_odd.mul hw
    have h1 : Even (u - 1) := by
      rcases hu_odd with ⟨t, rfl⟩
      exact ⟨t, by omega⟩
    have h2 : Even (u * w - 1) := by
      rcases huw_odd with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    rw [Even.neg_one_pow h1, Even.neg_one_pow h2]

open Classical in
private theorem telescoping_term_eq {k p u : ℕ} [Fact p.Prime] (hu : ¬ p ∣ u) :
    ∑ j ∈ Finset.range (padicValNat p k + 1),
      (((-1 : ℚ) ^ (u * p ^ j - 1)) / ((u * p ^ j : ℕ) : ℚ)) •
        (PowerSeries.X : PowerSeries ℚ) ^ (u * p ^ j) =
      baseLogTerm (factorizationMode p k) p u +
        PowerSeries.expand (p ^ (padicValNat p k + 1))
          (pow_ne_zero (padicValNat p k + 1) (Fact.out : p.Prime).ne_zero)
          (tailLogTerm (factorizationMode p k) p (padicValNat p k) u) := by
  have hp : p.Prime := Fact.out
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero p)
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
  have hu_q : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set v := padicValNat p k
  set mode := factorizationMode p k
  have hq0 : p ^ (v + 1) ≠ 0 := pow_ne_zero (v + 1) hp.ne_zero
  ext n
  rw [map_sum, map_add]
  simp only [map_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
  have htail_coeff :
      PowerSeries.coeff n (PowerSeries.expand (p ^ (v + 1)) hq0 (tailLogTerm mode p v u)) =
        if ∃ j : ℕ, n = u * p ^ (v + 1 + j) then (tailSign mode u : ℚ) / (n : ℚ) else 0 := by
    simp only [tailLogTerm, dite_eq_right hu0, map_smul, smul_eq_mul,
      coeff_expand_pow_expand_artinHasseLog hp hu0]
    split_ifs with h
    · field_simp [hu_q, hp_q]
    · simp
  rw [htail_coeff]
  by_cases hpow : ∃ r : ℕ, n = u * p ^ r
  · rcases hpow with ⟨r, rfl⟩
    have hnr_q : ((u * p ^ r : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero hu0 (pow_ne_zero r hp.ne_zero))
    have hinj : ∀ a b : ℕ, u * p ^ a = u * p ^ b → a = b := fun a b hab =>
      Nat.pow_right_injective hp.two_le (mul_left_cancel₀ hu0 hab)
    have hlhs :
        ∑ j ∈ Finset.range (v + 1),
          ((-1 : ℚ) ^ (u * p ^ j - 1) / ((u * p ^ j : ℕ) : ℚ)) *
            (if u * p ^ r = u * p ^ j then (1 : ℚ) else 0) =
        if r < v + 1 then (-1 : ℚ) ^ (u * p ^ r - 1) / ((u * p ^ r : ℕ) : ℚ) else 0 := by
      split_ifs with hr
      · rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hjr
          have hne : u * p ^ r ≠ u * p ^ j := fun h => hjr (hinj r j h).symm
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hr) hnot
      · apply Finset.sum_eq_zero
        intro j hj
        have hne : u * p ^ r ≠ u * p ^ j := by
          intro h
          have hreq := hinj r j h
          have hjlt := Finset.mem_range.mp hj
          omega
        simp [hne]
    rw [hlhs]
    have htail_iff : (∃ j : ℕ, u * p ^ r = u * p ^ (v + 1 + j)) ↔ v + 1 ≤ r := by
      constructor
      · rintro ⟨j, hj⟩
        have := hinj r (v + 1 + j) hj
        omega
      · intro hge
        exact ⟨r - (v + 1), by rw [Nat.add_sub_of_le hge]⟩
    have htail_val :
        (if ∃ j : ℕ, u * p ^ r = u * p ^ (v + 1 + j) then
          (tailSign mode u : ℚ) / ((u * p ^ r : ℕ) : ℚ) else 0) =
        if v + 1 ≤ r then (tailSign mode u : ℚ) / ((u * p ^ r : ℕ) : ℚ) else 0 := by
      by_cases hge : v + 1 ≤ r
      · rw [ite_eq_left (htail_iff.mpr hge), ite_eq_left hge]
      · rw [ite_eq_right (fun h => hge (htail_iff.mp h)), ite_eq_right hge]
    rw [htail_val]
    have hmode_def : mode = factorizationMode p k := rfl
    unfold factorizationMode at hmode_def
    split_ifs at hmode_def with hp2 hk_ev
    · -- odd prime regime
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hsign_eq : (-1 : ℚ) ^ (u * p ^ r - 1) = (-1 : ℚ) ^ (u - 1) :=
        neg_one_pow_pred_mul_odd hu1 hp_odd.pow
      have hbase :
          PowerSeries.coeff (u * p ^ r) (baseLogTerm mode p u) =
            (-1 : ℚ) ^ (u - 1) / ((u * p ^ r : ℕ) : ℚ) := by
        rw [hmode_def]
        simp only [baseLogTerm, dite_eq_right hu0, map_smul, smul_eq_mul,
          coeff_expand_artinHasseLog hp hu0]
        rw [ite_eq_left ⟨r, rfl⟩]
        field_simp [hu_q, hnr_q]
      have htsign : (tailSign mode u : ℚ) = -((-1 : ℚ) ^ (u - 1)) := by
        rw [hmode_def]
        simp only [tailSign, Int.cast_pow, Int.cast_neg, Int.cast_one]
        have hu_succ : u = (u - 1) + 1 := by omega
        conv_lhs => rw [hu_succ, pow_succ]
        ring
      rw [hbase, htsign, hsign_eq]
      by_cases hlt : r < v + 1
      · rw [ite_eq_left hlt, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right hlt, ite_eq_left (by omega)]
        ring
    · -- even prime, even k regime
      have hp_eq2 : p = 2 := not_ne_iff.mp hp2
      subst hp_eq2
      have hu_odd : Odd u := Nat.not_even_iff_odd.mp (fun h => hu (even_iff_two_dvd.mp h))
      have hbase :
          PowerSeries.coeff (u * 2 ^ r) (baseLogTerm mode 2 u) =
            (if r = 0 then (2 : ℚ) / (u : ℚ) else 0) - (1 : ℚ) / ((u * 2 ^ r : ℕ) : ℚ) := by
        rw [hmode_def]
        simp only [baseLogTerm, dite_eq_right hu0, map_sub, map_smul, smul_eq_mul,
          PowerSeries.coeff_X_pow, coeff_expand_artinHasseLog hp hu0]
        have hr0_iff : u * 2 ^ r = u ↔ r = 0 := by
          constructor
          · intro h
            have h0 : u * 2 ^ r = u * 2 ^ 0 := by simpa using h
            exact hinj r 0 h0
          · rintro rfl; simp
        have hXterm : ((2 : ℚ) / (u : ℚ)) * (if u * 2 ^ r = u then (1 : ℚ) else 0) =
            if r = 0 then (2 : ℚ) / (u : ℚ) else 0 := by
          by_cases hr0 : r = 0
          · rw [ite_eq_left (hr0_iff.mpr hr0), ite_eq_left hr0, mul_one]
          · rw [ite_eq_right (fun h => hr0 (hr0_iff.mp h)), ite_eq_right hr0, mul_zero]
        rw [hXterm, ite_eq_left (⟨r, rfl⟩ : ∃ j : ℕ, u * 2 ^ r = u * 2 ^ j)]
        congr 1
        field_simp [hu_q, hnr_q]
      have htsign : (tailSign mode u : ℚ) = 1 := by
        rw [hmode_def]
        simp [tailSign]
      rw [hbase, htsign]
      by_cases hr0 : r = 0
      · subst hr0
        have hu_even_pred : Even (u - 1) := by
          rcases hu_odd with ⟨t, rfl⟩
          exact ⟨t, by omega⟩
        rw [ite_eq_left (Nat.succ_pos v), ite_eq_left rfl, ite_eq_right (by omega)]
        simp only [pow_zero, mul_one, Even.neg_one_pow hu_even_pred]
        ring
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hev_prod : Even (u * 2 ^ r) := by
          refine ⟨u * 2 ^ (r - 1), ?_⟩
          have : 2 ^ r = 2 ^ (r - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel hr1]
          rw [this]
          ring
        have hodd_pred : Odd (u * 2 ^ r - 1) := by
          have hpos : 1 ≤ u * 2 ^ r := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hu0 (by positivity))
          rcases hev_prod with ⟨t, ht⟩
          exact ⟨t - 1, by omega⟩
        rw [ite_eq_right hr0, zero_sub]
        by_cases hlt : r < v + 1
        · rw [ite_eq_left hlt, ite_eq_right (by omega), Odd.neg_one_pow hodd_pred, add_zero]
          ring
        · rw [ite_eq_right hlt, ite_eq_left (by omega)]
          ring
    · -- even prime, odd k regime
      have hp_eq2 : p = 2 := not_ne_iff.mp hp2
      subst hp_eq2
      have hk_ndvd : ¬ 2 ∣ k := fun h => hk_ev (even_iff_two_dvd.mpr h)
      have hv0 : v = 0 := padicValNat.eq_zero_of_not_dvd hk_ndvd
      have hu_odd : Odd u := Nat.not_even_iff_odd.mp (fun h => hu (even_iff_two_dvd.mp h))
      have hbase :
          PowerSeries.coeff (u * 2 ^ r) (baseLogTerm mode 2 u) =
            (1 : ℚ) / ((u * 2 ^ r : ℕ) : ℚ) := by
        rw [hmode_def]
        simp only [baseLogTerm, dite_eq_right hu0, map_smul, smul_eq_mul,
          coeff_expand_artinHasseLog hp hu0]
        rw [ite_eq_left ⟨r, rfl⟩]
        field_simp [hu_q, hnr_q]
      have htsign : (tailSign mode u : ℚ) = -1 := by
        rw [hmode_def]
        simp [tailSign]
      rw [hbase, htsign, hv0]
      by_cases hr0 : r = 0
      · subst hr0
        have hu_even_pred : Even (u - 1) := by
          rcases hu_odd with ⟨t, rfl⟩
          exact ⟨t, by omega⟩
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        simp [Even.neg_one_pow hu_even_pred]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        ring
  · -- Case n is not of the form u * p ^ r
    have hlhs :
        ∑ j ∈ Finset.range (v + 1),
          ((-1 : ℚ) ^ (u * p ^ j - 1) / ((u * p ^ j : ℕ) : ℚ)) *
            (if n = u * p ^ j then (1 : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hne : n ≠ u * p ^ j := fun h => hpow ⟨j, h⟩
      simp [hne]
    have htail0 :
        (if ∃ j : ℕ, n = u * p ^ (v + 1 + j) then (tailSign mode u : ℚ) / (n : ℚ) else 0) = 0 := by
      rw [ite_eq_right]
      rintro ⟨j, hj⟩
      exact hpow ⟨v + 1 + j, hj⟩
    have hbase0 : PowerSeries.coeff n (baseLogTerm mode p u) = 0 := by
      have hmode_def : mode = factorizationMode p k := rfl
      unfold factorizationMode at hmode_def
      split_ifs at hmode_def with hp2 hk_ev
      · rw [hmode_def]
        simp only [baseLogTerm, dite_eq_right hu0, map_smul, smul_eq_mul,
          coeff_expand_artinHasseLog hp hu0, ite_eq_right hpow, mul_zero]
      · have hp_eq2 : p = 2 := not_ne_iff.mp hp2
        subst hp_eq2
        have hnu : n ≠ u := fun h => hpow ⟨0, by simpa using h⟩
        rw [hmode_def]
        simp only [baseLogTerm, dite_eq_right hu0, map_sub, map_smul, smul_eq_mul,
          PowerSeries.coeff_X_pow, ite_eq_right hnu, coeff_expand_artinHasseLog hp hu0,
          ite_eq_right hpow, mul_zero, sub_self]
      · have hp_eq2 : p = 2 := not_ne_iff.mp hp2
        subst hp_eq2
        rw [hmode_def]
        simp only [baseLogTerm, dite_eq_right hu0, map_smul, smul_eq_mul,
          coeff_expand_artinHasseLog hp hu0, ite_eq_right hpow, mul_zero]
    rw [hlhs, hbase0, htail0, add_zero]

private theorem constantCoeff_baseLogTerm {k p u : ℕ} [Fact p.Prime] :
    PowerSeries.constantCoeff (baseLogTerm (factorizationMode p k) p u) = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hu0 : u = 0
  · simp [baseLogTerm, hu0]
  · unfold baseLogTerm
    rw [dite_eq_right hu0]
    unfold factorizationMode
    split_ifs with hp2 hk_ev
    · simp [PowerSeries.constantCoeff_expand, constantCoeff_artinHasseLog hp]
    · have hp_eq2 : p = 2 := not_ne_iff.mp hp2
      subst hp_eq2
      simp [zero_pow hu0, PowerSeries.constantCoeff_expand, constantCoeff_artinHasseLog hp]
    · have hp_eq2 : p = 2 := not_ne_iff.mp hp2
      subst hp_eq2
      simp [PowerSeries.constantCoeff_expand, constantCoeff_artinHasseLog hp]

private theorem constantCoeff_tailLogTerm {p v u : ℕ} (mode : FactorizationMode) [Fact p.Prime] :
    PowerSeries.constantCoeff (tailLogTerm mode p v u) = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hu0 : u = 0
  · simp [tailLogTerm, hu0]
  · simp [tailLogTerm, hu0, PowerSeries.constantCoeff_expand, constantCoeff_artinHasseLog hp]

private theorem signedRootEGF_eq_artinHasse_factorization {k p : ℕ} (hk : 0 < k) [Fact p.Prime] :
    signedRootEGF k =
      artinHasseBaseFactor p k *
        PowerSeries.expand (p ^ (padicValNat p k + 1))
          (pow_ne_zero (padicValNat p k + 1) (Fact.out : p.Prime).ne_zero)
          (artinHasseTailFactor p k) := by
  have hp : p.Prime := Fact.out
  set v := padicValNat p k
  set m := k / p ^ v
  set mode := factorizationMode p k
  have hm_not_dvd : ¬ p ∣ m := not_dvd_div_pow_padicValNat hk
  have hq0 : p ^ (v + 1) ≠ 0 := pow_ne_zero (v + 1) hp.ne_zero
  have hlog :
      signedRootLogPoly k =
        (∑ u ∈ m.divisors, baseLogTerm mode p u) +
          PowerSeries.expand (p ^ (v + 1)) hq0 (∑ u ∈ m.divisors, tailLogTerm mode p v u) := by
    rw [signedRootLogPoly_eq_double_sum hk (p := p), map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    have hu_ndvd : ¬ p ∣ u := fun h => hm_not_dvd (dvd_trans h (Nat.mem_divisors.mp hu).1)
    exact telescoping_term_eq hu_ndvd
  have hbase0 : PowerSeries.constantCoeff (∑ u ∈ m.divisors, baseLogTerm mode p u) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun u _ => constantCoeff_baseLogTerm (k := k) (p := p) (u := u)
  have htail0 : PowerSeries.constantCoeff (∑ u ∈ m.divisors, tailLogTerm mode p v u) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun u _ => constantCoeff_tailLogTerm mode (p := p) (v := v) (u := u)
  rw [signedRootEGF_eq_formalExp hk, hlog,
    formalExp_add hbase0 (by rw [PowerSeries.constantCoeff_expand, htail0]),
    formalExp_expand hq0 htail0]
  rfl

/-! ### `p`-integrality of the base factor `G_{p,k}` via Dwork's Lemma -/

private theorem p_smul_baseLogTerm_eq {k p u : ℕ} [Fact p.Prime] (hu0 : u ≠ 0) :
    (p : ℚ) • baseLogTerm (factorizationMode p k) p u =
      PowerSeries.expand p (Fact.out : p.Prime).ne_zero
          (baseLogTerm (factorizationMode p k) p u) +
        baseDworkRemainder (factorizationMode p k) p u := by
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hexp_AH :
      (p : ℚ) • PowerSeries.expand u hu0 (artinHasseLog p) =
        PowerSeries.expand p hp0 (PowerSeries.expand u hu0 (artinHasseLog p)) +
          (p : ℚ) • (PowerSeries.X : PowerSeries ℚ) ^ u := by
    have h := congrArg (PowerSeries.expand u hu0) (p_smul_artinHasseLog_eq hp)
    rw [map_smul, map_add, map_smul, expand_comm hu0 hp0] at h
    have hX : PowerSeries.expand u hu0 (PowerSeries.X : PowerSeries ℚ) =
        (PowerSeries.X : PowerSeries ℚ) ^ u := by
      have h1 := expand_X_pow (d := u) (u := 1) hu0
      simp only [pow_one, mul_one] at h1
      exact h1
    rw [hX] at h
    exact h
  unfold factorizationMode
  split_ifs with hp2 hk_ev
  · -- oddPrime
    simp only [baseLogTerm, dite_eq_right hu0, baseDworkRemainder]
    rw [smul_comm, hexp_AH, smul_add, map_smul, smul_smul]
  · -- evenPrimeEvenK
    have hp_eq2 : p = 2 := not_ne_iff.mp hp2
    subst hp_eq2
    simp only [Nat.cast_ofNat] at hexp_AH
    simp only [baseLogTerm, dite_eq_right hu0, baseDworkRemainder, Nat.cast_ofNat]
    rw [smul_sub, smul_comm (2 : ℚ) ((1 : ℚ) / (u : ℚ)), hexp_AH,
      map_sub, map_smul, map_smul, expand_X_pow hp0]
    simp only [smul_add, smul_smul]
    ext n
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    ring
  · -- evenPrimeOddK
    have hp_eq2 : p = 2 := not_ne_iff.mp hp2
    subst hp_eq2
    simp only [Nat.cast_ofNat] at hexp_AH
    simp only [baseLogTerm, dite_eq_right hu0, baseDworkRemainder, Nat.cast_ofNat]
    rw [smul_comm, hexp_AH, smul_add, map_smul, smul_smul]

private theorem constantCoeff_baseDworkRemainder {k p u : ℕ} (hu0 : u ≠ 0) :
    PowerSeries.constantCoeff (baseDworkRemainder (factorizationMode p k) p u) = 0 := by
  have h2u0 : 2 * u ≠ 0 := mul_ne_zero (by decide) hu0
  unfold factorizationMode
  split_ifs <;> simp [baseDworkRemainder, zero_pow hu0, zero_pow h2u0]

private theorem isPIntegral_div_p_formalExp_baseDworkRemainder {k p u : ℕ} [Fact p.Prime]
    (hu : ¬ p ∣ u) :
    PowerSeries.constantCoeff (formalExp (baseDworkRemainder (factorizationMode p k) p u)) = 1 ∧
      ∀ n, 1 ≤ n →
        IsPIntegral p
          (PowerSeries.coeff n (formalExp (baseDworkRemainder (factorizationMode p k) p u)) /
            (p : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero p)
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
  unfold factorizationMode
  split_ifs with hp2 hk_ev
  · -- oddPrime
    have hα : IsPIntegral p (((-1 : ℚ) ^ (u - 1)) / (u : ℚ)) := by
      simpa using isPIntegral_div_of_not_dvd hp (a := (-1 : ℤ) ^ (u - 1)) hu
    exact isPIntegral_formalExp_p_smul_X_pow hp hα hu1
  · -- evenPrimeEvenK
    have hp_eq2 : p = 2 := not_ne_iff.mp hp2
    subst hp_eq2
    have hα1 : IsPIntegral 2 ((1 : ℚ) / (u : ℚ)) := by
      simpa using isPIntegral_div_of_not_dvd hp (a := 1) hu
    have hα2 : IsPIntegral 2 ((-1 : ℚ) / (u : ℚ)) := by
      simpa using isPIntegral_div_of_not_dvd hp (a := -1) hu
    have h1 := isPIntegral_formalExp_p_smul_X_pow hp hα1 hu1
    have h2 := isPIntegral_formalExp_p_smul_X_pow hp hα2 (by omega : 1 ≤ 2 * u)
    have h2cast : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
    have hc1 : PowerSeries.constantCoeff
        ((((1 : ℚ) / (u : ℚ)) * ((2 : ℕ) : ℚ)) • (PowerSeries.X : PowerSeries ℚ) ^ u) = 0 := by
      simp [zero_pow hu0]
    have hc2 : PowerSeries.constantCoeff
        ((((-1 : ℚ) / (u : ℚ)) * ((2 : ℕ) : ℚ)) • (PowerSeries.X : PowerSeries ℚ) ^ (2 * u)) = 0 := by
      simp [zero_pow (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hu0)]
    simp only [baseDworkRemainder, h2cast]
    rw [formalExp_add hc1 hc2]
    exact ⟨by rw [map_mul, h1.1, h2.1, mul_one], isPIntegral_div_p_mul hp h1.1 h2.1 h1.2 h2.2⟩
  · -- evenPrimeOddK
    have hp_eq2 : p = 2 := not_ne_iff.mp hp2
    subst hp_eq2
    have hα : IsPIntegral 2 ((1 : ℚ) / (u : ℚ)) := by
      simpa using isPIntegral_div_of_not_dvd hp (a := 1) hu
    simpa [baseDworkRemainder] using isPIntegral_formalExp_p_smul_X_pow hp hα hu1

private theorem isPIntegral_artinHasseBaseFactor {k p : ℕ} (hk : 0 < k) [Fact p.Prime] (n : ℕ) :
    IsPIntegral p (PowerSeries.coeff n (artinHasseBaseFactor p k)) := by
  have hp : p.Prime := Fact.out
  set v := padicValNat p k
  set m := k / p ^ v
  set mode := factorizationMode p k
  have hm_pos : 0 < m := div_pow_padicValNat_pos hk
  have hm_not_dvd : ¬ p ∣ m := not_dvd_div_pow_padicValNat hk
  set A : PowerSeries ℚ := ∑ u ∈ m.divisors, baseLogTerm mode p u
  set R : PowerSeries ℚ := ∑ u ∈ m.divisors, baseDworkRemainder mode p u
  have hA0 : PowerSeries.constantCoeff A = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun u _ => constantCoeff_baseLogTerm (k := k) (p := p) (u := u)
  have hR_each0 : ∀ u ∈ m.divisors, PowerSeries.constantCoeff (baseDworkRemainder mode p u) = 0 := by
    intro u hu
    have hu0 : u ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu).1 hm_pos)
    exact constantCoeff_baseDworkRemainder hu0
  have hR0 : PowerSeries.constantCoeff R = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero hR_each0
  have hlog_dwork : (p : ℚ) • A = PowerSeries.expand p hp.ne_zero A + R := by
    dsimp only [A, R]
    rw [Finset.smul_sum, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    have hu0 : u ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu).1 hm_pos)
    exact p_smul_baseLogTerm_eq hu0
  set B : PowerSeries ℚ := ∏ u ∈ m.divisors, formalExp (baseDworkRemainder mode p u)
  have hB : PowerSeries.constantCoeff B = 1 ∧
      ∀ r, 1 ≤ r → IsPIntegral p (PowerSeries.coeff r B / (p : ℚ)) := by
    apply isPIntegral_div_p_prod hp m.divisors (fun u => formalExp (baseDworkRemainder mode p u))
    · intro u hu
      have hu_ndvd : ¬ p ∣ u := fun h => hm_not_dvd (dvd_trans h (Nat.mem_divisors.mp hu).1)
      exact (isPIntegral_div_p_formalExp_baseDworkRemainder (k := k) hu_ndvd).1
    · intro u hu
      have hu_ndvd : ¬ p ∣ u := fun h => hm_not_dvd (dvd_trans h (Nat.mem_divisors.mp hu).1)
      exact (isPIntegral_div_p_formalExp_baseDworkRemainder (k := k) hu_ndvd).2
  have heq : artinHasseBaseFactor p k ^ p =
      PowerSeries.expand p hp.ne_zero (artinHasseBaseFactor p k) * B := by
    change formalExp A ^ p = PowerSeries.expand p hp.ne_zero (formalExp A) * B
    rw [formalExp_pow hA0 p, hlog_dwork,
      formalExp_add (by rw [PowerSeries.constantCoeff_expand, hA0]) hR0,
      formalExp_expand hp.ne_zero hA0, formalExp_sum m.divisors _ hR_each0]
  exact isPIntegral_of_dwork hp (constantCoeff_formalExp hA0) hB.1 hB.2 heq n

/-! ### Exact `p`-adic valuation of the tail factor `H_{p,k}` -/

private theorem padicValRat_coeff_mul_ge_half {p v : ℕ} [Fact p.Prime] {A B : PowerSeries ℚ}
    (hA : ∀ s, PowerSeries.coeff s A = 0 ∨ pValFloor p v (s / 2) ≤ padicValRat p (PowerSeries.coeff s A))
    (hB : ∀ s, PowerSeries.coeff s B = 0 ∨ pValFloor p v (s / 2) ≤ padicValRat p (PowerSeries.coeff s B))
    (s : ℕ) :
    PowerSeries.coeff s (A * B) = 0 ∨
      pValFloor p v (s / 2) ≤ padicValRat p (PowerSeries.coeff s (A * B)) := by
  rw [PowerSeries.coeff_mul]
  apply padicValRat_sum_ge_of_forall
  intro ij hij
  have hsum : ij.1 + ij.2 = s := Finset.mem_antidiagonal.mp hij
  by_cases h0 : PowerSeries.coeff ij.1 A * PowerSeries.coeff ij.2 B = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have ha_ne : PowerSeries.coeff ij.1 A ≠ 0 := left_ne_zero_of_mul h0
    have hb_ne : PowerSeries.coeff ij.2 B ≠ 0 := right_ne_zero_of_mul h0
    have ha_le : pValFloor p v (ij.1 / 2) ≤ padicValRat p (PowerSeries.coeff ij.1 A) :=
      (hA ij.1).resolve_left ha_ne
    have hb_le : pValFloor p v (ij.2 / 2) ≤ padicValRat p (PowerSeries.coeff ij.2 B) :=
      (hB ij.2).resolve_left hb_ne
    rw [padicValRat.mul ha_ne hb_ne]
    have hhalf : ij.1 / 2 + ij.2 / 2 ≤ s / 2 := by omega
    calc
      pValFloor p v (s / 2) ≤ pValFloor p v (ij.1 / 2 + ij.2 / 2) :=
        pValFloor_anti p v hhalf
      _ ≤ pValFloor p v (ij.1 / 2) + pValFloor p v (ij.2 / 2) :=
        pValFloor_superadd v (ij.1 / 2) (ij.2 / 2)
      _ ≤ padicValRat p (PowerSeries.coeff ij.1 A) + padicValRat p (PowerSeries.coeff ij.2 B) :=
        add_le_add ha_le hb_le

private theorem padicValRat_coeff_prod_ge_half {ι : Type*} {p v : ℕ} [Fact p.Prime]
    (S : Finset ι) (F : ι → PowerSeries ℚ)
    (hF0 : ∀ i ∈ S, PowerSeries.constantCoeff (F i) = 1)
    (hF : ∀ i ∈ S, ∀ s,
      PowerSeries.coeff s (F i) = 0 ∨ pValFloor p v (s / 2) ≤ padicValRat p (PowerSeries.coeff s (F i))) :
    PowerSeries.constantCoeff (∏ i ∈ S, F i) = 1 ∧
      ∀ s, PowerSeries.coeff s (∏ i ∈ S, F i) = 0 ∨
        pValFloor p v (s / 2) ≤ padicValRat p (PowerSeries.coeff s (∏ i ∈ S, F i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    intro s
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs with hs
    · subst hs
      exact Or.inr (by simp [pValFloor_zero])
    · exact Or.inl rfl
  | insert a S ha ih =>
    have hih := ih (fun i hi => hF0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have ha0 := hF0 a (Finset.mem_insert_self a S)
    have haF := hF a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha]
    refine ⟨by simp [ha0, hih.1], ?_⟩
    exact fun s => padicValRat_coeff_mul_ge_half haF hih.2 s

private theorem constantCoeff_artinHasseTailFactor {p k : ℕ} [Fact p.Prime] :
    PowerSeries.constantCoeff (artinHasseTailFactor p k) = 1 := by
  unfold artinHasseTailFactor
  apply constantCoeff_formalExp
  rw [map_sum]
  exact Finset.sum_eq_zero fun u _ => constantCoeff_tailLogTerm _

private theorem padicValRat_coeff_artinHasseTailFactor {k p : ℕ} (hk : 0 < k) [Fact p.Prime]
    (n : ℕ) :
    PowerSeries.coeff n (artinHasseTailFactor p k) ≠ 0 ∧
      padicValRat p (PowerSeries.coeff n (artinHasseTailFactor p k)) =
        pValFloor p (padicValNat p k) n := by
  have hp : p.Prime := Fact.out
  set v := padicValNat p k
  set m := k / p ^ v
  set mode := factorizationMode p k
  have hm_pos : 0 < m := div_pow_padicValNat_pos hk
  have hm_not_dvd : ¬ p ∣ m := not_dvd_div_pow_padicValNat hk
  have h1_mem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, Nat.ne_of_gt hm_pos⟩
  let F : ℕ → PowerSeries ℚ := fun u => formalExp (tailLogTerm mode p v u)
  have hH_prod : artinHasseTailFactor p k = F 1 * ∏ u ∈ m.divisors.erase 1, F u := by
    unfold artinHasseTailFactor
    rw [formalExp_sum m.divisors _ (fun u _ => constantCoeff_tailLogTerm mode (p := p) (v := v) (u := u)),
      ← Finset.mul_prod_erase m.divisors F h1_mem]
  have hF_expand : ∀ u : ℕ, (hu0 : u ≠ 0) →
      F u = PowerSeries.expand u hu0
        (formalExp (((tailSign mode u : ℚ) / ((u : ℚ) * (p : ℚ) ^ (v + 1))) • artinHasseLog p)) := by
    intro u hu0
    dsimp only [F, tailLogTerm]
    rw [dite_eq_right hu0, ← map_smul, formalExp_expand hu0 (by simp [constantCoeff_artinHasseLog hp])]
  have hF1 : ∀ a : ℕ,
      PowerSeries.coeff a (F 1) ≠ 0 ∧ padicValRat p (PowerSeries.coeff a (F 1)) = pValFloor p v a := by
    intro a
    rw [hF_expand 1 one_ne_zero, expand_one_eq]
    exact padicValRat_coeff_binomialSeries_artinHasse (tailSign_eq_one_or_neg_one mode 1)
      hp.not_dvd_one a
  set Hrest : PowerSeries ℚ := ∏ u ∈ m.divisors.erase 1, F u
  have hHrest :
      PowerSeries.constantCoeff Hrest = 1 ∧
        ∀ s, PowerSeries.coeff s Hrest = 0 ∨ pValFloor p v (s / 2) ≤ padicValRat p (PowerSeries.coeff s Hrest) := by
    apply padicValRat_coeff_prod_ge_half
    · intro u _
      exact constantCoeff_formalExp (constantCoeff_tailLogTerm mode (p := p) (v := v) (u := u))
    · intro u hu s
      have hu_ne1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
      have hu_div : u ∈ m.divisors := (Finset.mem_erase.mp hu).2
      have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu_div).1 hm_pos
      have hu0 : u ≠ 0 := Nat.ne_of_gt hu_pos
      have hu2 : 2 ≤ u := by omega
      have hu_ndvd : ¬ p ∣ u := fun h => hm_not_dvd (dvd_trans h (Nat.mem_divisors.mp hu_div).1)
      rw [hF_expand u hu0, PowerSeries.coeff_expand]
      split_ifs with hdiv
      · refine Or.inr ?_
        have hval := (padicValRat_coeff_binomialSeries_artinHasse (v := v)
          (tailSign_eq_one_or_neg_one mode u) hu_ndvd (s / u)).2
        rw [hval]
        exact pValFloor_anti p v (Nat.div_le_div_left hu2 (by decide : 0 < 2))
      · exact Or.inl rfl
  rw [hH_prod, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  set S : ℚ := ∑ a ∈ Finset.range n, PowerSeries.coeff a (F 1) * PowerSeries.coeff (n - a) Hrest
  set T : ℚ := PowerSeries.coeff n (F 1) * PowerSeries.coeff (n - n) Hrest
  have hT_eq : T = PowerSeries.coeff n (F 1) := by
    dsimp only [T]
    rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hHrest.1, mul_one]
  have hT_ne : T ≠ 0 := hT_eq ▸ (hF1 n).1
  have hT_val : padicValRat p T = pValFloor p v n := hT_eq ▸ (hF1 n).2
  have hS : S = 0 ∨ pValFloor p v n < padicValRat p S := by
    apply padicValRat_sum_gt_of_forall
    intro a ha
    have han : a < n := Finset.mem_range.mp ha
    by_cases h0 : PowerSeries.coeff a (F 1) * PowerSeries.coeff (n - a) Hrest = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have ha_ne : PowerSeries.coeff a (F 1) ≠ 0 := left_ne_zero_of_mul h0
      have hb_ne : PowerSeries.coeff (n - a) Hrest ≠ 0 := right_ne_zero_of_mul h0
      have hb_le : pValFloor p v ((n - a) / 2) ≤ padicValRat p (PowerSeries.coeff (n - a) Hrest) :=
        (hHrest.2 (n - a)).resolve_left hb_ne
      rw [padicValRat.mul ha_ne hb_ne, (hF1 a).2]
      have hlt : a + (n - a) / 2 < n := by omega
      calc
        pValFloor p v n < pValFloor p v (a + (n - a) / 2) := pValFloor_strictAnti p v hlt
        _ ≤ pValFloor p v a + pValFloor p v ((n - a) / 2) := pValFloor_superadd v a ((n - a) / 2)
        _ ≤ pValFloor p v a + padicValRat p (PowerSeries.coeff (n - a) Hrest) :=
          add_le_add le_rfl hb_le
  by_cases hS0 : S = 0
  · rw [hS0, zero_add]
    exact ⟨hT_ne, hT_val⟩
  · have hS_lt : pValFloor p v n < padicValRat p S := hS.resolve_left hS0
    have hST_ne : S + T ≠ 0 := by
      intro h0
      have hSeq : S = -T := eq_neg_of_add_eq_zero_left h0
      rw [hSeq, padicValRat.neg, hT_val] at hS_lt
      exact lt_irrefl _ hS_lt
    refine ⟨hST_ne, ?_⟩
    rw [add_comm, padicValRat.add_eq_of_lt (by rwa [add_comm]) hT_ne hS0 (by rwa [hT_val]), hT_val]

/-! ### Exact `p`-adic valuation theorems for `signedRootCount` -/

private theorem coeff_signedRootEGF_eq_artinHasseBaseFactor_of_lt {k p : ℕ} (hk : 0 < k)
    [Fact p.Prime] {r : ℕ} (hr : r < p ^ (padicValNat p k + 1)) :
    PowerSeries.coeff r (signedRootEGF k) = PowerSeries.coeff r (artinHasseBaseFactor p k) := by
  have hp : p.Prime := Fact.out
  have hq0 : p ^ (padicValNat p k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hr' : 0 * p ^ (padicValNat p k + 1) + r = r := by simp
  rw [signedRootEGF_eq_artinHasse_factorization hk (p := p), ← hr',
    coeff_mul_expand hq0 hr]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_artinHasseTailFactor]

private theorem padicValRat_coeff_signedRootEGF {k c : ℕ} {p : ℕ} [Fact p.Prime]
    (hT : signedRootCount k c ≠ 0) :
    PowerSeries.coeff c (signedRootEGF k) ≠ 0 ∧
      padicValRat p (PowerSeries.coeff c (signedRootEGF k)) =
        (padicValInt p (signedRootCount k c) : ℤ) - (padicValNat p (Nat.factorial c) : ℤ) := by
  have hT_q : (signedRootCount k c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hT
  have hfac_q : (Nat.factorial c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
  rw [coeff_signedRootEGF]
  refine ⟨div_ne_zero hT_q hfac_q, ?_⟩
  rw [padicValRat.div hT_q hfac_q, padicValRat.of_int, padicValRat.of_nat]

/-- The first `p ^ (ν_p(k) + 1)` coefficients of `signedRootEGF k` are `p`-integral. -/
theorem isPIntegral_coeff_signedRootEGF_of_lt {k : ℕ} (hk : 0 < k) {p : ℕ} (hp : p.Prime)
    {r : ℕ} (hr : r < p ^ (padicValNat p k + 1)) :
    IsPIntegral p (PowerSeries.coeff r (signedRootEGF k)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [coeff_signedRootEGF_eq_artinHasseBaseFactor_of_lt hk hr]
  exact isPIntegral_artinHasseBaseFactor hk r

/-- For `r < p ^ (ν_p(k) + 1)` with `signedRootCount k r ≠ 0`, `ν_p(r!) ≤ ν_p(T_k(r))`. -/
theorem padicValNat_factorial_le_padicValInt_signedRootCount_of_lt {k : ℕ} (hk : 0 < k)
    {p : ℕ} [Fact p.Prime] {r : ℕ} (hr : r < p ^ (padicValNat p k + 1))
    (hT : signedRootCount k r ≠ 0) :
    padicValNat p (Nat.factorial r) ≤ padicValInt p (signedRootCount k r) := by
  have hp : p.Prime := Fact.out
  have hI : IsPIntegral p (PowerSeries.coeff r (signedRootEGF k)) :=
    isPIntegral_coeff_signedRootEGF_of_lt hk hp hr
  have hval := padicValRat_coeff_signedRootEGF (k := k) (p := p) hT
  have hnn : 0 ≤ padicValRat p (PowerSeries.coeff r (signedRootEGF k)) :=
    (isPIntegral_iff_padicValRat_nonneg).mp hI
  rw [hval.2] at hnn
  omega

/-- Exact `p`-adic valuation of `signedRootCount k (R * p^(v + 1) + r)` under the remainder
gap hypothesis. -/
theorem padicValInt_signedRootCount_eq_of_rem {k : ℕ} (hk : 0 < k) {p : ℕ} [Fact p.Prime]
    {R r : ℕ} (hR : 1 ≤ R) (hr : r < p ^ (padicValNat p k + 1))
    (hTr : signedRootCount k r ≠ 0)
    (hgap : (padicValInt p (signedRootCount k r) : ℤ) - (padicValNat p (Nat.factorial r) : ℤ) <
      ((padicValNat p k + 1 + padicValNat p R : ℕ) : ℤ)) :
    signedRootCount k (R * p ^ (padicValNat p k + 1) + r) ≠ 0 ∧
      (padicValInt p (signedRootCount k (R * p ^ (padicValNat p k + 1) + r)) : ℤ) =
        (padicValNat p (Nat.factorial (R * p ^ (padicValNat p k + 1) + r)) : ℤ) +
          pValFloor p (padicValNat p k) R +
          (padicValInt p (signedRootCount k r) : ℤ) -
          (padicValNat p (Nat.factorial r) : ℤ) := by
  have hp : p.Prime := Fact.out
  set v := padicValNat p k
  set q := p ^ (v + 1)
  have hq0 : q ≠ 0 := pow_ne_zero (v + 1) hp.ne_zero
  set G := artinHasseBaseFactor p k
  set H := artinHasseTailFactor p k
  have hcoeff :
      PowerSeries.coeff (R * q + r) (signedRootEGF k) =
        (∑ t ∈ Finset.range R,
          PowerSeries.coeff ((R - t) * q + r) G * PowerSeries.coeff t H) +
        PowerSeries.coeff r G * PowerSeries.coeff R H := by
    rw [signedRootEGF_eq_artinHasse_factorization hk (p := p), coeff_mul_expand hq0 hr,
      Finset.sum_range_succ, Nat.sub_self, zero_mul, zero_add]
  set S : ℚ := ∑ t ∈ Finset.range R, PowerSeries.coeff ((R - t) * q + r) G * PowerSeries.coeff t H
  set T : ℚ := PowerSeries.coeff r G * PowerSeries.coeff R H
  have hGr_eq : PowerSeries.coeff r G = PowerSeries.coeff r (signedRootEGF k) :=
    (coeff_signedRootEGF_eq_artinHasseBaseFactor_of_lt hk hr).symm
  have hGr := padicValRat_coeff_signedRootEGF (k := k) (p := p) hTr
  rw [← hGr_eq] at hGr
  have hHR := padicValRat_coeff_artinHasseTailFactor hk (p := p) R
  have hT_ne : T ≠ 0 := mul_ne_zero hGr.1 hHR.1
  have hT_val :
      padicValRat p T =
        ((padicValInt p (signedRootCount k r) : ℤ) - (padicValNat p (Nat.factorial r) : ℤ)) +
          pValFloor p v R := by
    dsimp only [T]
    rw [padicValRat.mul hGr.1 hHR.1, hGr.2, hHR.2]
  have hT_lt_pred : padicValRat p T < pValFloor p v (R - 1) := by
    have hstep := pValFloor_sub_pred (p := p) v (by omega : 0 < R)
    linarith
  have hS : S = 0 ∨ padicValRat p T < padicValRat p S := by
    apply padicValRat_sum_gt_of_forall
    intro t ht
    have htR : t < R := Finset.mem_range.mp ht
    by_cases h0 : PowerSeries.coeff ((R - t) * q + r) G * PowerSeries.coeff t H = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hg_ne : PowerSeries.coeff ((R - t) * q + r) G ≠ 0 := left_ne_zero_of_mul h0
      have hh_ne : PowerSeries.coeff t H ≠ 0 := right_ne_zero_of_mul h0
      have hg_nn : 0 ≤ padicValRat p (PowerSeries.coeff ((R - t) * q + r) G) :=
        (isPIntegral_iff_padicValRat_nonneg).mp (isPIntegral_artinHasseBaseFactor hk _)
      have hh_val := (padicValRat_coeff_artinHasseTailFactor hk (p := p) t).2
      rw [padicValRat.mul hg_ne hh_ne, hh_val]
      have hle : pValFloor p v (R - 1) ≤ pValFloor p v t := pValFloor_anti p v (by omega)
      linarith
  have hST : PowerSeries.coeff (R * q + r) (signedRootEGF k) ≠ 0 ∧
      padicValRat p (PowerSeries.coeff (R * q + r) (signedRootEGF k)) = padicValRat p T := by
    rw [hcoeff]
    by_cases hS0 : S = 0
    · rw [hS0, zero_add]
      exact ⟨hT_ne, rfl⟩
    · have hS_lt : padicValRat p T < padicValRat p S := hS.resolve_left hS0
      have hST_ne : S + T ≠ 0 := by
        intro h0
        have hSeq : S = -T := eq_neg_of_add_eq_zero_left h0
        rw [hSeq, padicValRat.neg] at hS_lt
        exact lt_irrefl _ hS_lt
      refine ⟨hST_ne, ?_⟩
      rw [add_comm, padicValRat.add_eq_of_lt (by rwa [add_comm]) hT_ne hS0 hS_lt]
  have hT_res_ne : signedRootCount k (R * q + r) ≠ 0 := by
    intro h0
    apply hST.1
    rw [coeff_signedRootEGF, h0]
    simp
  refine ⟨hT_res_ne, ?_⟩
  have hval_res := (padicValRat_coeff_signedRootEGF (k := k) (p := p) hT_res_ne).2
  rw [hST.2, hT_val] at hval_res
  linarith

/-- Exact `p`-adic valuation of `signedRootCount k c` whenever `p ^ (ν_p(k) + 1) ∣ c`. -/
theorem padicValInt_signedRootCount_eq_of_dvd {k c : ℕ} (hk : 0 < k) {p : ℕ} [Fact p.Prime]
    (hc : 1 ≤ c) (hdvd : p ^ (padicValNat p k + 1) ∣ c) :
    signedRootCount k c ≠ 0 ∧
      (padicValInt p (signedRootCount k c) : ℤ) =
        (padicValNat p (Nat.factorial c) : ℤ) +
          pValFloor p (padicValNat p k) (c / p ^ (padicValNat p k + 1)) := by
  have hp : p.Prime := Fact.out
  set q := p ^ (padicValNat p k + 1)
  set R := c / q
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hc_eq : R * q + 0 = c := by
    rw [add_zero]
    exact Nat.div_mul_cancel hdvd
  have hR : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with hR0 | hpos
    · rw [hR0, zero_mul, zero_add] at hc_eq
      omega
    · exact hpos
  have hTr : signedRootCount k 0 ≠ 0 := by
    rw [signedRootCount_zero]
    decide
  have hgap : (padicValInt p (signedRootCount k 0) : ℤ) - (padicValNat p (Nat.factorial 0) : ℤ) <
      ((padicValNat p k + 1 + padicValNat p R : ℕ) : ℤ) := by
    rw [signedRootCount_zero, Nat.factorial_zero, padicValInt.one, padicValNat_one_right]
    omega
  have hres := padicValInt_signedRootCount_eq_of_rem hk hR hq_pos hTr hgap
  rw [hc_eq, signedRootCount_zero, Nat.factorial_zero, padicValInt.one,
    padicValNat_one_right] at hres
  simpa using hres

/-- Exact `p`-adic valuation of `signedRootCount k c` whenever `p ^ (ν_p(k) + 1) ∣ c - 1`. -/
theorem padicValInt_signedRootCount_eq_of_dvd_sub_one {k c : ℕ} (hk : 0 < k) {p : ℕ} [Fact p.Prime]
    (hc : 2 ≤ c) (hdvd : p ^ (padicValNat p k + 1) ∣ c - 1) :
    signedRootCount k c ≠ 0 ∧
      (padicValInt p (signedRootCount k c) : ℤ) =
        (padicValNat p (Nat.factorial c) : ℤ) +
          pValFloor p (padicValNat p k) (c / p ^ (padicValNat p k + 1)) := by
  have hp : p.Prime := Fact.out
  set q := p ^ (padicValNat p k + 1)
  set R := (c - 1) / q
  have h1ltq : 1 < q :=
    lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (Nat.succ_ne_zero _) p)
  have hc_eq : R * q + 1 = c := by
    have hsub : R * q = c - 1 := Nat.div_mul_cancel hdvd
    omega
  have hR_eq : R = c / q := by
    rw [← hc_eq, add_comm, Nat.add_mul_div_right 1 R (by omega : 0 < q),
      Nat.div_eq_of_lt h1ltq, zero_add]
  have hR : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with hR0 | hpos
    · rw [hR0, zero_mul, zero_add] at hc_eq
      omega
    · exact hpos
  have hTr : signedRootCount k 1 ≠ 0 := by
    rw [signedRootCount_one]
    decide
  have hgap : (padicValInt p (signedRootCount k 1) : ℤ) - (padicValNat p (Nat.factorial 1) : ℤ) <
      ((padicValNat p k + 1 + padicValNat p R : ℕ) : ℤ) := by
    rw [signedRootCount_one, Nat.factorial_one, padicValInt.one, padicValNat_one_right]
    omega
  have hres := padicValInt_signedRootCount_eq_of_rem hk hR h1ltq hTr hgap
  rw [hc_eq, hR_eq, signedRootCount_one, Nat.factorial_one, padicValInt.one,
    padicValNat_one_right] at hres
  simpa using hres

end PermRootParity
