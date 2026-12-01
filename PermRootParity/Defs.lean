module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Signed Root Enumerator of Permutations: Core Definitions

Core definitions and elementary `p`-adic integrality vocabulary for the signed number of
solutions of `π ^ k = 1` in the symmetric group `S_c`,
`T_k(c) = ∑_{π ∈ S_c, π^k = 1} sgn(π)`,
studied by L. M. Rivera (arXiv:2611.38356v1).
-/

set_option autoImplicit false

@[expose] public section

namespace PermRootParity

open scoped BigOperators
open PowerSeries

/-- Signed number of solutions of `π ^ k = 1` in the symmetric group on `Fin c`. -/
def signedRootCount (k c : ℕ) : ℤ :=
  ∑ π : Equiv.Perm (Fin c), if π ^ k = 1 then (Equiv.Perm.sign π : ℤ) else 0

/-- Exponential generating function `∑ c, (T_k(c) / c!) X^c` in `ℚ⟦X⟧`. -/
noncomputable def signedRootEGF (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun c => (signedRootCount k c : ℚ) / (Nat.factorial c : ℚ)

/-- Finite logarithmic polynomial `∑_{d ∣ k} ((-1)^(d-1) / d) X^d` in `ℚ⟦X⟧`. -/
noncomputable def signedRootLogPoly (k : ℕ) : PowerSeries ℚ :=
  ∑ d ∈ k.divisors, (((-1 : ℚ) ^ (d - 1)) / (d : ℚ)) • (PowerSeries.X : PowerSeries ℚ) ^ d

/-- Rational `p`-integrality: `x ∈ ℤ_(p)` iff `p` does not divide the reduced denominator of `x`. -/
def IsPIntegral (p : ℕ) (x : ℚ) : Prop :=
  ¬ (p ∣ x.den)

/-- Target `p`-adic valuation `-(n * (v + 1) + ν_p(n!))` for the `n`-th coefficient of the
Artin–Hasse tail factor `H_{p,k}(X)`. -/
def pValFloor (p v n : ℕ) : ℤ :=
  -((n * (v + 1) + padicValNat p (Nat.factorial n)) : ℤ)

/-! ### Elementary values of `signedRootCount` -/

theorem signedRootCount_zero (k : ℕ) : signedRootCount k 0 = 1 := by
  unfold signedRootCount
  simp

theorem signedRootCount_one (k : ℕ) : signedRootCount k 1 = 1 := by
  unfold signedRootCount
  simp

theorem signedRootCount_two {k : ℕ} (hk : Even k) : signedRootCount k 2 = 0 := by
  rcases hk with ⟨m, rfl⟩
  unfold signedRootCount
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
    simp [Fintype.card_perm]
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτ_ne : τ ≠ 1 := by
    intro h
    have := congrArg (fun f : Equiv.Perm (Fin 2) => f 0) h
    simp [τ] at this
  have hτ_sq : τ ^ 2 = 1 := by
    ext x
    fin_cases x <;> simp [τ, sq]
  have hτ_pow : τ ^ (m + m) = 1 := by
    rw [← two_mul, pow_mul, hτ_sq, one_pow]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair hτ_ne.symm, Finset.card_univ, hcard]
  rw [huniv, Finset.sum_pair hτ_ne.symm]
  simp [hτ_pow, τ]

theorem signedRootCount_two_of_odd {k : ℕ} (hk : Odd k) : signedRootCount k 2 = 1 := by
  rcases hk with ⟨m, rfl⟩
  unfold signedRootCount
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
    simp [Fintype.card_perm]
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτ_ne : τ ≠ 1 := by
    intro h
    have := congrArg (fun f : Equiv.Perm (Fin 2) => f 0) h
    simp [τ] at this
  have hτ_sq : τ ^ 2 = 1 := by
    ext x
    fin_cases x <;> simp [τ, sq]
  have hτ_pow : τ ^ (2 * m + 1) = τ := by
    rw [pow_succ, pow_mul, hτ_sq, one_pow, one_mul]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair hτ_ne.symm, Finset.card_univ, hcard]
  rw [huniv, Finset.sum_pair hτ_ne.symm]
  simp [hτ_pow, hτ_ne]

theorem signedRootCount_pos_of_odd {k : ℕ} (hk : Odd k) (c : ℕ) : 0 < signedRootCount k c := by
  unfold signedRootCount
  have hterm : ∀ π : Equiv.Perm (Fin c),
      (if π ^ k = 1 then (Equiv.Perm.sign π : ℤ) else 0) =
      if π ^ k = 1 then 1 else 0 := by
    intro π
    split_ifs with hπ
    · have hpow : (Equiv.Perm.sign π) ^ k = 1 := by
        rw [← map_pow, hπ, map_one]
      have hsign : Equiv.Perm.sign π = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hneg
        · exact h1
        · exfalso
          rw [hneg, Odd.neg_one_pow hk] at hpow
          exact absurd hpow (by decide)
      simp [hsign]
    · rfl
  simp_rw [hterm]
  let f : Equiv.Perm (Fin c) → ℤ := fun π => if π ^ k = 1 then 1 else 0
  have h1 : (1 : Equiv.Perm (Fin c)) ∈ (Finset.univ : Finset (Equiv.Perm (Fin c))) :=
    Finset.mem_univ 1
  have hle : f 1 ≤ ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin c))), f π :=
    Finset.single_le_sum (f := f) (fun π _ => by dsimp [f]; split_ifs <;> norm_num) h1
  have hf1 : f 1 = 1 := by simp [f]
  linarith

theorem coeff_signedRootEGF (k c : ℕ) :
    PowerSeries.coeff c (signedRootEGF k) = (signedRootCount k c : ℚ) / (Nat.factorial c : ℚ) := by
  simp [signedRootEGF]

theorem constantCoeff_signedRootEGF (k : ℕ) :
    PowerSeries.constantCoeff (signedRootEGF k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_signedRootEGF, signedRootCount_zero]
  simp

theorem coeff_signedRootLogPoly (k n : ℕ) :
    PowerSeries.coeff n (signedRootLogPoly k) =
      if n ∈ k.divisors then ((-1 : ℚ) ^ (n - 1)) / (n : ℚ) else 0 := by
  unfold signedRootLogPoly
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
  by_cases hn : n ∈ k.divisors
  · rw [ite_eq_left hn, Finset.sum_eq_single n]
    · simp
    · intro d _ hdn
      simp [Ne.symm hdn]
    · intro h
      exact absurd hn h
  · rw [ite_eq_right hn, Finset.sum_eq_zero]
    intro d hd
    have hnd : n ≠ d := fun h => hn (h ▸ hd)
    simp [hnd]

theorem constantCoeff_signedRootLogPoly (k : ℕ) :
    PowerSeries.constantCoeff (signedRootLogPoly k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_signedRootLogPoly]
  have h0 : 0 ∉ k.divisors := by simp
  simp [h0]

/-! ### Rational `p`-integrality (`ℤ_(p)`) -/

theorem isPIntegral_zero (p : ℕ) (hp : p.Prime) : IsPIntegral p 0 := by
  unfold IsPIntegral
  simp [hp.not_dvd_one]

theorem isPIntegral_one (p : ℕ) (hp : p.Prime) : IsPIntegral p 1 := by
  unfold IsPIntegral
  simp [hp.not_dvd_one]

theorem isPIntegral_intCast (p : ℕ) (hp : p.Prime) (z : ℤ) : IsPIntegral p (z : ℚ) := by
  unfold IsPIntegral
  simp [hp.not_dvd_one]

theorem isPIntegral_natCast (p : ℕ) (hp : p.Prime) (n : ℕ) : IsPIntegral p (n : ℚ) := by
  unfold IsPIntegral
  simp [hp.not_dvd_one]

theorem IsPIntegral.neg {p : ℕ} {x : ℚ} (hx : IsPIntegral p x) : IsPIntegral p (-x) := by
  simpa [IsPIntegral] using hx

theorem IsPIntegral.add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPIntegral p x) (hy : IsPIntegral p y) : IsPIntegral p (x + y) := by
  unfold IsPIntegral at *
  intro hdvd
  have hmul : (x + y).den ∣ x.den * y.den := Rat.add_den_dvd x y
  have hpxy : p ∣ x.den * y.den := dvd_trans hdvd hmul
  rcases hp.dvd_mul.mp hpxy with hpx | hpy
  · exact hx hpx
  · exact hy hpy

theorem IsPIntegral.sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPIntegral p x) (hy : IsPIntegral p y) : IsPIntegral p (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hp hy.neg

theorem IsPIntegral.mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPIntegral p x) (hy : IsPIntegral p y) : IsPIntegral p (x * y) := by
  unfold IsPIntegral at *
  intro hdvd
  have hmul : (x * y).den ∣ x.den * y.den := Rat.mul_den_dvd x y
  have hpxy : p ∣ x.den * y.den := dvd_trans hdvd hmul
  rcases hp.dvd_mul.mp hpxy with hpx | hpy
  · exact hx hpx
  · exact hy hpy

theorem IsPIntegral.pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPIntegral p x) :
    ∀ n : ℕ, IsPIntegral p (x ^ n)
  | 0 => by simpa using isPIntegral_one p hp
  | n + 1 => by
      rw [pow_succ]
      exact (hx.pow hp n).mul hp hx

theorem isPIntegral_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPIntegral_zero p hp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add hp
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isPIntegral_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPIntegral_one p hp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul hp
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isPIntegral_div_of_not_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} {b : ℕ}
    (hb : ¬ p ∣ b) : IsPIntegral p ((a : ℚ) / (b : ℚ)) := by
  unfold IsPIntegral
  by_cases hb0 : b = 0
  · subst hb0
    simp [hp.not_dvd_one]
  · intro hdvd
    have hdiv : ((a : ℚ) / (b : ℚ)).den ∣ b := by
      have hrat : (a : ℚ) / (b : ℚ) = Rat.divInt a (b : ℤ) := by
        rw [Rat.divInt_eq_div]
        norm_cast
      rw [hrat]
      have hz : ((Rat.divInt a (b : ℤ)).den : ℤ) ∣ (b : ℤ) := by
        simpa [Int.natAbs_natCast] using Rat.den_dvd a (b : ℤ)
      exact Int.ofNat_dvd.mp hz
    exact hb (dvd_trans hdvd hdiv)

theorem isPIntegral_inv_natCast {p : ℕ} (hp : p.Prime) {n : ℕ}
    (hn : ¬ p ∣ n) : IsPIntegral p ((n : ℚ)⁻¹) := by
  simpa [one_div] using isPIntegral_div_of_not_dvd hp (a := 1) hn

theorem isPIntegral_iff_padicValRat_nonneg {p : ℕ} [Fact p.Prime] {x : ℚ} :
    IsPIntegral p x ↔ 0 ≤ padicValRat p x := by
  have hp : p.Prime := Fact.out
  rw [padicValRat_def]
  have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
  constructor
  · intro hI
    have hden0 : padicValNat p x.den = 0 := padicValNat.eq_zero_of_not_dvd hI
    simp [hden0]
  · intro hnn
    unfold IsPIntegral
    intro hdvd
    have hden_pos : 0 < padicValNat p x.den :=
      one_le_padicValNat_of_dvd x.den_nz hdvd
    have hnum_not_dvd : ¬ p ∣ x.num.natAbs := by
      intro hnd
      have hp1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hnd hdvd
      exact hp.not_dvd_one hp1
    have hnum0 : padicValInt p x.num = 0 := by
      unfold padicValInt
      exact padicValNat.eq_zero_of_not_dvd hnum_not_dvd
    omega

theorem isPIntegral_div_p_iff {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    IsPIntegral p (x / (p : ℚ)) ↔ 1 ≤ padicValRat p x := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [isPIntegral_iff_padicValRat_nonneg, padicValRat.div hx hp0, padicValRat.self hp.one_lt]
  omega

theorem isPIntegral_div_p_of_zero (p : ℕ) (hp : p.Prime) :
    IsPIntegral p ((0 : ℚ) / (p : ℚ)) := by
  simpa using isPIntegral_zero p hp

/-! ### Properties of `pValFloor` -/

theorem pValFloor_zero (p v : ℕ) : pValFloor p v 0 = 0 := by
  simp [pValFloor]

theorem padicValNat_factorial_mono (p : ℕ) [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) :
    padicValNat p (Nat.factorial m) ≤ padicValNat p (Nat.factorial n) :=
  (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mp
    (dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial hmn))

theorem pValFloor_strictAnti (p : ℕ) [Fact p.Prime] (v : ℕ) : StrictAnti (pValFloor p v) := by
  intro m n hmn
  unfold pValFloor
  have hfac : padicValNat p (Nat.factorial m) ≤ padicValNat p (Nat.factorial n) :=
    padicValNat_factorial_mono p (le_of_lt hmn)
  have hlin : m * (v + 1) < n * (v + 1) :=
    Nat.mul_lt_mul_of_pos_right hmn (Nat.succ_pos v)
  have hsum : m * (v + 1) + padicValNat p (Nat.factorial m) <
      n * (v + 1) + padicValNat p (Nat.factorial n) := by omega
  exact Int.neg_lt_neg (Int.ofNat_lt.mpr hsum)

theorem pValFloor_anti (p : ℕ) [Fact p.Prime] (v : ℕ) : Antitone (pValFloor p v) :=
  (pValFloor_strictAnti p v).antitone

theorem padicValNat_factorial_superadd {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    padicValNat p (Nat.factorial a) + padicValNat p (Nat.factorial b) ≤
      padicValNat p (Nat.factorial (a + b)) := by
  have hdvd : Nat.factorial a * Nat.factorial b ∣ Nat.factorial (a + b) := by
    have hch := Nat.add_choose_mul_factorial_mul_factorial a b
    refine ⟨Nat.choose (a + b) b, ?_⟩
    linarith
  have hne : Nat.factorial (a + b) ≠ 0 := Nat.factorial_ne_zero (a + b)
  have hmul : padicValNat p (Nat.factorial a * Nat.factorial b) ≤
      padicValNat p (Nat.factorial (a + b)) :=
    (padicValNat_dvd_iff_le hne).mp (dvd_trans pow_padicValNat_dvd hdvd)
  rwa [padicValNat.mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)] at hmul

theorem pValFloor_superadd {p : ℕ} [Fact p.Prime] (v a b : ℕ) :
    pValFloor p v (a + b) ≤ pValFloor p v a + pValFloor p v b := by
  unfold pValFloor
  have hfac := padicValNat_factorial_superadd (p := p) a b
  have hlin : (a + b) * (v + 1) = a * (v + 1) + b * (v + 1) := add_mul a b (v + 1)
  have hsum : (a * (v + 1) + padicValNat p (Nat.factorial a)) +
      (b * (v + 1) + padicValNat p (Nat.factorial b)) ≤
      (a + b) * (v + 1) + padicValNat p (Nat.factorial (a + b)) := by omega
  have hz : ((a * (v + 1) + padicValNat p (Nat.factorial a) : ℕ) : ℤ) +
      ((b * (v + 1) + padicValNat p (Nat.factorial b) : ℕ) : ℤ) ≤
      (((a + b) * (v + 1) + padicValNat p (Nat.factorial (a + b)) : ℕ) : ℤ) := by
    exact_mod_cast hsum
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hz ⊢
  linarith

theorem pValFloor_sub_pred {p : ℕ} [Fact p.Prime] (v : ℕ) {n : ℕ} (hn : 0 < n) :
    pValFloor p v (n - 1) - pValFloor p v n = ((v + 1 + padicValNat p n : ℕ) : ℤ) := by
  unfold pValFloor
  have hfac : Nat.factorial n = n * Nat.factorial (n - 1) :=
    (Nat.mul_factorial_pred (Nat.ne_of_gt hn)).symm
  have hv : padicValNat p (Nat.factorial n) =
      padicValNat p n + padicValNat p (Nat.factorial (n - 1)) := by
    rw [hfac, padicValNat.mul (Nat.ne_of_gt hn) (Nat.factorial_ne_zero (n - 1))]
  have hmul : n * (v + 1) = (n - 1) * (v + 1) + (v + 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.succ_mul]
  have hnat : n * (v + 1) + padicValNat p (Nat.factorial n) =
      ((n - 1) * (v + 1) + padicValNat p (Nat.factorial (n - 1))) + (v + 1 + padicValNat p n) := by
    omega
  have hz : ((n * (v + 1) + padicValNat p (Nat.factorial n) : ℕ) : ℤ) =
      (((n - 1) * (v + 1) + padicValNat p (Nat.factorial (n - 1)) : ℕ) : ℤ) +
        ((v + 1 + padicValNat p n : ℕ) : ℤ) := by
    exact_mod_cast hnat
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hz ⊢
  linarith

end PermRootParity
