module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Trunc
public import PermRootParity.Defs

/-!
# Formal Exponential Algebra, Dwork's Lemma, and the Artin–Hasse Exponential

Formal power series ODE uniqueness and exponential algebra over `ℚ`, Dwork's Lemma for all
primes `p` (including `p = 2`), `p`-integrality of the Artin–Hasse exponential `E_p(X)`, and
the exact `p`-adic valuation of the coefficients of `E_p(X)^β` for `β = ε / (u * p^(v + 1))`.
-/

set_option autoImplicit false

@[expose] public section

namespace PermRootParity

open scoped BigOperators
open PowerSeries

/-! ### Formal ODE uniqueness and `formalExp` algebra -/

theorem powerSeries_eq_of_derivative_eq_mul {A F G : PowerSeries ℚ}
    (hF0 : PowerSeries.constantCoeff F = 1) (hG0 : PowerSeries.constantCoeff G = 1)
    (hF : PowerSeries.derivative F = A * F) (hG : PowerSeries.derivative G = A * G) :
    F = G := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hF0.trans hG0.symm
    | succ m =>
      have hF' := congrArg (PowerSeries.coeff m) hF
      have hG' := congrArg (PowerSeries.coeff m) hG
      simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hF' hG'
      have hsum :
          ∑ ij ∈ Finset.antidiagonal m, PowerSeries.coeff ij.1 A * PowerSeries.coeff ij.2 F =
            ∑ ij ∈ Finset.antidiagonal m, PowerSeries.coeff ij.1 A * PowerSeries.coeff ij.2 G := by
        apply Finset.sum_congr rfl
        intro ij hij
        have hj : ij.2 < m + 1 := by
          have := Finset.mem_antidiagonal.mp hij
          omega
        rw [ih ij.2 hj]
      have hmul :
          PowerSeries.coeff (m + 1) F * ((m : ℚ) + 1) =
            PowerSeries.coeff (m + 1) G * ((m : ℚ) + 1) := by
        linarith
      exact mul_right_cancel₀ (by positivity : ((m : ℚ) + 1) ≠ 0) hmul

/-- Formal exponential `exp(A(X))` defined by substitution into `PowerSeries.exp ℚ`. -/
noncomputable def formalExp (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.subst A (PowerSeries.exp ℚ)

private theorem constantCoeff_subst_of_constantCoeff_zero {A F : PowerSeries ℚ}
    (hA : PowerSeries.constantCoeff A = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst A F) = PowerSeries.constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hA)]
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · intro d hd
    have hpow : PowerSeries.coeff 0 (A ^ d) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hA, zero_pow hd]
    simp [hpow]

theorem constantCoeff_formalExp {A : PowerSeries ℚ} (hA : PowerSeries.constantCoeff A = 0) :
    PowerSeries.constantCoeff (formalExp A) = 1 := by
  rw [formalExp, constantCoeff_subst_of_constantCoeff_zero hA, PowerSeries.constantCoeff_exp]

theorem derivative_formalExp {A : PowerSeries ℚ} (hA : PowerSeries.constantCoeff A = 0) :
    PowerSeries.derivative (formalExp A) = PowerSeries.derivative A * formalExp A := by
  unfold formalExp
  rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hA),
    PowerSeries.derivative_exp, mul_comm]

theorem formalExp_zero : formalExp 0 = 1 := by
  apply powerSeries_eq_of_derivative_eq_mul (A := 0)
  · exact constantCoeff_formalExp (by simp)
  · simp
  · rw [derivative_formalExp (by simp)]
    simp
  · simp

theorem formalExp_add {A B : PowerSeries ℚ}
    (hA : PowerSeries.constantCoeff A = 0) (hB : PowerSeries.constantCoeff B = 0) :
    formalExp (A + B) = formalExp A * formalExp B := by
  have hAB : PowerSeries.constantCoeff (A + B) = 0 := by simp [hA, hB]
  apply powerSeries_eq_of_derivative_eq_mul
    (A := PowerSeries.derivative A + PowerSeries.derivative B)
  · exact constantCoeff_formalExp hAB
  · simp [constantCoeff_formalExp hA, constantCoeff_formalExp hB]
  · rw [derivative_formalExp hAB, map_add]
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      derivative_formalExp hA, derivative_formalExp hB]
    ring

theorem formalExp_sum {ι : Type*} (s : Finset ι) (A : ι → PowerSeries ℚ)
    (hA : ∀ i ∈ s, PowerSeries.constantCoeff (A i) = 0) :
    formalExp (∑ i ∈ s, A i) = ∏ i ∈ s, formalExp (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formalExp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : PowerSeries.constantCoeff (A a) = 0 := hA a (Finset.mem_insert_self a s)
    have hs0 : PowerSeries.constantCoeff (∑ i ∈ s, A i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => hA i (Finset.mem_insert_of_mem hi)
    rw [formalExp_add ha0 hs0, ih fun i hi => hA i (Finset.mem_insert_of_mem hi)]

theorem formalExp_pow {A : PowerSeries ℚ} (hA : PowerSeries.constantCoeff A = 0) (m : ℕ) :
    formalExp A ^ m = formalExp ((m : ℚ) • A) := by
  induction m with
  | zero => simp [formalExp_zero]
  | succ m ih =>
    have hm0 : PowerSeries.constantCoeff ((m : ℚ) • A) = 0 := by simp [hA]
    rw [pow_succ, ih, ← formalExp_add hm0 hA]
    congr 1
    rw [Nat.cast_succ, add_smul, one_smul]

theorem formalExp_expand {d : ℕ} (hd : d ≠ 0) {A : PowerSeries ℚ}
    (hA : PowerSeries.constantCoeff A = 0) :
    formalExp (PowerSeries.expand d hd A) = PowerSeries.expand d hd (formalExp A) := by
  unfold formalExp
  exact (PowerSeries.expand_subst d hd
    (PowerSeries.HasSubst.of_constantCoeff_zero' hA) (PowerSeries.exp ℚ)).symm

private theorem mul_choose_succ_rat (α : ℚ) (k : ℕ) :
    ((k : ℚ) + 1) * Ring.choose α (k + 1) = (α - (k : ℚ)) * Ring.choose α k := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose α (k + 1)
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose α k
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, h0] at h1
  simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h1
  have hfac : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1' : (Nat.factorial k : ℚ) * (((k : ℚ) + 1) * Ring.choose α (k + 1)) =
      (Nat.factorial k : ℚ) * ((α - (k : ℚ)) * Ring.choose α k) := by
    linarith
  exact mul_left_cancel₀ hfac h1'

private theorem one_add_X_mul_derivative_binomialSeries (α : ℚ) :
    (1 + (PowerSeries.X : PowerSeries ℚ)) *
        PowerSeries.derivative (PowerSeries.binomialSeries ℚ α) =
      α • PowerSeries.binomialSeries ℚ α := by
  ext n
  rw [add_mul, one_mul, map_add, map_smul, smul_eq_mul]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_derivative, PowerSeries.binomialSeries_coeff]
  | succ m =>
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative]
    simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Nat.cast_succ]
    have hrec := mul_choose_succ_rat α (m + 1)
    simp only [Nat.cast_succ] at hrec
    linarith

theorem formalExp_smul_eq_binomialSeries (α : ℚ) {A : PowerSeries ℚ}
    (hA : PowerSeries.constantCoeff A = 0) :
    formalExp (α • A) = PowerSeries.subst (formalExp A - 1) (PowerSeries.binomialSeries ℚ α) := by
  set Y : PowerSeries ℚ := formalExp A - 1
  have hY0 : PowerSeries.constantCoeff Y = 0 := by
    simp [Y, constantCoeff_formalExp hA]
  have hY : PowerSeries.HasSubst Y := PowerSeries.HasSubst.of_constantCoeff_zero' hY0
  have hode := congrArg (PowerSeries.subst Y) (one_add_X_mul_derivative_binomialSeries α)
  rw [PowerSeries.subst_mul hY, PowerSeries.subst_add hY,
    show PowerSeries.subst Y (1 : PowerSeries ℚ) = 1 from by
      rw [← PowerSeries.coe_substAlgHom hY, map_one],
    PowerSeries.subst_X hY, PowerSeries.subst_smul hY] at hode
  have h1Y : (1 : PowerSeries ℚ) + Y = formalExp A := by simp [Y]
  rw [h1Y] at hode
  have hderivY : PowerSeries.derivative Y = PowerSeries.derivative A * formalExp A := by
    simp [Y, map_sub, derivative_formalExp hA]
  have hmul := congrArg (· * PowerSeries.derivative Y) hode
  rw [mul_assoc, ← PowerSeries.derivative_subst hY, hderivY] at hmul
  have hsmul :
      (α • PowerSeries.subst Y (PowerSeries.binomialSeries ℚ α)) *
          (PowerSeries.derivative A * formalExp A) =
        formalExp A *
          (PowerSeries.derivative (α • A) *
            PowerSeries.subst Y (PowerSeries.binomialSeries ℚ α)) := by
    rw [Derivation.map_smul]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    congr 1
    ring
  rw [hsmul] at hmul
  have hu : IsUnit (formalExp A) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_formalExp hA]; exact isUnit_one)
  have hderivG :
      PowerSeries.derivative (PowerSeries.subst Y (PowerSeries.binomialSeries ℚ α)) =
        PowerSeries.derivative (α • A) *
          PowerSeries.subst Y (PowerSeries.binomialSeries ℚ α) :=
    hu.mul_left_cancel hmul
  have hαA0 : PowerSeries.constantCoeff (α • A) = 0 := by simp [hA]
  apply powerSeries_eq_of_derivative_eq_mul (A := PowerSeries.derivative (α • A))
  · exact constantCoeff_formalExp hαA0
  · rw [constantCoeff_subst_of_constantCoeff_zero hY0,
      PowerSeries.binomialSeries_constantCoeff]
  · exact derivative_formalExp hαA0
  · exact hderivG

/-! ### Dwork's Lemma for all primes -/

private theorem coeff_pow_eq_p_mul_coeff_add_trunc_pow {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    {A : PowerSeries ℚ} (hA0 : PowerSeries.constantCoeff A = 1) :
    PowerSeries.coeff n (A ^ p) =
      (p : ℚ) * PowerSeries.coeff n A + ((PowerSeries.trunc n A) ^ p).coeff n := by
  set P : Polynomial ℚ := PowerSeries.trunc n A
  set S : PowerSeries ℚ := PowerSeries.mk fun i => PowerSeries.coeff (i + n) A
  have hsplit : A = S * (PowerSeries.X : PowerSeries ℚ) ^ n + (P : PowerSeries ℚ) :=
    PowerSeries.eq_shift_mul_X_pow_add_trunc n A
  have hpow : A ^ p = ∑ k ∈ Finset.range (p + 1),
      (S * (PowerSeries.X : PowerSeries ℚ) ^ n) ^ k * (P : PowerSeries ℚ) ^ (p - k) *
        (p.choose k : PowerSeries ℚ) := by
    rw [hsplit, add_pow]
  rw [hpow, map_sum]
  have htail : ∀ k ∈ Finset.range (p + 1), 2 ≤ k →
      PowerSeries.coeff n ((S * (PowerSeries.X : PowerSeries ℚ) ^ n) ^ k *
        (P : PowerSeries ℚ) ^ (p - k) * (p.choose k : PowerSeries ℚ)) = 0 := by
    intro k _ hk
    have hrew : (S * (PowerSeries.X : PowerSeries ℚ) ^ n) ^ k *
        (P : PowerSeries ℚ) ^ (p - k) * (p.choose k : PowerSeries ℚ) =
        (S ^ k * (P : PowerSeries ℚ) ^ (p - k) * (p.choose k : PowerSeries ℚ)) *
          (PowerSeries.X : PowerSeries ℚ) ^ (n * k) := by
      rw [mul_pow, ← pow_mul]
      ring
    rw [hrew, PowerSeries.coeff_mul_X_pow', ite_eq_right]
    nlinarith
  have hsum_split :
      ∑ k ∈ Finset.range (p + 1),
        PowerSeries.coeff n ((S * (PowerSeries.X : PowerSeries ℚ) ^ n) ^ k *
          (P : PowerSeries ℚ) ^ (p - k) * (p.choose k : PowerSeries ℚ)) =
      PowerSeries.coeff n ((P : PowerSeries ℚ) ^ p) +
        PowerSeries.coeff n ((S * (PowerSeries.X : PowerSeries ℚ) ^ n) ^ 1 *
          (P : PowerSeries ℚ) ^ (p - 1) * (p.choose 1 : PowerSeries ℚ)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hzero :
        ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff n ((S * (PowerSeries.X : PowerSeries ℚ) ^ n) ^ (k + 1 + 1) *
            (P : PowerSeries ℚ) ^ (m + 2 - (k + 1 + 1)) *
            ((m + 2).choose (k + 1 + 1) : PowerSeries ℚ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk_mem : k + 2 ∈ Finset.range (m + 2 + 1) := by
        rw [Finset.mem_range] at hk ⊢
        omega
      exact htail (k + 2) hk_mem (by omega)
    rw [hzero, zero_add]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      zero_add, add_comm]
  rw [hsum_split]
  have hterm0 : PowerSeries.coeff n ((P : PowerSeries ℚ) ^ p) = (P ^ p).coeff n := by
    rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
  have hP0 : PowerSeries.constantCoeff (P : PowerSeries ℚ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
      PowerSeries.coeff_trunc, ite_eq_left (by omega : 0 < n), PowerSeries.coeff_zero_eq_constantCoeff,
      hA0]
  have hS0 : PowerSeries.constantCoeff S = PowerSeries.coeff n A := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [S]
  have hterm1 :
      PowerSeries.coeff n ((S * (PowerSeries.X : PowerSeries ℚ) ^ n) ^ 1 *
        (P : PowerSeries ℚ) ^ (p - 1) * (p.choose 1 : PowerSeries ℚ)) =
      (p : ℚ) * PowerSeries.coeff n A := by
    have hrew : (S * (PowerSeries.X : PowerSeries ℚ) ^ n) ^ 1 *
        (P : PowerSeries ℚ) ^ (p - 1) * (p.choose 1 : PowerSeries ℚ) =
        ((p : PowerSeries ℚ) * S * (P : PowerSeries ℚ) ^ (p - 1)) *
          (PowerSeries.X : PowerSeries ℚ) ^ n := by
      rw [pow_one, Nat.choose_one_right]
      ring
    rw [hrew, PowerSeries.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff]
    simp [hS0, hP0]
  rw [hterm0, hterm1, add_comm]

private theorem isPIntegral_poly_pow_sub_expand_div_p {p : ℕ} (hp : p.Prime)
    (P : Polynomial ℚ) (hP : ∀ k, IsPIntegral p (P.coeff k)) (n : ℕ) :
    IsPIntegral p (((P ^ p).coeff n - (Polynomial.expand ℚ p P).coeff n) / (p : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  let D : ℕ := ∏ k ∈ P.support, (P.coeff k).den
  have hD_not_dvd : ¬ p ∣ D := by
    intro hdvd
    rw [hp.prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨k, _, hk⟩
    exact hP k hk
  have hD_ne : (D : ℚ) ≠ 0 := by
    have hD0 : D ≠ 0 := fun h => hD_not_dvd (h ▸ dvd_zero p)
    exact Nat.cast_ne_zero.mpr hD0
  let Q : Polynomial ℤ :=
    ∑ k ∈ P.support,
      Polynomial.monomial k ((P.coeff k).num * ((D / (P.coeff k).den : ℕ) : ℤ))
  have hQ_map : Q.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * P := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, eq_intCast]
    by_cases hk : k ∈ P.support
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
        have hdvd : (P.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
        have hden_ne : ((P.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff k).den_nz
        have hmul_div : ((D / (P.coeff k).den : ℕ) : ℚ) * ((P.coeff k).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        calc
          ((P.coeff k).num : ℚ) * ((D / (P.coeff k).den : ℕ) : ℚ)
              = (((P.coeff k).num : ℚ) / ((P.coeff k).den : ℚ)) *
                  (((D / (P.coeff k).den : ℕ) : ℚ) * ((P.coeff k).den : ℚ)) := by
                field_simp [hden_ne]
          _ = P.coeff k * (D : ℚ) := by rw [Rat.num_div_den, hmul_div]
          _ = (D : ℚ) * P.coeff k := mul_comm _ _
      · intro j _ hjk
        rw [ite_eq_right hjk]
      · intro h
        exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · have hPk : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        simp [hPk]
      · intro j hj
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        rw [ite_eq_right hjk]
  have hmod : (Q ^ p - Polynomial.expand ℤ p Q).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_expand]
    have hfrob := Polynomial.map_frobenius_expand (R := ZMod p) (p := p)
      (Q.map (Int.castRingHom (ZMod p)))
    rw [ZMod.frobenius_zmod p, Polynomial.map_id] at hfrob
    rw [hfrob, sub_self]
  have hmod_coeff := congrArg (fun f : Polynomial (ZMod p) => f.coeff n) hmod
  simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_zero,
    eq_intCast] at hmod_coeff
  have hcdvd : (p : ℤ) ∣ ((Q ^ p).coeff n - (Polynomial.expand ℤ p Q).coeff n) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod_coeff
  rcases hcdvd with ⟨c, hc⟩
  have hQp_coeff : (((Q ^ p).coeff n : ℤ) : ℚ) = (D : ℚ) ^ p * (P ^ p).coeff n := by
    have h : (Q ^ p).map (Int.castRingHom ℚ) = Polynomial.C ((D : ℚ) ^ p) * P ^ p := by
      rw [Polynomial.map_pow, hQ_map, mul_pow, ← map_pow]
    have hn := congrArg (fun f : Polynomial ℚ => f.coeff n) h
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hn
    exact hn
  have hQexp_coeff :
      (((Polynomial.expand ℤ p Q).coeff n : ℤ) : ℚ) =
        (D : ℚ) * (Polynomial.expand ℚ p P).coeff n := by
    have h : (Polynomial.expand ℤ p Q).map (Int.castRingHom ℚ) =
        Polynomial.C (D : ℚ) * Polynomial.expand ℚ p P := by
      rw [Polynomial.map_expand, hQ_map, map_mul, Polynomial.expand_C]
    have hn := congrArg (fun f : Polynomial ℚ => f.coeff n) h
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hn
    exact hn
  have hQdiff_rat :
      (D : ℚ) ^ p * (P ^ p).coeff n - (D : ℚ) * (Polynomial.expand ℚ p P).coeff n =
        (p : ℚ) * (c : ℚ) := by
    have hc' : ((((Q ^ p).coeff n - (Polynomial.expand ℤ p Q).coeff n : ℤ) : ℚ)) =
        (p : ℚ) * (c : ℚ) := by
      exact_mod_cast hc
    rw [Int.cast_sub, hQp_coeff, hQexp_coeff] at hc'
    exact hc'
  have hfermat_zmod : (((D : ℤ) ^ p - (D : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.pow_card, sub_self]
  have hDdvd : (p : ℤ) ∣ ((D : ℤ) ^ p - (D : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hfermat_zmod
  rcases hDdvd with ⟨d, hd⟩
  have hDdiff_rat : (D : ℚ) ^ p - (D : ℚ) = (p : ℚ) * (d : ℚ) := by
    exact_mod_cast hd
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hDp_ne : (D : ℚ) ^ p ≠ 0 := pow_ne_zero p hD_ne
  have heq_rat :
      ((P ^ p).coeff n - (Polynomial.expand ℚ p P).coeff n) / (p : ℚ) =
        (((D ^ p : ℕ) : ℚ)⁻¹) * ((c : ℚ) - (d : ℚ) * (Polynomial.expand ℚ p P).coeff n) := by
    have hlin :
        (D : ℚ) ^ p * ((P ^ p).coeff n - (Polynomial.expand ℚ p P).coeff n) =
          (p : ℚ) * ((c : ℚ) - (d : ℚ) * (Polynomial.expand ℚ p P).coeff n) := by
      calc
        (D : ℚ) ^ p * ((P ^ p).coeff n - (Polynomial.expand ℚ p P).coeff n)
            = ((D : ℚ) ^ p * (P ^ p).coeff n - (D : ℚ) * (Polynomial.expand ℚ p P).coeff n) -
                ((D : ℚ) ^ p - (D : ℚ)) * (Polynomial.expand ℚ p P).coeff n := by ring
        _ = (p : ℚ) * (c : ℚ) - (p : ℚ) * (d : ℚ) * (Polynomial.expand ℚ p P).coeff n := by
              rw [hQdiff_rat, hDdiff_rat]
        _ = (p : ℚ) * ((c : ℚ) - (d : ℚ) * (Polynomial.expand ℚ p P).coeff n) := by ring
    rw [Nat.cast_pow]
    field_simp [hp_ne, hDp_ne]
    linarith
  rw [heq_rat]
  have hDp_not_dvd : ¬ p ∣ D ^ p := fun h => hD_not_dvd (hp.prime.dvd_of_dvd_pow h)
  have hexp_int : IsPIntegral p ((Polynomial.expand ℚ p P).coeff n) := by
    rw [Polynomial.coeff_expand hp.pos]
    split_ifs
    · exact hP (n / p)
    · exact isPIntegral_zero p hp
  exact (isPIntegral_inv_natCast hp hDp_not_dvd).mul hp
    ((isPIntegral_intCast p hp c).sub hp ((isPIntegral_intCast p hp d).mul hp hexp_int))

theorem isPIntegral_of_dwork {p : ℕ} (hp : p.Prime) {A B : PowerSeries ℚ}
    (hA0 : PowerSeries.constantCoeff A = 1)
    (hB0 : PowerSeries.constantCoeff B = 1)
    (hB : ∀ n, 1 ≤ n → IsPIntegral p (PowerSeries.coeff n B / (p : ℚ)))
    (heq : A ^ p = PowerSeries.expand p hp.ne_zero A * B) :
    ∀ n, IsPIntegral p (PowerSeries.coeff n A) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hA0]
      exact isPIntegral_one p hp
    | succ m =>
      set n := m + 1
      have hn : 1 ≤ n := Nat.succ_pos m
      set P : Polynomial ℚ := PowerSeries.trunc n A
      have hP : ∀ k, IsPIntegral p (P.coeff k) := by
        intro k
        rw [PowerSeries.coeff_trunc]
        split_ifs with hk
        · exact ih k hk
        · exact isPIntegral_zero p hp
      have hpow_n := coeff_pow_eq_p_mul_coeff_add_trunc_pow hp.two_le hn hA0
      have hrhs_n : PowerSeries.coeff n (A ^ p) =
          PowerSeries.coeff n (PowerSeries.expand p hp.ne_zero A * B) :=
        congrArg (PowerSeries.coeff n) heq
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hrhs_n
      have hsplit_sum :
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k (PowerSeries.expand p hp.ne_zero A) *
              PowerSeries.coeff (n - k) B =
          PowerSeries.coeff n (PowerSeries.expand p hp.ne_zero A) * PowerSeries.coeff 0 B +
            ∑ k ∈ Finset.range n,
              PowerSeries.coeff k (PowerSeries.expand p hp.ne_zero A) *
                PowerSeries.coeff (n - k) B := by
        rw [Finset.sum_range_succ, Nat.sub_self, add_comm]
      rw [hsplit_sum] at hrhs_n
      have hB_zero : PowerSeries.coeff 0 B = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hB0]
      have hexp_eq_P :
          PowerSeries.coeff n (PowerSeries.expand p hp.ne_zero A) =
            (Polynomial.expand ℚ p P).coeff n := by
        rw [PowerSeries.coeff_expand, Polynomial.coeff_expand hp.pos]
        split_ifs with hdiv
        · rw [PowerSeries.coeff_trunc, ite_eq_left (Nat.div_lt_self hn hp.one_lt)]
        · rfl
      rw [hB_zero, mul_one, hexp_eq_P] at hrhs_n
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hcoeff_eq :
          PowerSeries.coeff n A =
            -(((P ^ p).coeff n - (Polynomial.expand ℚ p P).coeff n) / (p : ℚ)) +
              ∑ k ∈ Finset.range n,
                PowerSeries.coeff k (PowerSeries.expand p hp.ne_zero A) *
                  (PowerSeries.coeff (n - k) B / (p : ℚ)) := by
        have hmul_p :
            (p : ℚ) * PowerSeries.coeff n A =
              (p : ℚ) * (-(((P ^ p).coeff n - (Polynomial.expand ℚ p P).coeff n) / (p : ℚ)) +
                ∑ k ∈ Finset.range n,
                  PowerSeries.coeff k (PowerSeries.expand p hp.ne_zero A) *
                    (PowerSeries.coeff (n - k) B / (p : ℚ))) := by
          rw [mul_add, Finset.mul_sum]
          have hsum_eq :
              ∑ k ∈ Finset.range n,
                (p : ℚ) * (PowerSeries.coeff k (PowerSeries.expand p hp.ne_zero A) *
                  (PowerSeries.coeff (n - k) B / (p : ℚ))) =
              ∑ k ∈ Finset.range n,
                PowerSeries.coeff k (PowerSeries.expand p hp.ne_zero A) *
                  PowerSeries.coeff (n - k) B := by
            apply Finset.sum_congr rfl
            intro k _
            field_simp [hp_ne]
          rw [hsum_eq]
          have hfirst :
              (p : ℚ) * -(((P ^ p).coeff n - (Polynomial.expand ℚ p P).coeff n) / (p : ℚ)) =
                (Polynomial.expand ℚ p P).coeff n - (P ^ p).coeff n := by
            field_simp [hp_ne]
            ring
          rw [hfirst]
          linarith
        exact mul_left_cancel₀ hp_ne hmul_p
      rw [hcoeff_eq]
      apply IsPIntegral.add hp
      · exact (isPIntegral_poly_pow_sub_expand_div_p hp P hP n).neg
      · apply isPIntegral_sum hp
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        have hexp_k : IsPIntegral p (PowerSeries.coeff k (PowerSeries.expand p hp.ne_zero A)) := by
          rw [PowerSeries.coeff_expand]
          split_ifs
          · exact ih (k / p) (lt_of_le_of_lt (Nat.div_le_self k p) hkn)
          · exact isPIntegral_zero p hp
        exact hexp_k.mul hp (hB (n - k) (by omega))

/-! ### Closure of `1 + p X ℤ_(p)⟦X⟧` and exponential factors -/

theorem isPIntegral_div_p_mul {p : ℕ} (hp : p.Prime) {B₁ B₂ : PowerSeries ℚ}
    (h10 : PowerSeries.constantCoeff B₁ = 1) (h20 : PowerSeries.constantCoeff B₂ = 1)
    (h1 : ∀ n, 1 ≤ n → IsPIntegral p (PowerSeries.coeff n B₁ / (p : ℚ)))
    (h2 : ∀ n, 1 ≤ n → IsPIntegral p (PowerSeries.coeff n B₂ / (p : ℚ))) :
    ∀ n, 1 ≤ n → IsPIntegral p (PowerSeries.coeff n (B₁ * B₂) / (p : ℚ)) := by
  intro n hn
  rw [PowerSeries.coeff_mul, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  apply isPIntegral_sum hp
  intro ij hij
  have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  rcases ij with ⟨i, j⟩
  dsimp only at hsum ⊢
  by_cases hi : i = 0
  · subst hi
    have hj : 1 ≤ j := by omega
    rw [PowerSeries.coeff_zero_eq_constantCoeff, h10, one_mul]
    exact h2 j hj
  · by_cases hj : j = 0
    · subst hj
      have hi1 : 1 ≤ i := by omega
      rw [PowerSeries.coeff_zero_eq_constantCoeff, h20, mul_one]
      exact h1 i hi1
    · have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hrew :
          PowerSeries.coeff i B₁ * PowerSeries.coeff j B₂ / (p : ℚ) =
            (p : ℚ) * (PowerSeries.coeff i B₁ / (p : ℚ)) * (PowerSeries.coeff j B₂ / (p : ℚ)) := by
        field_simp [hp_ne]
      rw [hrew]
      exact ((isPIntegral_natCast p hp p).mul hp (h1 i (Nat.pos_of_ne_zero hi))).mul hp
        (h2 j (Nat.pos_of_ne_zero hj))

theorem isPIntegral_div_p_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (B : ι → PowerSeries ℚ)
    (h0 : ∀ i ∈ s, PowerSeries.constantCoeff (B i) = 1)
    (hB : ∀ i ∈ s, ∀ n, 1 ≤ n → IsPIntegral p (PowerSeries.coeff n (B i) / (p : ℚ))) :
    PowerSeries.constantCoeff (∏ i ∈ s, B i) = 1 ∧
      ∀ n, 1 ≤ n → IsPIntegral p (PowerSeries.coeff n (∏ i ∈ s, B i) / (p : ℚ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    intro n hn
    rw [Finset.prod_empty, PowerSeries.coeff_one, ite_eq_right (by omega)]
    exact isPIntegral_div_p_of_zero p hp
  | insert a s ha ih =>
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hB i (Finset.mem_insert_of_mem hi))
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have haB := hB a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha]
    refine ⟨by simp [ha0, hih.1], ?_⟩
    exact isPIntegral_div_p_mul hp ha0 hih.1 haB hih.2

theorem padicValNat_factorial_lt {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    padicValNat p (Nat.factorial n) < n :=
  padicValNat_factorial_lt_of_ne_zero p (Nat.ne_of_gt hn)

theorem isPIntegral_formalExp_p_smul_X_pow {p : ℕ} (hp : p.Prime) {α : ℚ}
    (hα : IsPIntegral p α) {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.constantCoeff
        (formalExp ((α * (p : ℚ)) • (PowerSeries.X : PowerSeries ℚ) ^ d)) = 1 ∧
      ∀ n, 1 ≤ n →
        IsPIntegral p
          (PowerSeries.coeff n
            (formalExp ((α * (p : ℚ)) • (PowerSeries.X : PowerSeries ℚ) ^ d)) / (p : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hd0 : d ≠ 0 := by omega
  have hconst0 : PowerSeries.constantCoeff ((α * (p : ℚ)) • (PowerSeries.X : PowerSeries ℚ) ^ d) = 0 := by
    simp [zero_pow hd0]
  refine ⟨constantCoeff_formalExp hconst0, ?_⟩
  intro n hn
  unfold formalExp
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hconst0)]
  by_cases hdiv : d ∣ n
  · rcases hdiv with ⟨k, rfl⟩
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · omega
      · exact hkpos
    rw [finsum_eq_single _ k]
    · simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
        smul_pow, ← pow_mul, PowerSeries.coeff_X_pow_self, map_smul, mul_one]
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hfac_ne : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hrew :
          (1 / (Nat.factorial k : ℚ)) * (α * (p : ℚ)) ^ k / (p : ℚ) =
            α ^ k * ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ)) := by
        rw [mul_pow]
        have hpk : (p : ℚ) ^ k = (p : ℚ) ^ (k - 1) * (p : ℚ) := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [hpk]
        field_simp [hp_ne, hfac_ne]
      rw [hrew]
      have hfrac_int : IsPIntegral p ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ)) := by
        rw [isPIntegral_iff_padicValRat_nonneg,
          padicValRat.div (pow_ne_zero (k - 1) hp_ne) hfac_ne,
          padicValRat.pow (p : ℚ), padicValRat.self hp.one_lt, mul_one, padicValRat.of_nat]
        have hlt : padicValNat p (Nat.factorial k) < k := padicValNat_factorial_lt hk
        omega
      exact (hα.pow hp k).mul hp hfrac_int
    · intro m hm
      simp only [smul_pow, ← pow_mul, map_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
      have hne : d * k ≠ d * m := fun h => hm (mul_left_cancel₀ hd0 h).symm
      rw [ite_eq_right hne, mul_zero, mul_zero]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    · exact isPIntegral_div_p_of_zero p hp
    · intro m
      simp only [smul_pow, ← pow_mul, map_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
      have hne : n ≠ d * m := fun h => hdiv ⟨m, h⟩
      rw [ite_eq_right hne, mul_zero, mul_zero]

/-! ### Artin–Hasse exponential and exact `binomialSeries` valuation -/

open Classical in
/-- The Artin–Hasse logarithm `∑_{j ≥ 0} X^{p^j} / p^j` in `ℚ⟦X⟧`. -/
noncomputable def artinHasseLog (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if ∃ j : ℕ, n = p ^ j then (1 : ℚ) / (n : ℚ) else 0

/-- The Artin–Hasse exponential `E_p(X) = exp(∑_{j ≥ 0} X^{p^j} / p^j)` in `ℚ⟦X⟧`. -/
noncomputable def artinHasse (p : ℕ) : PowerSeries ℚ :=
  formalExp (artinHasseLog p)

theorem constantCoeff_artinHasseLog {p : ℕ} (hp : p.Prime) :
    PowerSeries.constantCoeff (artinHasseLog p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, artinHasseLog, PowerSeries.coeff_mk, ite_eq_right]
  rintro ⟨j, hj⟩
  exact pow_ne_zero j hp.ne_zero hj.symm

theorem coeff_one_artinHasse {p : ℕ} (hp : p.Prime) :
    PowerSeries.coeff 1 (artinHasse p) = 1 := by
  unfold artinHasse
  have h0 := constantCoeff_artinHasseLog hp
  have hd := congrArg (PowerSeries.coeff 0) (derivative_formalExp h0)
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_formalExp h0,
    Nat.cast_zero, zero_add, mul_one] at hd
  rw [hd, artinHasseLog, PowerSeries.coeff_mk, ite_eq_left ⟨0, by simp⟩]
  norm_num

theorem p_smul_artinHasseLog_eq {p : ℕ} (hp : p.Prime) :
    (p : ℚ) • artinHasseLog p =
      PowerSeries.expand p hp.ne_zero (artinHasseLog p) + (p : ℚ) • PowerSeries.X := by
  ext n
  rw [map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul, PowerSeries.coeff_expand,
    PowerSeries.coeff_X]
  simp only [artinHasseLog, PowerSeries.coeff_mk]
  by_cases hn1 : n = 1
  · subst hn1
    rw [ite_eq_left ⟨0, by simp⟩, ite_eq_right hp.not_dvd_one, ite_eq_left rfl]
    norm_num
  · rw [ite_eq_right hn1, mul_zero, add_zero]
    by_cases hpow : ∃ j : ℕ, n = p ^ j
    · rcases hpow with ⟨j, rfl⟩
      cases j with
      | zero => exact absurd rfl hn1
      | succ k =>
        have hdiv : p ∣ p ^ (k + 1) := by
          rw [pow_succ']
          exact dvd_mul_right p (p ^ k)
        have hquot : p ^ (k + 1) / p = p ^ k := by
          rw [pow_succ']
          exact Nat.mul_div_cancel_left (p ^ k) hp.pos
        rw [ite_eq_left ⟨k + 1, rfl⟩, ite_eq_left hdiv, hquot, ite_eq_left ⟨k, rfl⟩]
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hpk_ne : ((p ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
        rw [pow_succ', Nat.cast_mul]
        field_simp [hp_ne, hpk_ne]
    · rw [ite_eq_right hpow, mul_zero]
      split_ifs with hdiv hq
      · exfalso
        rcases hq with ⟨k, hk⟩
        apply hpow
        refine ⟨k + 1, ?_⟩
        rw [pow_succ', ← hk, Nat.mul_div_cancel' hdiv]
      · rfl
      · rfl

theorem isPIntegral_artinHasse {p : ℕ} (hp : p.Prime) (n : ℕ) :
    IsPIntegral p (PowerSeries.coeff n (artinHasse p)) := by
  have hlog0 := constantCoeff_artinHasseLog hp
  have hB := isPIntegral_formalExp_p_smul_X_pow hp (α := 1) (isPIntegral_one p hp) (d := 1) le_rfl
  simp only [one_mul, pow_one] at hB
  have hA0 : PowerSeries.constantCoeff (artinHasse p) = 1 := constantCoeff_formalExp hlog0
  have heq : artinHasse p ^ p =
      PowerSeries.expand p hp.ne_zero (artinHasse p) * formalExp ((p : ℚ) • PowerSeries.X) := by
    rw [artinHasse, formalExp_pow hlog0 p, p_smul_artinHasseLog_eq hp,
      formalExp_add (by rw [PowerSeries.constantCoeff_expand, hlog0]) (by simp),
      formalExp_expand hp.ne_zero hlog0]
  exact isPIntegral_of_dwork hp hA0 hB.1 hB.2 heq n

private theorem coeff_pow_eq_zero_of_lt {Y : PowerSeries ℚ}
    (hY0 : PowerSeries.constantCoeff Y = 0) :
    ∀ {m n : ℕ}, n < m → PowerSeries.coeff n (Y ^ m) = 0 := by
  intro m
  induction m with
  | zero =>
    intro n hn
    omega
  | succ m ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have hsum := Finset.mem_antidiagonal.mp hij
    rcases ij with ⟨i, j⟩
    dsimp only at hsum ⊢
    by_cases hj : j = 0
    · subst hj
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hY0, mul_zero]
    · rw [ih (by omega : i < m), zero_mul]

private theorem coeff_pow_self {Y : PowerSeries ℚ}
    (hY0 : PowerSeries.constantCoeff Y = 0) (m : ℕ) :
    PowerSeries.coeff m (Y ^ m) = (PowerSeries.coeff 1 Y) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (m, 1)]
    · rw [ih, pow_succ]
    · intro ij hij hne
      have hsum := Finset.mem_antidiagonal.mp hij
      rcases ij with ⟨i, j⟩
      dsimp only at hsum ⊢
      by_cases hj0 : j = 0
      · subst hj0
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hY0, mul_zero]
      · have hj2 : 2 ≤ j := by
          by_contra hlt
          have hj1 : j = 1 := by omega
          have hi : i = m := by omega
          exact hne (Prod.ext hi hj1)
        rw [coeff_pow_eq_zero_of_lt hY0 (by omega : i < m), zero_mul]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr rfl)

private theorem isPIntegral_coeff_pow {p : ℕ} (hp : p.Prime) {Y : PowerSeries ℚ}
    (hY : ∀ k, IsPIntegral p (PowerSeries.coeff k Y)) :
    ∀ m k, IsPIntegral p (PowerSeries.coeff k (Y ^ m)) := by
  intro m
  induction m with
  | zero =>
    intro k
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact isPIntegral_one p hp
    · exact isPIntegral_zero p hp
  | succ m ih =>
    intro k
    rw [pow_succ, PowerSeries.coeff_mul]
    apply isPIntegral_sum hp
    intro ij _
    exact (ih ij.1).mul hp (hY ij.2)

theorem padicValRat_sum_gt_of_forall {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (b : ℤ)
    (hf : ∀ i ∈ s, f i = 0 ∨ b < padicValRat p (f i)) :
    (∑ i ∈ s, f i) = 0 ∨ b < padicValRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rcases hfa with hfa0 | hfa_lt
    · simpa [hfa0] using hfs
    · rcases hfs with hfs0 | hfs_lt
      · simpa [hfs0] using Or.inr hfa_lt
      · by_cases hsum0 : f a + ∑ i ∈ s, f i = 0
        · exact Or.inl hsum0
        · refine Or.inr ?_
          exact lt_of_lt_of_le (lt_min hfa_lt hfs_lt)
            (padicValRat.min_le_padicValRat_add hsum0)

private theorem padicValRat_coeff_binomialSeries {p : ℕ} [Fact p.Prime] {v : ℕ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) {u : ℕ} (hu : ¬ p ∣ u) (m : ℕ) :
    let β : ℚ := (ε : ℚ) / ((u : ℚ) * (p : ℚ) ^ (v + 1))
    PowerSeries.coeff m (PowerSeries.binomialSeries ℚ β) ≠ 0 ∧
      padicValRat p (PowerSeries.coeff m (PowerSeries.binomialSeries ℚ β)) = pValFloor p v m := by
  have hp : p.Prime := Fact.out
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero p)
  have hu_q : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  intro β
  induction m with
  | zero =>
    simp [PowerSeries.binomialSeries_coeff, pValFloor_zero]
  | succ m ih =>
    simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] at ih ⊢
    have hm1_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hrec : Ring.choose β (m + 1) = (β - (m : ℚ)) * Ring.choose β m / ((m : ℚ) + 1) := by
      have h := mul_choose_succ_rat β m
      field_simp [hm1_ne]
      linarith
    let num : ℤ := ε - (m : ℤ) * (u : ℤ) * (p : ℤ) ^ (v + 1)
    let den : ℕ := u * p ^ (v + 1)
    have hden0 : den ≠ 0 := mul_ne_zero hu0 (pow_ne_zero (v + 1) hp.ne_zero)
    have hden_q : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden0
    have hnot_dvd_num : ¬ (p : ℤ) ∣ num := by
      intro hdvd
      have hterm_dvd : (p : ℤ) ∣ (m : ℤ) * (u : ℤ) * (p : ℤ) ^ (v + 1) := by
        rw [pow_succ]
        exact ⟨(m : ℤ) * (u : ℤ) * (p : ℤ) ^ v, by ring⟩
      have hε_dvd : (p : ℤ) ∣ ε := by
        have hsum : (p : ℤ) ∣ num + (m : ℤ) * (u : ℤ) * (p : ℤ) ^ (v + 1) :=
          dvd_add hdvd hterm_dvd
        simpa [num] using hsum
      have hp1 : p ∣ 1 := by
        have hnat : p ∣ ε.natAbs := Int.ofNat_dvd_left.mp hε_dvd
        rcases hε with rfl | rfl <;> simpa using hnat
      exact hp.not_dvd_one hp1
    have hnum0 : num ≠ 0 := fun h => hnot_dvd_num (h ▸ dvd_zero (p : ℤ))
    have hnum_q : (num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnum0
    have hdiff_eq : β - (m : ℚ) = (num : ℚ) / (den : ℚ) := by
      dsimp only [β, num, den]
      push_cast
      field_simp [hu_q, hp_q]
    have hdiff_ne : β - (m : ℚ) ≠ 0 := by
      rw [hdiff_eq]
      exact div_ne_zero hnum_q hden_q
    have hval_diff : padicValRat p (β - (m : ℚ)) = -((v + 1 : ℕ) : ℤ) := by
      rw [hdiff_eq, padicValRat.div hnum_q hden_q, padicValRat.of_int,
        padicValInt.eq_zero_of_not_dvd hnot_dvd_num, padicValRat.of_nat]
      have hval_den : padicValNat p den = v + 1 := by
        dsimp only [den]
        rw [padicValNat.mul hu0 (pow_ne_zero (v + 1) hp.ne_zero),
          padicValNat.eq_zero_of_not_dvd hu, zero_add, padicValNat.pow p (v + 1),
          padicValNat_self, mul_one]
      rw [hval_den]
      simp
    have hchoose_ne : Ring.choose β (m + 1) ≠ 0 := by
      rw [hrec]
      exact div_ne_zero (mul_ne_zero hdiff_ne ih.1) hm1_ne
    refine ⟨hchoose_ne, ?_⟩
    rw [hrec, padicValRat.div (mul_ne_zero hdiff_ne ih.1) hm1_ne,
      padicValRat.mul hdiff_ne ih.1, hval_diff, ih.2]
    have hm1_cast : ((m : ℚ) + 1) = (((m + 1 : ℕ) : ℚ)) := by push_cast; rfl
    rw [hm1_cast, padicValRat.of_nat]
    have hstep := pValFloor_sub_pred (p := p) v (n := m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hstep ⊢
    linarith

theorem padicValRat_coeff_binomialSeries_artinHasse {p : ℕ} [Fact p.Prime] {v : ℕ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) {u : ℕ} (hu : ¬ p ∣ u) (n : ℕ) :
    PowerSeries.coeff n
        (formalExp (((ε : ℚ) / ((u : ℚ) * (p : ℚ) ^ (v + 1))) • artinHasseLog p)) ≠ 0 ∧
      padicValRat p
        (PowerSeries.coeff n
          (formalExp (((ε : ℚ) / ((u : ℚ) * (p : ℚ) ^ (v + 1))) • artinHasseLog p))) =
        pValFloor p v n := by
  have hp : p.Prime := Fact.out
  set β : ℚ := (ε : ℚ) / ((u : ℚ) * (p : ℚ) ^ (v + 1))
  set Y : PowerSeries ℚ := artinHasse p - 1
  have hlog0 : PowerSeries.constantCoeff (artinHasseLog p) = 0 := constantCoeff_artinHasseLog hp
  have hY0 : PowerSeries.constantCoeff Y = 0 := by
    simp [Y, artinHasse, constantCoeff_formalExp hlog0]
  have hY1 : PowerSeries.coeff 1 Y = 1 := by
    simp [Y, coeff_one_artinHasse hp]
  have hYint : ∀ k, IsPIntegral p (PowerSeries.coeff k Y) := by
    intro k
    rw [map_sub]
    refine (isPIntegral_artinHasse hp k).sub hp ?_
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact isPIntegral_one p hp
    · exact isPIntegral_zero p hp
  rw [formalExp_smul_eq_binomialSeries β hlog0]
  change PowerSeries.coeff n (PowerSeries.subst Y (PowerSeries.binomialSeries ℚ β)) ≠ 0 ∧
    padicValRat p (PowerSeries.coeff n (PowerSeries.subst Y (PowerSeries.binomialSeries ℚ β))) =
      pValFloor p v n
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hY0)]
  have hfin :
      (finsum fun m =>
        PowerSeries.coeff m (PowerSeries.binomialSeries ℚ β) •
          PowerSeries.coeff n (Y ^ m)) =
      ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff m (PowerSeries.binomialSeries ℚ β) *
          PowerSeries.coeff n (Y ^ m) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · simp only [smul_eq_mul]
    · intro m hm
      rw [Function.mem_support] at hm
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      have hlt : n < m := by omega
      exact hm (by simp [coeff_pow_eq_zero_of_lt hY0 hlt])
  rw [hfin, Finset.sum_range_succ]
  set S : ℚ := ∑ m ∈ Finset.range n,
    PowerSeries.coeff m (PowerSeries.binomialSeries ℚ β) * PowerSeries.coeff n (Y ^ m)
  set T : ℚ := PowerSeries.coeff n (PowerSeries.binomialSeries ℚ β) * PowerSeries.coeff n (Y ^ n)
  have hYn : PowerSeries.coeff n (Y ^ n) = 1 := by
    rw [coeff_pow_self hY0 n, hY1, one_pow]
  have hTn := padicValRat_coeff_binomialSeries (p := p) (v := v) hε hu n
  have hT_eq : T = PowerSeries.coeff n (PowerSeries.binomialSeries ℚ β) := by
    simp [T, hYn]
  have hT_ne : T ≠ 0 := by
    rw [hT_eq]
    exact hTn.1
  have hT_val : padicValRat p T = pValFloor p v n := by
    rw [hT_eq]
    exact hTn.2
  have hS : S = 0 ∨ pValFloor p v n < padicValRat p S := by
    apply padicValRat_sum_gt_of_forall
    intro m hm
    have hmn : m < n := Finset.mem_range.mp hm
    by_cases hterm0 :
        PowerSeries.coeff m (PowerSeries.binomialSeries ℚ β) * PowerSeries.coeff n (Y ^ m) = 0
    · exact Or.inl hterm0
    · refine Or.inr ?_
      have hb_ne : PowerSeries.coeff m (PowerSeries.binomialSeries ℚ β) ≠ 0 :=
        left_ne_zero_of_mul hterm0
      have hy_ne : PowerSeries.coeff n (Y ^ m) ≠ 0 := right_ne_zero_of_mul hterm0
      have hbm := padicValRat_coeff_binomialSeries (p := p) (v := v) hε hu m
      have hy_nn : 0 ≤ padicValRat p (PowerSeries.coeff n (Y ^ m)) :=
        (isPIntegral_iff_padicValRat_nonneg).mp (isPIntegral_coeff_pow hp hYint m n)
      rw [padicValRat.mul hb_ne hy_ne, hbm.2]
      have hstrict : pValFloor p v n < pValFloor p v m := pValFloor_strictAnti p v hmn
      omega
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

end PermRootParity
