module

public import PermRootParity.Defs
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Cycle-Removal Recurrence, Formal ODE, and Missing-Divisor Identity

This file establishes:
- the combinatorial cycle-removal recurrence for `signedRootCount`,
- the explicit values of `signedRootCount k 3` for even positive `k`,
- the formal power series differential equation for `signedRootEGF`,
- the complementary missing-divisor identity
  `signedRootEGF k = (1 + X) * exp(missingDivLog k)`
  and its combinatorial vanishing consequences.
-/

set_option autoImplicit false

@[expose] public section

namespace PermRootParity

open scoped BigOperators
open PowerSeries

/-! ### Cycle decomposition of permutations fixing an orbit of `Fin.last n` -/

private lemma finRotate_pow_apply {g : ℕ} (hg : 0 < g) (m : ℕ) (i : Fin g) :
    ((finRotate g) ^ m) i = ⟨(i.val + m) % g, Nat.mod_lt _ hg⟩ := by
  induction m with
  | zero =>
    apply Fin.ext
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    cases g with
    | zero => omega
    | succ g' =>
      rw [finRotate_apply]
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one']
      rw [← Nat.add_mod, Nat.add_assoc]

private lemma finRotate_pow_self (g : ℕ) : (finRotate g) ^ g = 1 := by
  cases g with
  | zero => exact Subsingleton.elim _ _
  | succ g' =>
    ext i
    rw [finRotate_pow_apply (Nat.succ_pos g')]
    simp [Nat.mod_eq_of_lt i.isLt]

private def cycleEmb {n g : ℕ} (hg1 : 1 ≤ g) (f : Fin (g - 1) ↪ Fin n) :
    Fin g ↪ Fin (n + 1) where
  toFun i :=
    if hi : i.val = 0 then
      Fin.last n
    else
      (f ⟨i.val - 1, by omega⟩).castSucc
  inj' := by
    intro i j hij
    dsimp only at hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · rw [dite_eq_left hi, dite_eq_right hj] at hij
      have hval := congrArg Fin.val hij
      simp only [Fin.val_last, Fin.val_castSucc] at hval
      exact absurd hval (ne_of_gt (f ⟨j.val - 1, by omega⟩).isLt)
    · rw [dite_eq_right hi, dite_eq_left hj] at hij
      have hval := congrArg Fin.val hij
      simp only [Fin.val_last, Fin.val_castSucc] at hval
      exact absurd hval (ne_of_lt (f ⟨i.val - 1, by omega⟩).isLt)
    · rw [dite_eq_right hi, dite_eq_right hj] at hij
      have hfin := f.injective (Fin.castSucc_injective n hij)
      have hval := congrArg Fin.val hfin
      dsimp only at hval
      exact Fin.ext (by omega)

private lemma cycleEmb_zero {n g : ℕ} (hg1 : 1 ≤ g) (f : Fin (g - 1) ↪ Fin n) :
    cycleEmb hg1 f ⟨0, by omega⟩ = Fin.last n := by
  change (cycleEmb hg1 f).toFun ⟨0, by omega⟩ = Fin.last n
  dsimp only [cycleEmb]
  exact dite_eq_left rfl

private lemma cycleEmb_succ {n g : ℕ} (hg1 : 1 ≤ g) (f : Fin (g - 1) ↪ Fin n)
    (j : Fin (g - 1)) :
    cycleEmb hg1 f ⟨j.val + 1, by omega⟩ = (f j).castSucc := by
  change (if hi : j.val + 1 = 0 then Fin.last n
    else (f ⟨j.val + 1 - 1, by omega⟩).castSucc) = (f j).castSucc
  rw [dite_eq_right (Nat.succ_ne_zero j.val)]
  rfl

private def orbSet {n g : ℕ} (v : Fin g ↪ Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.image v

private def compSet {n g : ℕ} (v : Fin g ↪ Fin (n + 1)) : Finset (Fin (n + 1)) :=
  (orbSet v)ᶜ

private lemma card_orbSet {n g : ℕ} (v : Fin g ↪ Fin (n + 1)) :
    (orbSet v).card = g := by
  rw [orbSet, Finset.card_image_of_injective _ v.injective, Finset.card_fin]

private lemma card_compSet {n g : ℕ} (v : Fin g ↪ Fin (n + 1)) :
    (compSet v).card = n + 1 - g := by
  rw [compSet, Finset.card_compl, Fintype.card_fin, card_orbSet]

private noncomputable def orbEquiv {n g : ℕ} (v : Fin g ↪ Fin (n + 1)) :
    Fin g ≃ { x : Fin (n + 1) // x ∈ orbSet v } :=
  Equiv.ofBijective
    (fun i => ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => v.injective (congrArg Subtype.val h),
     fun ⟨_, hx⟩ => by
       rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
       exact ⟨i, rfl⟩⟩

private lemma orbEquiv_val {n g : ℕ} (v : Fin g ↪ Fin (n + 1)) (i : Fin g) :
    (orbEquiv v i : Fin (n + 1)) = v i :=
  rfl

private noncomputable def compEquiv {n g : ℕ} (v : Fin g ↪ Fin (n + 1)) :
    Fin (n + 1 - g) ≃ { x : Fin (n + 1) // x ∈ compSet v } :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, card_compSet])

private noncomputable def cyclePerm {n g : ℕ} (v : Fin g ↪ Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finRotate g).extendDomain (orbEquiv v)

private noncomputable def liftComp {n g : ℕ} (v : Fin g ↪ Fin (n + 1))
    (σ : Equiv.Perm (Fin (n + 1 - g))) : Equiv.Perm (Fin (n + 1)) :=
  σ.extendDomain (compEquiv v)

private lemma cyclePerm_apply_image {n g : ℕ} (v : Fin g ↪ Fin (n + 1)) (i : Fin g) :
    cyclePerm v (v i) = v (finRotate g i) := by
  simpa [cyclePerm, orbEquiv_val] using
    Equiv.Perm.extendDomain_apply_image (finRotate g) (orbEquiv v) i

private lemma cyclePerm_apply_not_mem {n g : ℕ} (v : Fin g ↪ Fin (n + 1))
    {x : Fin (n + 1)} (hx : x ∉ orbSet v) :
    cyclePerm v x = x :=
  Equiv.Perm.extendDomain_apply_not_subtype (finRotate g) (orbEquiv v) hx

private lemma liftComp_apply_mem_orb {n g : ℕ} (v : Fin g ↪ Fin (n + 1))
    (σ : Equiv.Perm (Fin (n + 1 - g))) {x : Fin (n + 1)} (hx : x ∈ orbSet v) :
    liftComp v σ x = x := by
  apply Equiv.Perm.extendDomain_apply_not_subtype
  simp [compSet, hx]

private lemma disjoint_cyclePerm_liftComp {n g : ℕ} (v : Fin g ↪ Fin (n + 1))
    (σ : Equiv.Perm (Fin (n + 1 - g))) :
    Equiv.Perm.Disjoint (cyclePerm v) (liftComp v σ) := by
  intro x
  by_cases hx : x ∈ orbSet v
  · exact Or.inr (liftComp_apply_mem_orb v σ hx)
  · exact Or.inl (cyclePerm_apply_not_mem v hx)

private lemma cyclePerm_pow_self {n g : ℕ} (v : Fin g ↪ Fin (n + 1)) :
    (cyclePerm v) ^ g = 1 := by
  rw [cyclePerm, ← Equiv.Perm.extendDomain_pow, finRotate_pow_self, Equiv.Perm.extendDomain_one]

private lemma sign_cyclePerm_mul_liftComp {n g : ℕ} (v : Fin g ↪ Fin (n + 1))
    (σ : Equiv.Perm (Fin (n + 1 - g))) :
    Equiv.Perm.sign (cyclePerm v * liftComp v σ) = (-1 : ℤˣ) ^ (g - 1) * Equiv.Perm.sign σ := by
  rw [map_mul, cyclePerm, liftComp, Equiv.Perm.sign_extendDomain, Equiv.Perm.sign_extendDomain,
    sign_finRotate]

private lemma cyclePerm_mul_liftComp_pow_apply_image {n g : ℕ} (hg : 0 < g)
    (v : Fin g ↪ Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1 - g))) (m : ℕ) (i : Fin g) :
    ((cyclePerm v * liftComp v σ)^[m]) (v i) = v ⟨(i.val + m) % g, Nat.mod_lt _ hg⟩ := by
  induction m with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Equiv.Perm.mul_apply,
      liftComp_apply_mem_orb v σ (Finset.mem_image_of_mem v (Finset.mem_univ _)),
      cyclePerm_apply_image]
    congr 1
    have h1 := finRotate_pow_apply hg 1 ⟨(i.val + m) % g, Nat.mod_lt _ hg⟩
    rw [pow_one] at h1
    rw [h1]
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma minimalPeriod_cyclePerm_mul_liftComp {n g : ℕ} (hg1 : 1 ≤ g)
    (f : Fin (g - 1) ↪ Fin n) (σ : Equiv.Perm (Fin (n + 1 - g))) :
    Function.minimalPeriod (cyclePerm (cycleEmb hg1 f) * liftComp (cycleEmb hg1 f) σ)
      (Fin.last n) = g := by
  set v := cycleEmb hg1 f
  set π := cyclePerm v * liftComp v σ
  have hg : 0 < g := by omega
  have hv0 : v ⟨0, hg⟩ = Fin.last n := cycleEmb_zero hg1 f
  have hper : Function.IsPeriodicPt π g (Fin.last n) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← hv0,
      cyclePerm_mul_liftComp_pow_apply_image hg v σ g ⟨0, hg⟩]
    simp
  have hpos : 0 < Function.minimalPeriod π (Fin.last n) := hper.minimalPeriod_pos hg
  have hle : Function.minimalPeriod π (Fin.last n) ≤ g := hper.minimalPeriod_le hg
  by_contra hne
  have hlt : Function.minimalPeriod π (Fin.last n) < g := lt_of_le_of_ne hle hne
  have hfix : π^[Function.minimalPeriod π (Fin.last n)] (Fin.last n) = Fin.last n :=
    Function.iterate_minimalPeriod
  rw [← hv0, cyclePerm_mul_liftComp_pow_apply_image hg v σ _ ⟨0, hg⟩] at hfix
  have hinj := v.injective hfix
  have hval := congrArg Fin.val hinj
  dsimp only at hval
  rw [hv0, Nat.zero_add, Nat.mod_eq_of_lt hlt] at hval
  omega

private lemma cyclePerm_mul_liftComp_pow_eq_one_iff {n g k : ℕ} (hgk : g ∣ k)
    (v : Fin g ↪ Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1 - g))) :
    (cyclePerm v * liftComp v σ) ^ k = 1 ↔ σ ^ k = 1 := by
  have hdisj := disjoint_cyclePerm_liftComp v σ
  rw [hdisj.commute.mul_pow]
  have hγk : (cyclePerm v) ^ k = 1 := by
    rcases hgk with ⟨q, rfl⟩
    rw [pow_mul, cyclePerm_pow_self, one_pow]
  rw [hγk, one_mul, liftComp, ← Equiv.Perm.extendDomain_pow, Equiv.Perm.extendDomain_eq_one_iff]

private lemma minimalPeriod_pos_and_le_and_dvd {n k : ℕ} (hk : 0 < k)
    (π : Equiv.Perm (Fin (n + 1))) (hπ : π ^ k = 1) :
    1 ≤ Function.minimalPeriod π (Fin.last n) ∧
      Function.minimalPeriod π (Fin.last n) ≤ n + 1 ∧
      Function.minimalPeriod π (Fin.last n) ∣ k := by
  have hper : Function.IsPeriodicPt π k (Fin.last n) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, hπ]
    rfl
  have hpos : 0 < Function.minimalPeriod π (Fin.last n) := hper.minimalPeriod_pos hk
  have hdvd : Function.minimalPeriod π (Fin.last n) ∣ k := hper.minimalPeriod_dvd
  have hinj : Function.Injective (fun i : Fin (Function.minimalPeriod π (Fin.last n)) =>
      π^[i.val] (Fin.last n)) := by
    intro i j hij
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij)
  have hle : Function.minimalPeriod π (Fin.last n) ≤ n + 1 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  exact ⟨hpos, hle, hdvd⟩

private def extractEmb {n g : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hmp : Function.minimalPeriod π (Fin.last n) = g) : Fin (g - 1) ↪ Fin n where
  toFun j :=
    ⟨(π^[j.val + 1] (Fin.last n)).val, by
      have hj : j.val + 1 < Function.minimalPeriod π (Fin.last n) := by omega
      have h0 : 0 < Function.minimalPeriod π (Fin.last n) := by omega
      have hne : π^[j.val + 1] (Fin.last n) ≠ Fin.last n := by
        intro heq
        have := Function.iterate_injOn_Iio_minimalPeriod hj h0 (by simpa using heq)
        omega
      have hlt := (π^[j.val + 1] (Fin.last n)).isLt
      have hvalne : (π^[j.val + 1] (Fin.last n)).val ≠ n := fun h => hne (Fin.ext h)
      omega⟩
  inj' := by
    intro i j hij
    have hval := congrArg (Fin.val : Fin n → ℕ) hij
    dsimp only at hval
    have heq : π^[i.val + 1] (Fin.last n) = π^[j.val + 1] (Fin.last n) := Fin.ext hval
    have hi : i.val + 1 < Function.minimalPeriod π (Fin.last n) := by omega
    have hj : j.val + 1 < Function.minimalPeriod π (Fin.last n) := by omega
    have hnat := Function.iterate_injOn_Iio_minimalPeriod hi hj heq
    exact Fin.ext (by omega)

private lemma cycleEmb_extractEmb {n g : ℕ} (hg1 : 1 ≤ g) (π : Equiv.Perm (Fin (n + 1)))
    (hmp : Function.minimalPeriod π (Fin.last n) = g) (i : Fin g) :
    cycleEmb hg1 (extractEmb π hmp) i = π^[i.val] (Fin.last n) := by
  by_cases hi : i.val = 0
  · have hg : 0 < g := by omega
    have hi0 : i = ⟨0, hg⟩ := Fin.ext hi
    rw [hi0, cycleEmb_zero]
    rfl
  · have hpos : i.val - 1 + 1 = i.val := by omega
    have hlt : i.val - 1 < g - 1 := by omega
    have heq : i = ⟨(⟨i.val - 1, hlt⟩ : Fin (g - 1)).val + 1, by omega⟩ := Fin.ext hpos.symm
    conv_lhs => rw [heq, cycleEmb_succ]
    apply Fin.ext
    change (π^[i.val - 1 + 1] (Fin.last n)).val = (π^[i.val] (Fin.last n)).val
    rw [hpos]

private lemma perm_apply_cycleEmb_extractEmb {n g : ℕ} (hg1 : 1 ≤ g)
    (π : Equiv.Perm (Fin (n + 1))) (hmp : Function.minimalPeriod π (Fin.last n) = g)
    (i : Fin g) :
    π (cycleEmb hg1 (extractEmb π hmp) i) =
      cycleEmb hg1 (extractEmb π hmp) (finRotate g i) := by
  rw [cycleEmb_extractEmb, cycleEmb_extractEmb, ← Function.iterate_succ_apply' π i.val (Fin.last n)]
  have h1 := finRotate_pow_apply (by omega : 0 < g) 1 i
  rw [pow_one] at h1
  rw [h1]
  dsimp only
  by_cases hlt : i.val + 1 < g
  · rw [Nat.mod_eq_of_lt hlt]
  · have hlast : i.val + 1 = g := by omega
    rw [hlast, Nat.mod_self]
    change π^[i.val + 1] (Fin.last n) = Fin.last n
    rw [hlast, ← hmp]
    exact Function.iterate_minimalPeriod

private lemma mem_compSet_iff_perm_mem {n g : ℕ} (hg1 : 1 ≤ g)
    (π : Equiv.Perm (Fin (n + 1))) (hmp : Function.minimalPeriod π (Fin.last n) = g)
    (x : Fin (n + 1)) :
    π x ∈ compSet (cycleEmb hg1 (extractEmb π hmp)) ↔
      x ∈ compSet (cycleEmb hg1 (extractEmb π hmp)) := by
  set v := cycleEmb hg1 (extractEmb π hmp)
  have horb : ∀ y, π y ∈ orbSet v ↔ y ∈ orbSet v := by
    intro y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨j, _, hj⟩
      have hpre := perm_apply_cycleEmb_extractEmb hg1 π hmp ((finRotate g).symm j)
      rw [Equiv.apply_symm_apply] at hpre
      have hy_eq : y = v ((finRotate g).symm j) := π.injective (hj.symm.trans hpre.symm)
      rw [hy_eq]
      exact Finset.mem_image_of_mem v (Finset.mem_univ _)
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      rw [perm_apply_cycleEmb_extractEmb hg1 π hmp i]
      exact Finset.mem_image_of_mem v (Finset.mem_univ _)
  simp [compSet, horb]

private noncomputable def extractComp {n g : ℕ} (hg1 : 1 ≤ g)
    (π : Equiv.Perm (Fin (n + 1))) (hmp : Function.minimalPeriod π (Fin.last n) = g) :
    Equiv.Perm (Fin (n + 1 - g)) :=
  let v := cycleEmb hg1 (extractEmb π hmp)
  (compEquiv v).permCongr.symm (π.subtypePerm (mem_compSet_iff_perm_mem hg1 π hmp))

private lemma cyclePerm_mul_liftComp_extract {n g : ℕ} (hg1 : 1 ≤ g)
    (π : Equiv.Perm (Fin (n + 1))) (hmp : Function.minimalPeriod π (Fin.last n) = g) :
    cyclePerm (cycleEmb hg1 (extractEmb π hmp)) *
      liftComp (cycleEmb hg1 (extractEmb π hmp)) (extractComp hg1 π hmp) = π := by
  set v := cycleEmb hg1 (extractEmb π hmp)
  set σ := extractComp hg1 π hmp
  refine Equiv.ext fun x => ?_
  rw [Equiv.Perm.mul_apply]
  by_cases hx : x ∈ orbSet v
  · rw [liftComp_apply_mem_orb v σ hx]
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [cyclePerm_apply_image, perm_apply_cycleEmb_extractEmb hg1 π hmp i]
  · have hxc : x ∈ compSet v := by simp [compSet, hx]
    have hlift : liftComp v σ x = π x := by
      have heq := Equiv.Perm.extendDomain_apply_subtype σ (compEquiv v) hxc
      rw [liftComp, heq]
      dsimp only [σ, extractComp, Equiv.permCongr]
      simp [v, Equiv.Perm.subtypePerm_apply]
    rw [hlift]
    have hπx : π x ∉ orbSet v := by
      have hπc : π x ∈ compSet v := (mem_compSet_iff_perm_mem hg1 π hmp x).mpr hxc
      simpa [compSet] using hπc
    exact cyclePerm_apply_not_mem v hπx

private lemma extractComp_pow_eq_one {n g k : ℕ} (hg1 : 1 ≤ g) (hgk : g ∣ k)
    (π : Equiv.Perm (Fin (n + 1))) (hπ : π ^ k = 1)
    (hmp : Function.minimalPeriod π (Fin.last n) = g) :
    (extractComp hg1 π hmp) ^ k = 1 := by
  rw [← cyclePerm_mul_liftComp_pow_eq_one_iff hgk, cyclePerm_mul_liftComp_extract hg1 π hmp]
  exact hπ

private noncomputable def cycleDecompEquiv {n g k : ℕ} (hg1 : 1 ≤ g) (hgk : g ∣ k) :
    { π : Equiv.Perm (Fin (n + 1)) // π ^ k = 1 ∧ Function.minimalPeriod π (Fin.last n) = g } ≃
      (Fin (g - 1) ↪ Fin n) × { σ : Equiv.Perm (Fin (n + 1 - g)) // σ ^ k = 1 } where
  toFun x :=
    (extractEmb x.1 x.2.2, ⟨extractComp hg1 x.1 x.2.2, extractComp_pow_eq_one hg1 hgk x.1 x.2.1 x.2.2⟩)
  invFun p :=
    let v := cycleEmb hg1 p.1
    ⟨cyclePerm v * liftComp v p.2.1,
      (cyclePerm_mul_liftComp_pow_eq_one_iff hgk v p.2.1).mpr p.2.2,
      minimalPeriod_cyclePerm_mul_liftComp hg1 p.1 p.2.1⟩
  left_inv x := by
    apply Subtype.ext
    exact cyclePerm_mul_liftComp_extract hg1 x.1 x.2.2
  right_inv p := by
    rcases p with ⟨f, ⟨σ, hσ⟩⟩
    set v := cycleEmb hg1 f
    set π := cyclePerm v * liftComp v σ
    have hmp : Function.minimalPeriod π (Fin.last n) = g :=
      minimalPeriod_cyclePerm_mul_liftComp hg1 f σ
    have hf : extractEmb π hmp = f := by
      refine Function.Embedding.ext fun j => ?_
      apply Fin.castSucc_injective n
      have h1 := cycleEmb_extractEmb hg1 π hmp ⟨j.val + 1, by omega⟩
      have h2 := cycleEmb_succ hg1 (extractEmb π hmp) j
      have h3 := cyclePerm_mul_liftComp_pow_apply_image (by omega : 0 < g) v σ (j.val + 1) ⟨0, by omega⟩
      rw [cycleEmb_zero] at h3
      have hmod : (0 + (j.val + 1)) % g = j.val + 1 := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have h4 : v ⟨(0 + (j.val + 1)) % g, Nat.mod_lt _ (by omega)⟩ = (f j).castSucc := by
        have hfin : (⟨(0 + (j.val + 1)) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) =
            ⟨j.val + 1, by omega⟩ := Fin.ext hmod
        rw [hfin]
        exact cycleEmb_succ hg1 f j
      rw [← h2, h1, h3, h4]
    have hrec := cyclePerm_mul_liftComp_extract hg1 π hmp
    rw [hf] at hrec
    have hlift_eq : liftComp v (extractComp hg1 π hmp) = liftComp v σ :=
      mul_left_cancel hrec
    have hσ_eq : extractComp hg1 π hmp = σ :=
      Equiv.Perm.extendDomainHom_injective (compEquiv v) hlift_eq
    exact Prod.ext hf (Subtype.ext hσ_eq)

/-- Combinatorial cycle-removal recurrence for `signedRootCount`: partitioning `k`-th roots of the
identity in `S_{n+1}` by the cycle length `g` of `Fin.last n`. -/
theorem signedRootCount_succ {k : ℕ} (hk : 0 < k) (n : ℕ) :
    signedRootCount k (n + 1) =
      ∑ g ∈ k.divisors.filter (· ≤ n + 1),
        (-1 : ℤ) ^ (g - 1) * (Nat.descFactorial n (g - 1) : ℤ) *
          signedRootCount k (n + 1 - g) := by
  unfold signedRootCount
  rw [← Finset.sum_filter]
  have hmaps : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π ^ k = 1),
      Function.minimalPeriod π (Fin.last n) ∈ k.divisors.filter (· ≤ n + 1) := by
    intro π hπ
    rw [Finset.mem_filter] at hπ
    rcases minimalPeriod_pos_and_le_and_dvd hk π hπ.2 with ⟨_, hle, hdvd⟩
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hdvd, Nat.ne_of_gt hk⟩, hle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.mem_filter, Nat.mem_divisors] at hg
  rcases hg with ⟨⟨hgk, _⟩, hgn⟩
  have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgk hk
  rw [Finset.filter_filter]
  have hsub :
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) =>
          π ^ k = 1 ∧ Function.minimalPeriod π (Fin.last n) = g),
        (Equiv.Perm.sign π : ℤ) =
      ∑ x : { π : Equiv.Perm (Fin (n + 1)) //
          π ^ k = 1 ∧ Function.minimalPeriod π (Fin.last n) = g },
        (Equiv.Perm.sign x.1 : ℤ) := by
    rw [Finset.sum_subtype (Finset.univ.filter _)]
    intro x
    simp
  rw [hsub]
  rw [Fintype.sum_equiv (cycleDecompEquiv (n := n) hg1 hgk)
    (fun x => (Equiv.Perm.sign x.1 : ℤ))
    (fun p => (-1 : ℤ) ^ (g - 1) * (Equiv.Perm.sign p.2.1 : ℤ))]
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_embedding_eq, Fintype.card_fin]
    have hinner :
        ∑ σ : { σ : Equiv.Perm (Fin (n + 1 - g)) // σ ^ k = 1 },
          (-1 : ℤ) ^ (g - 1) * (Equiv.Perm.sign σ.1 : ℤ) =
        (-1 : ℤ) ^ (g - 1) *
          ∑ σ : Equiv.Perm (Fin (n + 1 - g)),
            if σ ^ k = 1 then (Equiv.Perm.sign σ : ℤ) else 0 := by
      rw [← Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      symm
      rw [Finset.sum_subtype (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1 - g)) => σ ^ k = 1))]
      intro σ
      simp
    rw [hinner]
    ring
  · intro x
    have hrec := cyclePerm_mul_liftComp_extract hg1 x.1 x.2.2
    have hsign := sign_cyclePerm_mul_liftComp (cycleEmb hg1 (extractEmb x.1 x.2.2))
      (extractComp hg1 x.1 x.2.2)
    rw [hrec] at hsign
    dsimp only [cycleDecompEquiv, Equiv.coe_fn_mk]
    rw [hsign]
    simp

/-! ### Small values at `c = 3` -/

theorem signedRootCount_three_of_not_dvd {k : ℕ} (hk : Even k) (h0 : 0 < k) (h3 : ¬ 3 ∣ k) :
    signedRootCount k 3 = -2 := by
  rw [signedRootCount_succ h0 2]
  have h2dvd : 2 ∣ k := even_iff_two_dvd.mp hk
  have hset : k.divisors.filter (· ≤ 3) = {1, 2} := by
    ext g
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      have hpos : 0 < g := Nat.pos_of_dvd_of_pos hdvd h0
      have hne3 : g ≠ 3 := fun h => h3 (h ▸ hdvd)
      omega
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd k, Nat.ne_of_gt h0⟩, by omega⟩
      · exact ⟨⟨h2dvd, Nat.ne_of_gt h0⟩, by omega⟩
  rw [hset, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp [signedRootCount_two hk, signedRootCount_one, Nat.descFactorial]

theorem signedRootCount_three_of_dvd {k : ℕ} (hk : Even k) (h0 : 0 < k) (h3 : 3 ∣ k) :
    signedRootCount k 3 = 0 := by
  rw [signedRootCount_succ h0 2]
  have h2dvd : 2 ∣ k := even_iff_two_dvd.mp hk
  have hset : k.divisors.filter (· ≤ 3) = {1, 2, 3} := by
    ext g
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      have hpos : 0 < g := Nat.pos_of_dvd_of_pos hdvd h0
      omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨one_dvd k, Nat.ne_of_gt h0⟩, by omega⟩
      · exact ⟨⟨h2dvd, Nat.ne_of_gt h0⟩, by omega⟩
      · exact ⟨⟨h3, Nat.ne_of_gt h0⟩, by omega⟩
  rw [hset, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  simp [signedRootCount_two hk, signedRootCount_one, signedRootCount_zero, Nat.descFactorial]

/-! ### Formal ODE for `signedRootEGF` -/

private lemma coeff_derivative_signedRootLogPoly (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative (signedRootLogPoly k)) =
      if n + 1 ∈ k.divisors then (-1 : ℚ) ^ n else 0 := by
  rw [PowerSeries.coeff_derivative, coeff_signedRootLogPoly]
  have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
  split_ifs with h
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact div_mul_cancel₀ _ hne
  · simp

/-- Formal differential equation `(signedRootEGF k)' = (signedRootLogPoly k)' * signedRootEGF k`. -/
theorem derivative_signedRootEGF {k : ℕ} (hk : 0 < k) :
    PowerSeries.derivative (signedRootEGF k) =
      PowerSeries.derivative (signedRootLogPoly k) * signedRootEGF k := by
  ext n
  have hfac_ne : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_right_cancel₀ hfac_ne
  rw [PowerSeries.coeff_derivative, coeff_signedRootEGF]
  have hlhs :
      ((signedRootCount k (n + 1) : ℚ) / (Nat.factorial (n + 1) : ℚ)) * ((n : ℚ) + 1) *
        (Nat.factorial n : ℚ) = (signedRootCount k (n + 1) : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hsucc : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hsucc, hfac_ne]
  rw [hlhs, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  simp_rw [coeff_derivative_signedRootLogPoly, coeff_signedRootEGF]
  have hfilter :
      ∑ i ∈ Finset.range (n + 1),
        (if i + 1 ∈ k.divisors then (-1 : ℚ) ^ i else 0) *
          ((signedRootCount k (n - i) : ℚ) / (Nat.factorial (n - i) : ℚ)) *
          (Nat.factorial n : ℚ) =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => i + 1 ∈ k.divisors),
        (-1 : ℚ) ^ i *
          ((signedRootCount k (n - i) : ℚ) / (Nat.factorial (n - i) : ℚ)) *
          (Nat.factorial n : ℚ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [hfilter]
  have hbij :
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => i + 1 ∈ k.divisors),
        (-1 : ℚ) ^ i *
          ((signedRootCount k (n - i) : ℚ) / (Nat.factorial (n - i) : ℚ)) *
          (Nat.factorial n : ℚ) =
      ∑ g ∈ k.divisors.filter (· ≤ n + 1),
        ((-1 : ℚ) ^ (g - 1) * (Nat.descFactorial n (g - 1) : ℚ) *
          (signedRootCount k (n + 1 - g) : ℚ)) := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_filter]
      exact ⟨hi.2, by omega⟩
    · intro i₁ _ i₂ _ h
      omega
    · intro g hg
      rw [Finset.mem_filter, Nat.mem_divisors] at hg
      have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg.1.1 hk
      refine ⟨g - 1, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simpa [Nat.sub_add_cancel hg1] using Nat.mem_divisors.mpr hg.1⟩
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      have hle : i ≤ n := by omega
      have hfac := Nat.factorial_mul_descFactorial hle
      have hfac_q : (Nat.factorial (n - i) : ℚ) * (Nat.descFactorial n i : ℚ) =
          (Nat.factorial n : ℚ) := by exact_mod_cast hfac
      have hni_ne : (Nat.factorial (n - i) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
      simp only [Nat.add_sub_cancel]
      have hsub : n + 1 - (i + 1) = n - i := by omega
      rw [hsub, ← hfac_q]
      field_simp [hni_ne]
  rw [hbij, signedRootCount_succ hk n]
  push_cast
  rfl

/-! ### Complementary missing-divisor identity and vanishing theorems -/

/-- Logarithmic generating series of the non-divisors of `k`:
`∑_{d ≥ 1, ¬ d ∣ k} ((-1)^d / d) X^d`. -/
noncomputable def missingDivLog (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun d => if d = 0 ∨ d ∣ k then 0 else ((-1 : ℚ) ^ d) / (d : ℚ)

theorem constantCoeff_missingDivLog (k : ℕ) :
    PowerSeries.constantCoeff (missingDivLog k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, missingDivLog, PowerSeries.coeff_mk]
  simp

private lemma coeff_derivative_missingDivLog (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative (missingDivLog k)) =
      if (n + 1) ∣ k then 0 else (-1 : ℚ) ^ (n + 1) := by
  rw [PowerSeries.coeff_derivative, missingDivLog, PowerSeries.coeff_mk]
  have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  by_cases hd : (n + 1) ∣ k
  · simp [hd]
  · simp only [h0, hd, or_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    exact div_mul_cancel₀ _ hne

private lemma one_add_X_mul_derivative_signedRootLogPoly {k : ℕ} (hk : 0 < k) :
    (1 + PowerSeries.X) * PowerSeries.derivative (signedRootLogPoly k) =
      1 + (1 + PowerSeries.X) * PowerSeries.derivative (missingDivLog k) := by
  have hdiff :
      PowerSeries.derivative (signedRootLogPoly k) -
        PowerSeries.derivative (missingDivLog k) =
      PowerSeries.mk (fun n => (-1 : ℚ) ^ n) := by
    ext n
    rw [map_sub, coeff_derivative_signedRootLogPoly, coeff_derivative_missingDivLog,
      PowerSeries.coeff_mk]
    by_cases hd : (n + 1) ∣ k
    · have hmem : n + 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨hd, Nat.ne_of_gt hk⟩
      simp [hmem, hd]
    · have hmem : n + 1 ∉ k.divisors := fun h => hd (Nat.mem_divisors.mp h).1
      simp [hmem, hd, pow_succ]
  have hinv : (1 + PowerSeries.X) * PowerSeries.mk (fun n => (-1 : ℚ) ^ n) = 1 := by
    ext n
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_mk]
    cases n with
    | zero =>
      simp [PowerSeries.coeff_zero_X_mul]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      simp [pow_succ]
  have hmul :
      (1 + PowerSeries.X) *
        (PowerSeries.derivative (signedRootLogPoly k) -
          PowerSeries.derivative (missingDivLog k)) = 1 := by
    rw [hdiff, hinv]
  rw [mul_sub] at hmul
  exact eq_add_of_sub_eq hmul

private lemma constantCoeff_subst_exp_of_constantCoeff_zero {M : PowerSeries ℚ}
    (hM0 : PowerSeries.constantCoeff M = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst M (PowerSeries.exp ℚ)) = 1 := by
  have hM : PowerSeries.HasSubst M := PowerSeries.HasSubst.of_constantCoeff_zero' hM0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' hM]
  rw [finsum_eq_single _ 0 (fun d hd => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hM0, zero_pow hd, smul_zero])]
  simp [PowerSeries.coeff_exp]

/-- Complementary missing-divisor factorization of `signedRootEGF k`:
`signedRootEGF k = (1 + X) * exp(missingDivLog k)`. -/
theorem signedRootEGF_eq_one_add_X_mul_exp_missing {k : ℕ} (hk : 0 < k) :
    signedRootEGF k =
      (1 + PowerSeries.X) * PowerSeries.subst (missingDivLog k) (PowerSeries.exp ℚ) := by
  set M : PowerSeries ℚ := missingDivLog k
  set E : PowerSeries ℚ := PowerSeries.subst M (PowerSeries.exp ℚ)
  set G : PowerSeries ℚ := (1 + PowerSeries.X) * E
  set A : PowerSeries ℚ := 1 + (1 + PowerSeries.X) * PowerSeries.derivative M
  have hM0 : PowerSeries.constantCoeff M = 0 := constantCoeff_missingDivLog k
  have hM : PowerSeries.HasSubst M := PowerSeries.HasSubst.of_constantCoeff_zero' hM0
  have hdE : PowerSeries.derivative E = E * PowerSeries.derivative M := by
    dsimp only [E]
    rw [PowerSeries.derivative_subst hM, PowerSeries.derivative_exp]
  have hdG : (1 + PowerSeries.X) * PowerSeries.derivative G = A * G := by
    have hd1X : PowerSeries.derivative (1 + PowerSeries.X : PowerSeries ℚ) = 1 := by
      rw [map_add, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add]
    have hleib : PowerSeries.derivative G =
        (1 + PowerSeries.X) * PowerSeries.derivative E +
          E * PowerSeries.derivative (1 + PowerSeries.X) := by
      dsimp only [G]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [hleib, hdE, hd1X]
    dsimp only [A, G]
    ring
  have hdF : (1 + PowerSeries.X) * PowerSeries.derivative (signedRootEGF k) =
      A * signedRootEGF k := by
    rw [derivative_signedRootEGF hk, ← mul_assoc, one_add_X_mul_derivative_signedRootLogPoly hk]
  set H : PowerSeries ℚ := signedRootEGF k - G
  have hH0 : PowerSeries.constantCoeff H = 0 := by
    dsimp only [H, G]
    rw [map_sub, map_mul, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_mul,
      constantCoeff_signedRootEGF, constantCoeff_subst_exp_of_constantCoeff_zero hM0, sub_self]
  have hdH : (1 + PowerSeries.X) * PowerSeries.derivative H = A * H := by
    dsimp only [H]
    rw [map_sub, mul_sub, hdF, hdG, mul_sub]
  have hzero : ∀ n : ℕ, PowerSeries.coeff n H = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hH0]
      | succ m =>
        have hcoeff := congrArg (PowerSeries.coeff m) hdH
        rw [add_mul, one_mul, map_add] at hcoeff
        conv_rhs at hcoeff => rw [PowerSeries.coeff_mul]
        have hrhs :
            ∑ p ∈ Finset.antidiagonal m, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 H = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          have hpm : p.2 < m + 1 := by
            have := Finset.mem_antidiagonal.mp hp
            omega
          rw [ih p.2 hpm, mul_zero]
        have hXterm : PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative H) = 0 := by
          cases m with
          | zero => exact PowerSeries.coeff_zero_X_mul _
          | succ r =>
            rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
              ih (r + 1) (Nat.lt_succ_self (r + 1)), zero_mul]
        rw [hrhs, hXterm, add_zero, PowerSeries.coeff_derivative] at hcoeff
        have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hcoeff).resolve_right hne
  apply sub_eq_zero.mp
  ext n
  rw [hzero n, map_zero]

private lemma exists_list_of_coeff_missingDivLog_pow_ne_zero {k : ℕ} :
    ∀ (m n : ℕ), PowerSeries.coeff n ((missingDivLog k) ^ m) ≠ 0 →
      ∃ l : List ℕ, (∀ d ∈ l, 1 ≤ d ∧ ¬ d ∣ k) ∧ l.sum = n
  | 0, n, hn => by
    rw [pow_zero, PowerSeries.coeff_one] at hn
    split_ifs at hn with h0
    · exact ⟨[], by simp, h0.symm⟩
    · exact absurd rfl hn
  | m + 1, n, hn => by
    rw [pow_succ, PowerSeries.coeff_mul] at hn
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hp1 : PowerSeries.coeff p.1 ((missingDivLog k) ^ m) ≠ 0 := left_ne_zero_of_mul hpne
    have hp2 : PowerSeries.coeff p.2 (missingDivLog k) ≠ 0 := right_ne_zero_of_mul hpne
    rw [missingDivLog, PowerSeries.coeff_mk] at hp2
    have hd : ¬ (p.2 = 0 ∨ p.2 ∣ k) := by
      intro hbad
      rw [ite_eq_left hbad] at hp2
      exact hp2 rfl
    have hp2_ne : p.2 ≠ 0 := fun h => hd (Or.inl h)
    have hp2_ndvd : ¬ p.2 ∣ k := fun h => hd (Or.inr h)
    obtain ⟨l, hl, hsum⟩ := exists_list_of_coeff_missingDivLog_pow_ne_zero m p.1 hp1
    refine ⟨p.2 :: l, ?_, ?_⟩
    · intro d hdl
      rcases List.mem_cons.mp hdl with rfl | hmem
      · exact ⟨Nat.pos_of_ne_zero hp2_ne, hp2_ndvd⟩
      · exact hl d hmem
    · have hpadd := Finset.mem_antidiagonal.mp hp
      simp only [List.sum_cons, hsum]
      omega

private lemma coeff_exp_missingDivLog_eq_zero_of_unrepresentable {k n : ℕ}
    (hn : ¬ ∃ l : List ℕ, (∀ d ∈ l, 1 ≤ d ∧ ¬ d ∣ k) ∧ l.sum = n) :
    PowerSeries.coeff n (PowerSeries.subst (missingDivLog k) (PowerSeries.exp ℚ)) = 0 := by
  have hM : PowerSeries.HasSubst (missingDivLog k) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_missingDivLog k)
  rw [PowerSeries.coeff_subst' hM]
  have hterm : ∀ d : ℕ,
      PowerSeries.coeff d (PowerSeries.exp ℚ) • PowerSeries.coeff n ((missingDivLog k) ^ d) = 0 := by
    intro d
    by_contra hne
    have hc : PowerSeries.coeff n ((missingDivLog k) ^ d) ≠ 0 := by
      intro h0
      rw [h0, smul_zero] at hne
      exact hne rfl
    exact hn (exists_list_of_coeff_missingDivLog_pow_ne_zero d n hc)
  simp_rw [hterm]
  exact finsum_zero

/-- If neither `c` nor `c - 1` can be written as a sum of positive non-divisors of `k`, then
`signedRootCount k c = 0`. -/
theorem signedRootCount_eq_zero_of_unrepresentable {k c : ℕ} (hk : 0 < k) (hc : 1 ≤ c)
    (hc0 : ¬ ∃ l : List ℕ, (∀ d ∈ l, 1 ≤ d ∧ ¬ d ∣ k) ∧ l.sum = c)
    (hc1 : ¬ ∃ l : List ℕ, (∀ d ∈ l, 1 ≤ d ∧ ¬ d ∣ k) ∧ l.sum = c - 1) :
    signedRootCount k c = 0 := by
  have hcoeff := congrArg (PowerSeries.coeff c) (signedRootEGF_eq_one_add_X_mul_exp_missing hk)
  rw [coeff_signedRootEGF, add_mul, one_mul, map_add] at hcoeff
  have hX :
      PowerSeries.coeff c
        (PowerSeries.X * PowerSeries.subst (missingDivLog k) (PowerSeries.exp ℚ)) =
      PowerSeries.coeff (c - 1) (PowerSeries.subst (missingDivLog k) (PowerSeries.exp ℚ)) := by
    have hc' : c = (c - 1) + 1 := by omega
    conv_lhs => rw [hc']
    exact PowerSeries.coeff_succ_X_mul _ _
  rw [hX, coeff_exp_missingDivLog_eq_zero_of_unrepresentable hc0,
    coeff_exp_missingDivLog_eq_zero_of_unrepresentable hc1, add_zero] at hcoeff
  have hfac_ne : (Nat.factorial c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
  have hq : (signedRootCount k c : ℚ) = 0 := (div_eq_zero_iff.mp hcoeff).resolve_right hfac_ne
  exact Int.cast_eq_zero.mp hq

/-- If `c * (c - 1) ∣ k` and every integer in `[1, c / 2]` divides `k`, then
`signedRootCount k c = 0`. -/
theorem signedRootCount_eq_zero_of_lcm_half {k c : ℕ} (hk : 0 < k) (hc : 2 ≤ c)
    (hcc : c * (c - 1) ∣ k) (hhalf : ∀ d, 1 ≤ d → d ≤ c / 2 → d ∣ k) :
    signedRootCount k c = 0 := by
  have hc_dvd : c ∣ k := dvd_trans (dvd_mul_right c (c - 1)) hcc
  have hcm1_dvd : c - 1 ∣ k := dvd_trans (dvd_mul_left (c - 1) c) hcc
  have hnorep : ∀ m : ℕ, c - 1 ≤ m → m ≤ c →
      ¬ ∃ l : List ℕ, (∀ d ∈ l, 1 ≤ d ∧ ¬ d ∣ k) ∧ l.sum = m := by
    intro m hm1 hm2 ⟨l, hl, hsum⟩
    cases l with
    | nil =>
      simp only [List.sum_nil] at hsum
      omega
    | cons d₁ t =>
      cases t with
      | nil =>
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        have hd1 := (hl d₁ (by simp)).2
        have hcases : d₁ = c - 1 ∨ d₁ = c := by omega
        rcases hcases with rfl | rfl
        · exact hd1 hcm1_dvd
        · exact hd1 hc_dvd
      | cons d₂ t' =>
        have hd1 := hl d₁ (by simp)
        have hd2 := hl d₂ (by simp)
        have hgt1 : c / 2 < d₁ := by
          by_contra hle
          exact hd1.2 (hhalf d₁ hd1.1 (by omega))
        have hgt2 : c / 2 < d₂ := by
          by_contra hle
          exact hd2.2 (hhalf d₂ hd2.1 (by omega))
        simp only [List.sum_cons] at hsum
        omega
  exact signedRootCount_eq_zero_of_unrepresentable hk (by omega)
    (hnorep c (by omega) le_rfl)
    (hnorep (c - 1) le_rfl (by omega))

/-- For `c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`, divisibility `c * (c - 1) ∣ k` alone forces
`signedRootCount k c = 0`. -/
theorem signedRootCount_eq_zero_of_dvd_small {k c : ℕ} (hk : 0 < k)
    (hc : c ∈ ({2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ)) (hdvd : c * (c - 1) ∣ k) :
    signedRootCount k c = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact signedRootCount_eq_zero_of_lcm_half hk (by omega) hdvd (fun d hd1 hd2 => by
      have : d = 1 := by omega
      subst this; exact one_dvd k)
  · exact signedRootCount_eq_zero_of_lcm_half hk (by omega) hdvd (fun d hd1 hd2 => by
      have : d = 1 := by omega
      subst this; exact one_dvd k)
  · exact signedRootCount_eq_zero_of_lcm_half hk (by omega) hdvd (fun d hd1 hd2 => by
      have h : d = 1 ∨ d = 2 := by omega
      rcases h with rfl | rfl
      · exact one_dvd k
      · exact dvd_trans (by decide : (2 : ℕ) ∣ 4 * (4 - 1)) hdvd)
  · exact signedRootCount_eq_zero_of_lcm_half hk (by omega) hdvd (fun d hd1 hd2 => by
      have h : d = 1 ∨ d = 2 := by omega
      rcases h with rfl | rfl
      · exact one_dvd k
      · exact dvd_trans (by decide : (2 : ℕ) ∣ 5 * (5 - 1)) hdvd)
  · exact signedRootCount_eq_zero_of_lcm_half hk (by omega) hdvd (fun d hd1 hd2 => by
      have h : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases h with rfl | rfl | rfl
      · exact one_dvd k
      · exact dvd_trans (by decide : (2 : ℕ) ∣ 6 * (6 - 1)) hdvd
      · exact dvd_trans (by decide : (3 : ℕ) ∣ 6 * (6 - 1)) hdvd)
  · exact signedRootCount_eq_zero_of_lcm_half hk (by omega) hdvd (fun d hd1 hd2 => by
      have h : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases h with rfl | rfl | rfl
      · exact one_dvd k
      · exact dvd_trans (by decide : (2 : ℕ) ∣ 7 * (7 - 1)) hdvd
      · exact dvd_trans (by decide : (3 : ℕ) ∣ 7 * (7 - 1)) hdvd)
  · exact signedRootCount_eq_zero_of_lcm_half hk (by omega) hdvd (fun d hd1 hd2 => by
      have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
      rcases h with rfl | rfl | rfl | rfl
      · exact one_dvd k
      · exact dvd_trans (by decide : (2 : ℕ) ∣ 9 * (9 - 1)) hdvd
      · exact dvd_trans (by decide : (3 : ℕ) ∣ 9 * (9 - 1)) hdvd
      · exact dvd_trans (by decide : (4 : ℕ) ∣ 9 * (9 - 1)) hdvd)
  · have hmem : ∀ d : ℕ, 1 ≤ d → d ≤ 10 → ¬ d ∣ k → d = 4 ∨ d = 7 ∨ d = 8 := by
      intro d hd1 hd10 hnd
      have hnd90 : ¬ d ∣ 90 := fun h => hnd (dvd_trans h hdvd)
      interval_cases d <;> simp_all
    have hnorep : ∀ m : ℕ, (m = 9 ∨ m = 10) →
        ¬ ∃ l : List ℕ, (∀ d ∈ l, 1 ≤ d ∧ ¬ d ∣ k) ∧ l.sum = m := by
      intro m hm ⟨l, hl, hsum⟩
      have hall : ∀ d ∈ l, d = 4 ∨ d = 7 ∨ d = 8 := by
        intro d hdl
        have hle : d ≤ l.sum := List.le_sum_of_mem hdl
        exact hmem d (hl d hdl).1 (by omega) (hl d hdl).2
      match l with
      | [] =>
        simp only [List.sum_nil] at hsum
        omega
      | [a] =>
        have ha := hall a (by simp)
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        omega
      | [a, b] =>
        have ha := hall a (by simp)
        have hb := hall b (by simp)
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        omega
      | a :: b :: d :: t =>
        have ha := hall a (by simp)
        have hb := hall b (by simp)
        have hd' := hall d (by simp)
        simp only [List.sum_cons] at hsum
        omega
    exact signedRootCount_eq_zero_of_unrepresentable hk (by omega)
      (hnorep 10 (Or.inr rfl))
      (hnorep 9 (Or.inl rfl))

end PermRootParity
