# Parity of $k$-th roots of permutations (Rivera Conjecture 1.4)

This note gives a self-contained mathematical proof resolving Conjecture 1.4 of Luis Manuel Rivera (`arXiv:2611.38356v1`) as formalized in Lean 4 (`v4.35.0`) in this repository. Each result names its corresponding Lean declaration in the `PermRootParity` namespace.

---

## 1. Statement and context

For natural numbers $k$ and $c$, define the **signed $k$-th root enumerator** (*Lean:* `PermRootParity.signedRootCount`) by
$$T_k(c) := \sum_{\substack{\pi \in S_c \\ \pi^k = 1}} \operatorname{sgn}(\pi) \in \mathbb{Z},$$
where $S_c$ is the symmetric group on $\{0, \dots, c - 1\}$ (`Equiv.Perm (Fin c)`). The integer $T_k(c)$ equals the number of even $k$-th roots of the identity in $S_c$ minus the number of odd $k$-th roots. Thus $T_k(c) = 0$ holds if and only if $S_c$ has equally many even and odd $k$-th roots of the identity.

In *On the parity of $k$th roots of permutations* (`arXiv:2611.38356v1`, 27 November 2026), Luis Manuel Rivera proved via cyclic conjugation modulo odd primes that $T_k(c) = 0$ forces $\operatorname{rad}(c(c - 1)) \mid k$ (Corollary 1.3), conjectured that $c(c - 1) \mid k$ for every even $k$ and $c \ge 2$ (Conjecture 1.4), verified this conjecture for $c \le 40$ (Proposition 1.5), and recorded the exact equivalence $T_k(c) = 0 \iff c(c - 1) \mid k$ for small $c$ (Table 2) as well as the $\{2, 3\}$-smooth zero classification (Section 1 and Table 1).

**Theorem 1 (Resolution of Rivera Conjecture 1.4)** (*Lean:* `PermRootParity.signedRootCount_eq_zero_dvd`).
*For every positive integer $k$ and every integer $c \ge 2$, if $T_k(c) = 0$, then $c(c - 1) \mid k$.*

For odd $k$, every permutation $\pi \in S_c$ with $\pi^k = 1$ satisfies $\operatorname{sgn}(\pi)^k = 1$, hence $\operatorname{sgn}(\pi) = 1$, so $T_k(c) \ge 1$ because the identity permutation contributes $1$ (*Lean:* `PermRootParity.signedRootCount_pos_of_odd`). Theorem 1 therefore resolves Rivera's even-$k$ Conjecture 1.4 and holds unconditionally for all $k \ge 1$.

The formalization also proves the exact divisibility equivalence for small $c$ and exact zero classifications for $2$-smooth and $\{2, 3\}$-smooth exponents:

- **Small-$c$ equivalence** (*Lean:* `PermRootParity.signedRootCount_eq_zero_iff_dvd_of_mem_small`). For every $k \ge 1$ and $c \in \{2, 3, 4, 5, 6, 7, 9, 10\}$, $T_k(c) = 0 \iff c(c - 1) \mid k$.
- **$2$-smooth zeros** (*Lean:* `PermRootParity.signedRootCount_two_pow_eq_zero_iff`). For $a \ge 1$ and $c \ge 2$, $T_{2^a}(c) = 0 \iff c = 2$.
- **$\{2, 3\}$-smooth zeros** (*Lean:* `PermRootParity.signedRootCount_two_three_smooth_eq_zero_iff`). For $a \ge 1$, $b \ge 0$, and $c \ge 2$, $T_{2^a 3^b}(c) = 0$ holds if and only if $c = 2$, or ($c = 3$ and $b \ge 1$), or ($c = 4$ and $a \ge 2, b \ge 1$), or ($c = 9$ and $a \ge 3, b \ge 2$).

The proof runs entirely in the formal power series ring $\mathbb{Q}\llbracket X \rrbracket$, using rational $p$-integrality $\mathbb{Z}_{(p)} = \{x \in \mathbb{Q} : p \nmid x.\mathrm{den}\}$ (*Lean:* `PermRootParity.IsPIntegral`) without complex analysis or $p$-adic topology:

- Section 2 derives the cycle-removal recurrence, the formal exponential generating function $F_k(X) = \exp(L_k(X))$, and the complementary missing-divisor identity in `PermRootParity/Recurrence.lean`.
- Section 3 develops formal exponential algebra, Dwork's lemma for all primes $p$ (including $p = 2$), and the exact $p$-adic valuations of $E_p(X)^\beta$ in `PermRootParity/DworkArtinHasse.lean`.
- Section 4 proves the three-regime Artin-Hasse factorization $F_k(X) = G_{p,k}(X) H_{p,k}(X^{p^{v+1}})$ and exact $p$-adic valuation formulas for $T_k(c)$ in `PermRootParity/PadicValuation.lean`.
- Section 5 proves Theorem 1, the small-$c$ and smooth-exponent classifications, and conceptual $p$-adic obstructions at $(k, c) = (56, 8)$ and $(110, 11)$ in `PermRootParity/MainTheorems.lean`.

---

## 2. Cycle-removal recurrence, exponential formula, and missing divisors

Define the exponential generating function and finite logarithmic polynomial in $\mathbb{Q}\llbracket X \rrbracket$ (*Lean:* `PermRootParity.signedRootEGF`, `PermRootParity.signedRootLogPoly`):
$$F_k(X) := \sum_{c = 0}^{\infty} \frac{T_k(c)}{c!} X^c, \qquad L_k(X) := \sum_{d \mid k} \frac{(-1)^{d - 1}}{d} X^d.$$
Direct evaluation gives $T_k(0) = 1$, $T_k(1) = 1$, $T_k(2) = 0$ for even $k$, and $T_k(2) = 1$ for odd $k$ (*Lean:* `PermRootParity.signedRootCount_zero`, `PermRootParity.signedRootCount_one`, `PermRootParity.signedRootCount_two`, `PermRootParity.signedRootCount_two_of_odd`).

### 2.1 Cycle-removal recurrence and formal ODE

**Proposition 2.1 (Cycle-removal recurrence)** (*Lean:* `PermRootParity.signedRootCount_succ`).
*For every positive integer $k$ and every $n \ge 0$,*
$$T_k(n + 1) = \sum_{\substack{g \mid k \\ g \le n + 1}} (-1)^{g - 1} (n)_{g - 1}\, T_k(n + 1 - g),$$
*where $(n)_{g - 1} = n(n - 1)\cdots(n - g + 2)$ is the falling factorial (`Nat.descFactorial n (g - 1)`).*

*Proof.* Partition the set $\{\pi \in S_{n + 1} : \pi^k = 1\}$ by the orbit length $g := \operatorname{minimalPeriod}(\pi, n)$ of the distinguished element $n \in \mathrm{Fin}(n + 1)$. Since $\pi^k = 1$, $g$ satisfies $1 \le g \le n + 1$ and $g \mid k$. For each such $g$, a permutation $\pi$ with $\pi^k = 1$ and orbit length $g$ at $n$ is uniquely specified by:
1. the ordered list of the remaining $g - 1$ elements $(\pi(n), \pi^2(n), \dots, \pi^{g - 1}(n))$, which is an injection $\mathrm{Fin}(g - 1) \hookrightarrow \mathrm{Fin}\, n$ (there are $(n)_{g - 1}$ such injections), and
2. the restriction $\sigma$ of $\pi$ to the complement of the orbit, identified with a permutation in $S_{n + 1 - g}$ satisfying $\sigma^k = 1$.

Because the $g$-cycle on the orbit is disjoint from the complement permutation $\sigma$ and has sign $(-1)^{g - 1}$, we obtain $\operatorname{sgn}(\pi) = (-1)^{g - 1} \operatorname{sgn}(\sigma)$. Summing over this bijection (`cycleDecompEquiv`) yields the recurrence. $\square$

Evaluating Proposition 2.1 at $n = 2$ for even $k > 0$ gives $T_k(3) = -2$ if $3 \nmid k$ and $T_k(3) = 0$ if $3 \mid k$ (*Lean:* `PermRootParity.signedRootCount_three_of_not_dvd`, `PermRootParity.signedRootCount_three_of_dvd`).

Dividing the recurrence by $n!$ and comparing coefficients of $X^n$ produces the formal differential equation (*Lean:* `PermRootParity.derivative_signedRootEGF`):
$$F_k'(X) = L_k'(X)\, F_k(X), \qquad F_k(0) = 1.$$
By uniqueness of formal ODE solutions with constant term $1$ (*Lean:* `PermRootParity.powerSeries_eq_of_derivative_eq_mul`), it follows that (*Lean:* `PermRootParity.signedRootEGF_eq_formalExp`)
$$F_k(X) = \exp(L_k(X)),$$
where $\exp(A) := \mathrm{subst}(A, \mathrm{PowerSeries.exp}\;\mathbb{Q})$ (*Lean:* `PermRootParity.formalExp`).

### 2.2 Complementary missing-divisor factorization

Define the non-divisor logarithmic series (*Lean:* `PermRootParity.missingDivLog`):
$$M_k(X) := \sum_{\substack{d \ge 1 \\ d \nmid k}} \frac{(-1)^d}{d} X^d.$$
Its derivative satisfies
$$L_k'(X) - M_k'(X) = \sum_{n = 0}^{\infty} (-1)^n X^n = (1 + X)^{-1},$$
so $(1 + X) L_k'(X) = 1 + (1 + X) M_k'(X)$. Both $F_k(X)$ and $G_k(X) := (1 + X)\exp(M_k(X))$ satisfy the linear differential equation $(1 + X) Y'(X) = (1 + (1 + X) M_k'(X)) Y(X)$ with constant term $1$. Strong induction on coefficients of $F_k - G_k$ proves the complementary factorization (*Lean:* `PermRootParity.signedRootEGF_eq_one_add_X_mul_exp_missing`):
$$F_k(X) = (1 + X)\exp(M_k(X)).$$

**Corollary 2.2 (Unrepresentability sufficiency)** (*Lean:* `PermRootParity.signedRootCount_eq_zero_of_unrepresentable`).
*Let $k \ge 1$ and $c \ge 1$. If neither $c$ nor $c - 1$ can be written as a sum of positive integers that do not divide $k$, then $T_k(c) = 0$.*

*Proof.* Every nonzero term $[X^n](M_k(X)^m)$ yields a list of $m$ positive non-divisors of $k$ summing to $n$. Hence $[X^c]\exp(M_k(X)) = 0$ and $[X^{c - 1}]\exp(M_k(X)) = 0$, so $[X^c] F_k(X) = 0$ and $T_k(c) = 0$. $\square$

In particular, if $c(c - 1) \mid k$ and every $d \in [1, \lfloor c / 2 \rfloor]$ divides $k$, then no nonempty sum of positive non-divisors of $k$ can equal $c$ or $c - 1$ (a single non-divisor cannot equal $c$ or $c - 1$, and any sum of two or more non-divisors exceeds $2(\lfloor c / 2 \rfloor + 1) > c$), giving $T_k(c) = 0$ (*Lean:* `PermRootParity.signedRootCount_eq_zero_of_lcm_half`). For $c = 10$ with $90 \mid k$, the only non-divisors of $k$ in $[1, 10]$ lie in $\{4, 7, 8\}$, and no sum from $\{4, 7, 8\}$ equals $9$ or $10$. Together these cover every $c \in \{2, 3, 4, 5, 6, 7, 9, 10\}$ (*Lean:* `PermRootParity.signedRootCount_eq_zero_of_dvd_small`).

---

## 3. Dwork's lemma and the Artin-Hasse exponential

Let $p$ be a prime. A rational number $x \in \mathbb{Q}$ is **$p$-integral** (*Lean:* `PermRootParity.IsPIntegral`) if $p$ does not divide its reduced denominator $x.\mathrm{den}$; equivalently, $\nu_p(x) \ge 0$ (*Lean:* `PermRootParity.isPIntegral_iff_padicValRat_nonneg`). The $p$-integral rationals form a subring $\mathbb{Z}_{(p)} \subset \mathbb{Q}$.

### 3.1 Formal exponential algebra

For $A, B \in X \mathbb{Q}\llbracket X \rrbracket$, formal ODE uniqueness (`PermRootParity.powerSeries_eq_of_derivative_eq_mul`) gives:
- $\exp(0) = 1$, $\exp(A + B) = \exp(A)\exp(B)$, $\exp(A)^m = \exp(mA)$, and $\exp(A(X^d)) = \exp(A)(X^d)$ (*Lean:* `PermRootParity.formalExp_zero`, `PermRootParity.formalExp_add`, `PermRootParity.formalExp_sum`, `PermRootParity.formalExp_pow`, `PermRootParity.formalExp_expand`).
- For every $\alpha \in \mathbb{Q}$ and $A \in X \mathbb{Q}\llbracket X \rrbracket$, setting $Y := \exp(A) - 1$, the binomial series $(1 + X)^\alpha = \sum_{m \ge 0} \binom{\alpha}{m} X^m$ satisfies $(1 + X) \frac{d}{dX}(1 + X)^\alpha = \alpha (1 + X)^\alpha$. Substituting $Y$ and canceling the unit $\exp(A)$ shows that $(1 + Y)^\alpha$ satisfies the same ODE as $\exp(\alpha A)$ with constant term $1$, proving (*Lean:* `PermRootParity.formalExp_smul_eq_binomialSeries`)
$$\exp(\alpha A) = \sum_{m = 0}^{\infty} \binom{\alpha}{m} (\exp(A) - 1)^m.$$

### 3.2 Dwork's lemma for every prime

**Theorem 3.1 (Dwork's lemma)** (*Lean:* `PermRootParity.isPIntegral_of_dwork`).
*Let $p$ be a prime, and let $A, B \in 1 + X \mathbb{Q}\llbracket X \rrbracket$ satisfy $A(X)^p = A(X^p)\, B(X)$. Suppose that $[X^n] B / p \in \mathbb{Z}_{(p)}$ for every $n \ge 1$. Then $[X^n] A \in \mathbb{Z}_{(p)}$ for every $n \ge 0$.*

*Proof.* We induct strongly on $n$. The base case $n = 0$ holds because $[X^0] A = 1$. For $n \ge 1$, let $P := \mathrm{trunc}_n(A) \in \mathbb{Q}[X]$ be the polynomial truncation of $A$ below degree $n$; every coefficient of $P$ lies in $\mathbb{Z}_{(p)}$ by the induction hypothesis. Writing $A = S X^n + P$ with $S(0) = [X^n] A$, expanding $(S X^n + P)^p$ by the binomial theorem shows that every term with exponent $k \ge 2$ has $X$-degree at least $2n > n$, leaving
$$[X^n](A^p) = p\,[X^n] A + [X^n](P^p).$$
Comparing with $[X^n](A(X^p) B(X))$ and noting $[X^n] A(X^p) = [X^n] P(X^p)$ (since $n / p < n$) yields
$$[X^n] A = -\frac{[X^n](P^p) - [X^n](P(X^p))}{p} + \sum_{k = 0}^{n - 1} [X^k](A(X^p)) \cdot \frac{[X^{n - k}] B}{p}.$$
Each term in the sum is $p$-integral by the induction hypothesis and the hypothesis on $B$. For the first term, let $D := \prod_{k \in \mathrm{supp}(P)} (P_k.\mathrm{den})$, so $p \nmid D$ and $Q := D \cdot P \in \mathbb{Z}[X]$. Over $\mathbb{F}_p[X]$, Frobenius gives $Q(X)^p \equiv Q(X^p) \pmod p$, so $D^p [X^n](P^p) - D [X^n](P(X^p)) \in p \mathbb{Z}$. By Fermat's little theorem, $D^p - D \in p \mathbb{Z}$. Subtracting $(D^p - D)[X^n](P(X^p))$ and dividing by $p D^p$ shows that $([X^n](P^p) - [X^n](P(X^p))) / p \in \mathbb{Z}_{(p)}$. $\square$

The set of series $B \in 1 + p X \mathbb{Z}_{(p)}\llbracket X \rrbracket$ is closed under products (*Lean:* `PermRootParity.isPIntegral_div_p_mul`, `PermRootParity.isPIntegral_div_p_prod`), and for every $\alpha \in \mathbb{Z}_{(p)}$ and $d \ge 1$, the series $\exp(\alpha p X^d)$ lies in $1 + p X \mathbb{Z}_{(p)}\llbracket X \rrbracket$ because $\nu_p(k!) < k$ for all $k \ge 1$ (*Lean:* `PermRootParity.isPIntegral_formalExp_p_smul_X_pow`).

### 3.3 The Artin-Hasse exponential and exact binomial-series valuations

Define the Artin-Hasse logarithm and exponential (*Lean:* `PermRootParity.artinHasseLog`, `PermRootParity.artinHasse`):
$$\ell_p(X) := \sum_{j = 0}^{\infty} \frac{X^{p^j}}{p^j}, \qquad E_p(X) := \exp(\ell_p(X)).$$
They satisfy $p\,\ell_p(X) = \ell_p(X^p) + p X$ (*Lean:* `PermRootParity.p_smul_artinHasseLog_eq`), hence $E_p(X)^p = E_p(X^p)\exp(p X)$. Applying Theorem 3.1 gives $E_p(X) \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$ (*Lean:* `PermRootParity.isPIntegral_artinHasse`), with $[X^1] E_p(X) = 1$ (*Lean:* `PermRootParity.coeff_one_artinHasse`).

Define the target valuation floor (*Lean:* `PermRootParity.pValFloor`):
$$\phi_{p, v}(n) := -(n(v + 1) + \nu_p(n!)).$$
It satisfies $\phi_{p,v}(0) = 0$, strict antitonicity $\phi_{p,v}(n) < \phi_{p,v}(m)$ for $m < n$, superadditivity $\phi_{p,v}(a + b) \le \phi_{p,v}(a) + \phi_{p,v}(b)$, and step size $\phi_{p,v}(n - 1) - \phi_{p,v}(n) = v + 1 + \nu_p(n)$ for $n \ge 1$ (*Lean:* `PermRootParity.pValFloor_zero`, `PermRootParity.pValFloor_strictAnti`, `PermRootParity.pValFloor_superadd`, `PermRootParity.pValFloor_sub_pred`).

**Proposition 3.2 (Exact valuation of $E_p(X)^\beta$)** (*Lean:* `PermRootParity.padicValRat_coeff_binomialSeries_artinHasse`).
*Let $p$ be a prime, $v \ge 0$, $\varepsilon \in \{1, -1\}$, and $u \ge 1$ with $p \nmid u$. Set $\beta := \varepsilon / (u p^{v + 1})$. Then for every $n \ge 0$,*
$$[X^n] \exp(\beta\, \ell_p(X)) \neq 0 \qquad \text{and} \qquad \nu_p\!\left([X^n] \exp(\beta\, \ell_p(X))\right) = \phi_{p, v}(n).$$

*Proof.* First, for every $m \ge 0$, induction via $\binom{\beta}{m + 1} = \frac{\beta - m}{m + 1}\binom{\beta}{m}$ and $\nu_p(\beta - m) = -(v + 1)$ (since $\varepsilon - m u p^{v + 1} \equiv \varepsilon \not\equiv 0 \pmod p$) shows $\binom{\beta}{m} \neq 0$ and $\nu_p\binom{\beta}{m} = \phi_{p,v}(m)$. Now set $Y := E_p(X) - 1 \in X \mathbb{Z}_{(p)}\llbracket X \rrbracket$. Since $[X^1] Y = 1$, we have $[X^n](Y^n) = 1$ and $[X^n](Y^m) = 0$ for $m > n$, while $[X^n](Y^m) \in \mathbb{Z}_{(p)}$ for all $m$. By `PermRootParity.formalExp_smul_eq_binomialSeries`,
$$[X^n] \exp(\beta\, \ell_p(X)) = \binom{\beta}{n} + \sum_{m = 0}^{n - 1} \binom{\beta}{m} [X^n](Y^m).$$
For every $m < n$, strict antitonicity gives $\nu_p\!\left(\binom{\beta}{m}[X^n](Y^m)\right) \ge \phi_{p,v}(m) > \phi_{p,v}(n) = \nu_p\binom{\beta}{n}$. By the strict ultrametric triangle inequality, the leading term $\binom{\beta}{n}$ determines both nonvanishing and the exact $p$-adic valuation. $\square$

---

## 4. Artin-Hasse factorization and exact $p$-adic valuations

Fix a positive integer $k$ and a prime $p$. Write $v := \nu_p(k)$, $m := k / p^v$ (so $p \nmid m$ and $m \ge 1$), and $q := p^{v + 1}$. Every divisor $d \mid k$ writes uniquely as $d = u p^j$ with $u \mid m$ and $0 \le j \le v$, so
$$L_k(X) = \sum_{u \mid m} \sum_{j = 0}^{v} \frac{(-1)^{u p^j - 1}}{u p^j} X^{u p^j}.$$

### 4.1 Three-regime factorization

The sign $(-1)^{u p^j - 1}$ behaves in three regimes (*Lean:* `PermRootParity.FactorizationMode`, `PermRootParity.factorizationMode`):

1. **Odd prime ($p \neq 2$):** $(-1)^{u p^j - 1} = (-1)^{u - 1}$ for all $j \ge 0$. Telescoping gives
   $$\sum_{j = 0}^{v} \frac{(-1)^{u - 1}}{u p^j} X^{u p^j} = \frac{(-1)^{u - 1}}{u} \ell_p(X^u) + \frac{(-1)^u}{u q} \ell_p(X^{u q}).$$
2. **Even prime, even $k$ ($p = 2$, $2 \mid k$):** Every $u \mid m$ is odd, so the $j = 0$ sign is $+1$ while every $j \ge 1$ sign is $-1$. Telescoping gives
   $$\frac{X^u}{u} - \sum_{j = 1}^{v} \frac{X^{u 2^j}}{u 2^j} = \left(\frac{2}{u} X^u - \frac{1}{u} \ell_2(X^u)\right) + \frac{1}{u q} \ell_2(X^{u q}).$$
3. **Even prime, odd $k$ ($p = 2$, $2 \nmid k$):** Here $v = 0$, $q = 2$, and every $u \mid m$ is odd, so
   $$\frac{X^u}{u} = \frac{1}{u} \ell_2(X^u) - \frac{1}{u \cdot 2} \ell_2(X^{2 u}).$$

Define the base and tail factors (*Lean:* `PermRootParity.artinHasseBaseFactor`, `PermRootParity.artinHasseTailFactor`):
$$G_{p, k}(X) := \exp\!\left(\sum_{u \mid m} \mathrm{baseLogTerm}(u)\right), \qquad H_{p, k}(X) := \exp\!\left(\sum_{u \mid m} \frac{\varepsilon_u}{u q} \ell_p(X^u)\right),$$
where $\varepsilon_u \in \{1, -1\}$ (`PermRootParity.tailSign`) equals $(-1)^u$ in regime 1, $+1$ in regime 2, and $-1$ in regime 3. Summing the telescoping identity over $u \mid m$ and applying `PermRootParity.formalExp_add` and `PermRootParity.formalExp_expand` yields the factorization (`signedRootEGF_eq_artinHasse_factorization` in `PermRootParity/PadicValuation.lean`):
$$F_k(X) = G_{p, k}(X) \cdot H_{p, k}(X^q).$$

### 4.2 $p$-integrality of $G_{p, k}$ and exact valuations of $H_{p, k}$

- **$p$-integrality of $G_{p, k}$:** Using $p\,\ell_p(X^u) = \ell_p(X^{p u}) + p X^u$, the Dwork remainder $R_u(X) := p\,\mathrm{baseLogTerm}(u) - \mathrm{baseLogTerm}(u)(X^p)$ equals:
  - $\frac{(-1)^{u - 1}}{u} p X^u$ in regime 1,
  - $\frac{2}{u} X^u - \frac{2}{u} X^{2 u}$ in regime 2,
  - $\frac{2}{u} X^u$ in regime 3
  (*Lean:* `PermRootParity.baseDworkRemainder`). Since $p \nmid u$, every factor $\exp(R_u)$ belongs to $1 + p X \mathbb{Z}_{(p)}\llbracket X \rrbracket$, hence so does $B := \prod_{u \mid m} \exp(R_u)$. Since $G_{p, k}(X)^p = G_{p, k}(X^p) B(X)$, Theorem 3.1 proves $G_{p, k}(X) \in \mathbb{Z}_{(p)}\llbracket X \rrbracket$ (`isPIntegral_artinHasseBaseFactor`). In particular, because $H_{p, k}(X^q) \equiv 1 \pmod{X^q}$, the first $q$ coefficients $[X^r] F_k(X)$ ($0 \le r < q$) are $p$-integral (*Lean:* `PermRootParity.isPIntegral_coeff_signedRootEGF_of_lt`), giving $\nu_p(r!) \le \nu_p(T_k(r))$ whenever $T_k(r) \neq 0$ (*Lean:* `PermRootParity.padicValNat_factorial_le_padicValInt_signedRootCount_of_lt`).

- **Exact valuations of $H_{p, k}$:** Factor $H_{p, k}(X) = F_1(X) \cdot H_{\mathrm{rest}}(X)$, where $F_1(X) = \exp\!\left(\frac{\varepsilon_1}{q} \ell_p(X)\right)$ and $H_{\mathrm{rest}}(X) = \prod_{u \mid m,\, u \ge 2} \exp\!\left(\frac{\varepsilon_u}{u q} \ell_p(X^u)\right)$. By Proposition 3.2, every $[X^a] F_1$ is nonzero with valuation $\phi_{p, v}(a)$. For each $u \ge 2$, the $s$-th coefficient of $\exp\!\left(\frac{\varepsilon_u}{u q} \ell_p(X^u)\right)$ vanishes unless $u \mid s$, in which case its valuation is $\phi_{p, v}(s / u) \ge \phi_{p, v}(\lfloor s / 2 \rfloor)$. Superadditivity and antitonicity of $\phi_{p, v}$ preserve the lower bound $\nu_p([X^s] H_{\mathrm{rest}}) \ge \phi_{p, v}(\lfloor s / 2 \rfloor)$ across products. In the convolution
  $$[X^n] H_{p, k} = [X^n] F_1 + \sum_{a = 0}^{n - 1} ([X^a] F_1)([X^{n - a}] H_{\mathrm{rest}}),$$
  every term with $a < n$ satisfies $a + \lfloor (n - a) / 2 \rfloor < n$, hence has valuation at least $\phi_{p, v}(a) + \phi_{p, v}(\lfloor (n - a) / 2 \rfloor) \ge \phi_{p, v}(a + \lfloor (n - a) / 2 \rfloor) > \phi_{p, v}(n)$. Thus $[X^n] H_{p, k} \neq 0$ and $\nu_p([X^n] H_{p, k}) = \phi_{p, v}(n)$ for every $n \ge 0$ (`padicValRat_coeff_artinHasseTailFactor`).

### 4.3 Exact $p$-adic valuation theorem for $T_k(c)$

**Theorem 4.1 (Remainder valuation theorem)** (*Lean:* `PermRootParity.padicValInt_signedRootCount_eq_of_rem`).
*Let $k \ge 1$, let $p$ be a prime, $v := \nu_p(k)$, $q := p^{v + 1}$, $R \ge 1$, and $0 \le r < q$. Assume $T_k(r) \neq 0$ and*
$$\nu_p(T_k(r)) - \nu_p(r!) < v + 1 + \nu_p(R).$$
*Then $T_k(R q + r) \neq 0$ and*
$$\nu_p(T_k(R q + r)) = \nu_p((R q + r)!) + \phi_{p, v}(R) + \nu_p(T_k(r)) - \nu_p(r!).$$

*Proof.* From $F_k(X) = G_{p, k}(X) H_{p, k}(X^q)$ we obtain
$$[X^{R q + r}] F_k = ([X^r] G_{p, k})([X^R] H_{p, k}) + \sum_{t = 0}^{R - 1} ([X^{(R - t) q + r}] G_{p, k})([X^t] H_{p, k}).$$
Since $r < q$, $[X^r] G_{p, k} = [X^r] F_k = T_k(r) / r! \neq 0$. The leading term $T := ([X^r] G_{p, k})([X^R] H_{p, k})$ is nonzero with valuation
$$\nu_p(T) = \nu_p(T_k(r)) - \nu_p(r!) + \phi_{p, v}(R) < \phi_{p, v}(R - 1),$$
because $\phi_{p, v}(R - 1) - \phi_{p, v}(R) = v + 1 + \nu_p(R)$. For every $t \le R - 1$, $p$-integrality of $G_{p, k}$ and antitonicity of $\phi_{p, v}$ give $\nu_p\!\left(([X^{(R - t) q + r}] G_{p, k})([X^t] H_{p, k})\right) \ge \phi_{p, v}(t) \ge \phi_{p, v}(R - 1) > \nu_p(T)$. By the strict ultrametric triangle inequality, $[X^{R q + r}] F_k \neq 0$ and $\nu_p([X^{R q + r}] F_k) = \nu_p(T)$. Multiplying by $(R q + r)!$ finishes the proof. $\square$

Specializing Theorem 4.1 to $r = 0$ ($T_k(0) = 1$, $0! = 1$, gap $0 < v + 1 + \nu_p(R)$) and $r = 1$ ($T_k(1) = 1$, $1! = 1$, gap $0 < v + 1 + \nu_p(R)$) gives:

**Corollary 4.2 (Prime-power nonvanishing)** (*Lean:* `PermRootParity.padicValInt_signedRootCount_eq_of_dvd`, `PermRootParity.padicValInt_signedRootCount_eq_of_dvd_sub_one`).
*Let $k \ge 1$ and let $p$ be a prime with $q = p^{\nu_p(k) + 1}$. If $c \ge 1$ and $q \mid c$, or if $c \ge 2$ and $q \mid c - 1$, then $T_k(c) \neq 0$ and*
$$\nu_p(T_k(c)) = \nu_p(c!) + \phi_{p, \nu_p(k)}(\lfloor c / q \rfloor).$$

---

## 5. Proof of Theorem 1, smooth classifications, and obstructions

### 5.1 Proof of Rivera Conjecture 1.4

*Proof of Theorem 1 (`PermRootParity.signedRootCount_eq_zero_dvd`).* Let $k \ge 1$, $c \ge 2$, and suppose $T_k(c) = 0$. To prove $c(c - 1) \mid k$, it suffices to show $\nu_p(c(c - 1)) \le \nu_p(k)$ for every prime $p$. Suppose for contradiction that $\nu_p(k) < \nu_p(c(c - 1))$ for some prime $p$, so $q := p^{\nu_p(k) + 1} \mid c(c - 1)$. Because $\gcd(c, c - 1) = 1$, either $p \mid c$ (in which case $\gcd(q, c - 1) = 1$, forcing $q \mid c$) or $p \nmid c$ (in which case $\gcd(q, c) = 1$, forcing $q \mid c - 1$). In either case, Corollary 4.2 yields $T_k(c) \neq 0$, contradicting $T_k(c) = 0$. $\blacksquare$

### 5.2 Small-$c$ equivalence and smooth-exponent classifications

- **Small-$c$ equivalence (`PermRootParity.signedRootCount_eq_zero_iff_dvd_of_mem_small`):** Combines Theorem 1 with `PermRootParity.signedRootCount_eq_zero_of_dvd_small` from Section 2.2.
- **$2$-smooth exponents (`PermRootParity.signedRootCount_two_pow_eq_zero_iff`):** If $T_{2^a}(c) = 0$ with $a \ge 1$ and $c \ge 2$, then $c(c - 1) \mid 2^a$, so both $c$ and $c - 1$ are powers of $2$. Since consecutive integers cannot both be even, $c - 1 = 1$, hence $c = 2$. Conversely, $T_{2^a}(2) = 0$ since $2^a$ is even.
- **$\{2, 3\}$-smooth exponents (`PermRootParity.consecutive_two_three_smooth`, `PermRootParity.signedRootCount_two_three_smooth_eq_zero_iff`):** If $c(c - 1) \mid 2^a 3^b$ with $c \ge 2$, coprimality forces $\{c, c - 1\} = \{2^s, 3^t\}$ (with $c = 2$ when $s = 0$ or $t = 0$).
  - If $c = 3^t$ and $c - 1 = 2^s$ with $s \ge 2$, reducing modulo $4$ forces $t = 2m$, giving $(3^m - 1)(3^m + 1) = 2^s$. Two powers of $2$ differing by $2$ can only be $2$ and $4$, yielding $3^m = 3$ and $c = 9$. The case $s = 1$ gives $c = 3$.
  - If $c = 2^s$ and $c - 1 = 3^t$ with $t \ge 1$, reducing modulo $3$ forces $s = 2m$, giving $(2^m - 1)(2^m + 1) = 3^t$. Two powers of $3$ differing by $2$ can only be $1$ and $3$, yielding $2^m = 2$ and $c = 4$.
  Hence $c \in \{2, 3, 4, 9\}$. Matching the $2$-adic and $3$-adic exponents of $c(c - 1)$ with $2^a 3^b$ and applying `PermRootParity.signedRootCount_eq_zero_of_dvd_small` completes the equivalence.

### 5.3 Conceptual $p$-adic non-sufficiency obstructions

Divisibility $c(c - 1) \mid k$ is not sufficient for $T_k(c) = 0$ at $c = 8$ or $c = 11$, and Theorem 4.1 explains both failures directly without enumerating $S_8$ or $S_{11}$:

- **At $(k, c) = (56, 8)$** (*Lean:* `PermRootParity.signedRootCount_56_8_ne_zero_and_val`): Here $8 \cdot 7 = 56 \mid 56$, $\nu_5(56) = 0$, $q = 5$, and $8 = 1 \cdot 5 + 3$. Since $3 \nmid 56$, $T_{56}(3) = -2$, so $\nu_5(T_{56}(3)) - \nu_5(3!) = 0 < 0 + 1 + \nu_5(1) = 1$. Theorem 4.1 yields $T_{56}(8) \neq 0$ with $\nu_5(T_{56}(8)) = \nu_5(8!) + \phi_{5,0}(1) = 1 - 1 = 0$.
- **At $(k, c) = (110, 11)$** (*Lean:* `PermRootParity.signedRootCount_110_11_ne_zero_and_val`): Here $11 \cdot 10 = 110 \mid 110$, $\nu_2(110) = 1$, $q = 4$, and $11 = 2 \cdot 4 + 3$. Since $3 \nmid 110$, $T_{110}(3) = -2$, so $\nu_2(T_{110}(3)) - \nu_2(3!) = 1 - 1 = 0 < 1 + 1 + \nu_2(2) = 3$. Theorem 4.1 yields $T_{110}(11) \neq 0$ with $\nu_2(T_{110}(11)) = \nu_2(11!) + \phi_{2,1}(2) = 8 - 5 = 3$.

---

## 6. Cross-reference table

| Mathematical result | Lean file | Declaration (`PermRootParity.*`) |
|---|---|---|
| Core definitions (`T_k(c)`, `F_k`, `L_k`, `ℤ_(p)`, `φ_{p,v}`) | `Challenge.lean`, `PermRootParity/Defs.lean` | `signedRootCount`, `signedRootEGF`, `signedRootLogPoly`, `IsPIntegral`, `pValFloor` |
| Elementary values and odd-$k$ positivity | `Challenge.lean`, `PermRootParity/Defs.lean` | `signedRootCount_zero`, `signedRootCount_one`, `signedRootCount_two`, `signedRootCount_two_of_odd`, `signedRootCount_pos_of_odd` |
| Rational $p$-integrality and `pValFloor` laws | `PermRootParity/Defs.lean` | `isPIntegral_iff_padicValRat_nonneg`, `isPIntegral_div_p_iff`, `pValFloor_strictAnti`, `pValFloor_anti`, `pValFloor_superadd`, `pValFloor_sub_pred` |
| Proposition 2.1 (Cycle-removal recurrence) | `PermRootParity/Recurrence.lean` | `signedRootCount_succ` |
| Explicit values at $c = 3$ | `PermRootParity/Recurrence.lean` | `signedRootCount_three_of_not_dvd`, `signedRootCount_three_of_dvd` |
| Formal ODE for `signedRootEGF` | `PermRootParity/Recurrence.lean` | `derivative_signedRootEGF` |
| Complementary missing-divisor factorization | `PermRootParity/Recurrence.lean` | `missingDivLog`, `signedRootEGF_eq_one_add_X_mul_exp_missing` |
| Corollary 2.2 (Unrepresentability and small-$c$ sufficiency) | `PermRootParity/Recurrence.lean` | `signedRootCount_eq_zero_of_unrepresentable`, `signedRootCount_eq_zero_of_lcm_half`, `signedRootCount_eq_zero_of_dvd_small` |
| Formal ODE uniqueness and `formalExp` algebra | `PermRootParity/DworkArtinHasse.lean` | `powerSeries_eq_of_derivative_eq_mul`, `formalExp`, `formalExp_add`, `formalExp_sum`, `formalExp_pow`, `formalExp_expand`, `formalExp_smul_eq_binomialSeries` |
| Theorem 3.1 (Dwork's lemma and `1 + p X ℤ_(p)⟦X⟧` closure) | `PermRootParity/DworkArtinHasse.lean` | `isPIntegral_of_dwork`, `isPIntegral_div_p_mul`, `isPIntegral_div_p_prod`, `isPIntegral_formalExp_p_smul_X_pow` |
| Artin-Hasse exponential and Proposition 3.2 | `PermRootParity/DworkArtinHasse.lean` | `artinHasseLog`, `artinHasse`, `p_smul_artinHasseLog_eq`, `isPIntegral_artinHasse`, `padicValRat_coeff_binomialSeries_artinHasse` |
| Exponential formula `F_k = exp(L_k)` | `PermRootParity/PadicValuation.lean` | `signedRootEGF_eq_formalExp` |
| Three-regime Artin-Hasse factorization data | `PermRootParity/PadicValuation.lean` | `FactorizationMode`, `factorizationMode`, `tailSign`, `baseLogTerm`, `tailLogTerm`, `baseDworkRemainder`, `artinHasseBaseFactor`, `artinHasseTailFactor` |
| $p$-integrality of the first $p^{v + 1}$ coefficients | `PermRootParity/PadicValuation.lean` | `isPIntegral_coeff_signedRootEGF_of_lt`, `padicValNat_factorial_le_padicValInt_signedRootCount_of_lt` |
| Theorem 4.1 and Corollary 4.2 (Exact $p$-adic valuations) | `PermRootParity/PadicValuation.lean` | `padicValInt_signedRootCount_eq_of_rem`, `padicValInt_signedRootCount_eq_of_dvd`, `padicValInt_signedRootCount_eq_of_dvd_sub_one` |
| Theorem 1 (Resolution of Rivera Conjecture 1.4) | `Challenge.lean`, `PermRootParity/MainTheorems.lean` | `signedRootCount_eq_zero_dvd` |
| Small-$c$ exact divisibility equivalence | `Challenge.lean`, `PermRootParity/MainTheorems.lean` | `signedRootCount_eq_zero_iff_dvd_of_mem_small` |
| Exact $2$-smooth and $\{2, 3\}$-smooth zero classifications | `Challenge.lean`, `PermRootParity/MainTheorems.lean` | `signedRootCount_two_pow_eq_zero_iff`, `consecutive_two_three_smooth`, `signedRootCount_two_three_smooth_eq_zero_iff` |
| Conceptual $p$-adic obstructions at $(56, 8)$ and $(110, 11)$ | `PermRootParity/MainTheorems.lean` | `signedRootCount_56_8_ne_zero_and_val`, `signedRootCount_110_11_ne_zero_and_val` |

---

## 7. References and verification note

- L. M. Rivera, *On the parity of $k$th roots of permutations*, `arXiv:2611.38356v1` (27 November 2026). [arXiv:2611.38356v1](https://arxiv.org/abs/2611.38356v1)
- R. M. Adin, P. Hegedűs, and Y. Roichman, *Higher Lie characters and root enumeration in classical Weyl groups*, Journal of Algebra **664** (2025). [DOI: 10.1016/j.jalgebra.2024.10.013](https://doi.org/10.1016/j.jalgebra.2024.10.013)
- R. M. Adin, P. Hegedűs, and Y. Roichman, *Descent set distribution for permutations with cycles of only odd or only even lengths*, Algebraic Combinatorics **9** (2026).
- H. Ishihara, H. Ochiai, Y. Takegahara, and T. Yoshida, *$p$-Divisibility of the Number of Solutions of $x^p = 1$ in a Symmetric Group*, Annals of Combinatorics **5** (2001), no. 2, 197–210. [DOI: 10.1007/PL00001300](https://doi.org/10.1007/PL00001300)

**Prior-work note.** An automated prior-work check on 2026-12-01 across eight venues (arXiv, OpenAlex, Palomar, LeftToSolve, GitHub issues, repositories, code, and upstream PRs) returned `arXiv:2611.38356v1` and Adin-Hegedűs-Roichman (2025) and found no prior proof of Conjecture 1.4.

**Verification and disclosure.** The proof in `Solution.lean`, `PermRootParity.lean`, and `PermRootParity/*.lean` compiles sorry-free under Lean `v4.35.0` using only the standard axioms (`propext`, `Quot.sound`, `Classical.choice`), and `Challenge.lean` matches `Solution.lean` for Palomar Comparator verification (`comparator.json`). The proof and Lean formalization were developed with AI assistance under human supervision and reviewed by automated agents; they have not yet undergone independent human mathematical peer review.
