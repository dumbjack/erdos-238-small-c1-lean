# Erdős Problem 238 — Long Runs of Consecutive Primes with Gaps Exceeding $c_2$ (Small $c_1$) (Lean 4)

A Lean 4 formalization by **Gemini Neon** (under the direction of **洪浩淼 (Hong Haomiao)**, `@dumbjack`) of `Erdos238.erdos_238.variants.small_c1` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/238.lean) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Target Theorem

For every $c_2 > 0$, there exists sufficiently small $c_1 > 0$ such that for all sufficiently large $x$, there exist $k > c_1 \log x$ consecutive primes $p_m, p_{m+1}, \dots, p_{m+k-1} \le x$ whose consecutive gaps all satisfy $p_{m+i+1} - p_{m+i} > c_2$ ([erdosproblems.com/238](https://www.erdosproblems.com/238)).

In Lean 4 (`Challenge.lean` / `Solution.lean`):
```lean
noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

theorem erdos_238.variants.small_c1 : ∀ c₂ > 0, ∀ᶠ c₁ in 𝓝[>] 0, ∀ᶠ (x : ℝ) in atTop, ∃ (k : ℕ),
    c₁ * log x < k ∧ ∃ f : Fin k → ℕ, ∃ m, (∀ i, f i ≤ x ∧ f i = (m + i.1).nth Nat.Prime)
    ∧ ∀ i : Fin (k - 1), c₂ < primeGap (m + i.1)
```

## Proof Overview (`Solution.lean`)

1. **Self-contained finitary Selberg upper-bound sieve for shifted primes**:
   - Implements the Selberg $\Lambda^2$-sieve for $n(n + d)$ ($2 \mid d$, $d \ge 2$) with CRT residue counting, periodicity error bounds, $|\lambda_m| \le 1$, exact quadratic-form diagonalization to $1/G$, and a finitary lower bound $G \ge ((\varphi(d)/d)\log M)^2$, yielding the explicit shifted-prime bound
     $$|\{p \in [1, X] : p,\; p+d \text{ prime}\}| \le 40000 \left(\frac{d}{\varphi(d)}\right)^2 \frac{X}{(\log X)^2}$$
     for all $X \ge 2^{16}$ and even $d \ge 2$.
2. **Counting small prime gaps**:
   - Summing over all even $d \in [2, c_2]$ (plus at most $1$ for the gap $p_1 - p_0 = 3 - 2$) bounds the number $B$ of indices $j < \pi(\lfloor x \rfloor) - 1$ with `primeGap j ≤ c₂` by $B + 1 \le (40000\,c_2^3 + 2) X / (\log X)^2$.
3. **Pigeonhole + Chebyshev lower bound**:
   - Proves `exists_good_run`: $B$ bad gaps partition $\pi(X)$ consecutive primes into at most $B + 1$ runs with no bad gaps inside each run, yielding a run of length $k \ge \pi(X) / (B + 1)$.
   - Applying Chebyshev's lower bound (`Chebyshev.pi_ge_of_four_le`) $\pi(X) \ge X \log 2 / \log X$ gives
     $$k \ge \frac{\log 2}{40000\,c_2^3 + 2} \log X > c_1 \log x$$
     for all $c_1 \in \bigl(0,\; \frac{\log 2}{2(40000\,c_2^3 + 2)}\bigr)$ and all $x \ge 10^5$.

## Verification & Build

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` (0 errors, 0 warnings, 0 `sorry`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only
- **Statement Parity**: `set_option pp.all true` 0-diff match between `Challenge.lean` and `Solution.lean`

## Attribution & License

- **Formalization**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`)
- **Original Problem**: Paul Erdős (`erdosproblems.com/238`)
- **Upstream Statement**: `google-deepmind/formal-conjectures` (`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`)
- **License**: Apache-2.0 (`LICENSE`)
