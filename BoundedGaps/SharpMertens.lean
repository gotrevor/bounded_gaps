/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/

/-
# Sharp Mertens `∑_{n≤x} μ²(n)/φ(n) = log x + O(1)` — algebraic core.

GPY/Maynard sub-step (c) needs the sieve sum `∑μ²/φ ∼ log x` with **leading
coefficient exactly 1** (so `α = I(F)`). The crude two-sided `Θ(log N)` bound in
`BoundedGaps.Mertens` (`mertens_theta_log`, coefficient `≈ e^γ ≠ 1`) is not enough.

The sharp result comes from factoring out `ζ(s+1)` (NOT `ζ(s)`): with
`g(n) = μ²(n)/φ(n)`, the Dirichlet series `∑ g(n) n^{-s} = ζ(s+1)·G(s)` with `G`
convergent near `s=0` and `G(0)=1`. At the arithmetic-function level this is the
factorization `g = u ⋆ B` (`u(n)=1/n`), equivalently — defining `B := μ ⋆ (id·g)` —
the **keystone divisor identity**

  `∑_{e ∣ n} B(e) = n · μ²(n)/φ(n)`.            (★)

This module establishes (★) (pure Dirichlet algebra: `ζ⋆B = (ζ⋆μ)⋆(id·g) = id·g`),
together with `B`'s multiplicativity and explicit prime-power values
`B(1)=1, B(p)=1/(p−1), B(p²)=−p/(p−1), B(p^k)=0 (k≥3)`. The analytic assembly
(reindex `S(x)=∑_{e≤x}(B(e)/e)H(⌊x/e⌋)`, three tail estimates, harmonic bound)
builds on this. See `SHARP_MERTENS_RECONSTRUCTION.md`.
-/
import Mathlib
import BoundedGaps.SingularSeries

open scoped BigOperators
open ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace BoundedGaps.SharpMertens

open BoundedGaps.SingularSeries

/-- The identity arithmetic function over `ℝ`, `idR n = n`. -/
noncomputable def idR : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ), by simp⟩

@[simp] lemma idR_apply (n : ℕ) : idR n = (n : ℝ) := rfl

lemma idR_isMultiplicative : idR.IsMultiplicative := by
  refine ⟨by simp, ?_⟩
  intro m n _
  simp only [idR_apply]
  push_cast; ring

/-- `idG n = n · g(n) = n · μ²(n)/φ(n)`, the pointwise product `id · g`. -/
noncomputable def idG : ArithmeticFunction ℝ := idR.pmul gMoebiusSqTotient

@[simp] lemma idG_apply (n : ℕ) :
    idG n = (n : ℝ) * ((ArithmeticFunction.moebius n : ℝ) ^ 2 / (Nat.totient n : ℝ)) := by
  rw [idG, ArithmeticFunction.pmul_apply, idR_apply, gMoebiusSqTotient_apply]

lemma idG_isMultiplicative : idG.IsMultiplicative :=
  idR_isMultiplicative.pmul gMoebiusSqTotient_isMultiplicative

/-- `B := μ ⋆ (id·g)`, the Möbius inverse of `n ↦ n·μ²(n)/φ(n)`. -/
noncomputable def BSharp : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * idG

lemma BSharp_isMultiplicative : BSharp.IsMultiplicative :=
  (ArithmeticFunction.isMultiplicative_moebius.intCast).mul idG_isMultiplicative

/-- **The clean Dirichlet algebra**: `ζ ⋆ B = (ζ ⋆ μ) ⋆ (id·g) = id·g`. -/
lemma zeta_mul_BSharp : ((ζ : ArithmeticFunction ℝ) * BSharp) = idG := by
  rw [BSharp, ← mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, one_mul]

/-- **Keystone divisor identity (★).** For every `n`,
`∑_{e ∣ n} B(e) = n · μ²(n)/φ(n)`. Holds at `n=0` too (both sides `0`). -/
theorem sum_divisors_BSharp (n : ℕ) :
    ∑ e ∈ n.divisors, BSharp e
      = (n : ℝ) * ((ArithmeticFunction.moebius n : ℝ) ^ 2 / (Nat.totient n : ℝ)) := by
  have h : ((ζ : ArithmeticFunction ℝ) * BSharp) n = idG n := by rw [zeta_mul_BSharp]
  rwa [ArithmeticFunction.coe_zeta_mul_apply, idG_apply] at h

/-- The divisor sum of `B` over `p^i` is the partial sum `∑_{j≤i} B(p^j) = idG(p^i)`. -/
lemma sum_range_BSharp_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), BSharp (p ^ j) = idG (p ^ i) := by
  have h := sum_divisors_BSharp (p ^ i)
  rw [Nat.divisors_prime_pow hp, Finset.sum_map] at h
  simp only [Function.Embedding.coeFn_mk] at h
  rw [idG_apply]; exact h

/-- `idG` at prime powers: `idG(p^0)=1`, `idG(p^1)=p/(p−1)`, `idG(p^i)=0 (i≥2)`. -/
lemma idG_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    idG (p ^ i) = if i = 0 then 1 else if i = 1 then (p : ℝ) / ((p : ℝ) - 1) else 0 := by
  have hg : idG (p ^ i) = ((p ^ i : ℕ) : ℝ) * gMoebiusSqTotient (p ^ i) := by
    rw [idG, ArithmeticFunction.pmul_apply, idR_apply]
  rw [hg, gMoebiusSqTotient_prime_pow hp]
  rcases i with _ | _ | i
  · simp
  · rw [ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_right (by norm_num), ite_eq_left rfl, pow_one, mul_one_div]
  · simp

/-- Reduced value `idG(p^0)=1`. -/
lemma idG_pp0 {p : ℕ} (hp : p.Prime) : idG (p ^ 0) = 1 := by rw [idG_prime_pow hp]; norm_num
/-- Reduced value `idG(p^1)=p/(p−1)`. -/
lemma idG_pp1 {p : ℕ} (hp : p.Prime) : idG (p ^ 1) = (p : ℝ) / ((p : ℝ) - 1) := by
  rw [idG_prime_pow hp]; norm_num
/-- Reduced value `idG(p^i)=0` for `i ≥ 2`. -/
lemma idG_pp_ge2 {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : 2 ≤ i) : idG (p ^ i) = 0 := by
  rw [idG_prime_pow hp, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Recurrence for `B` on prime powers**: `B(p^{i+1}) = idG(p^{i+1}) − idG(p^i)`. -/
lemma BSharp_prime_pow_succ {p : ℕ} (hp : p.Prime) (i : ℕ) :
    BSharp (p ^ (i + 1)) = idG (p ^ (i + 1)) - idG (p ^ i) := by
  have h1 := sum_range_BSharp_prime_pow hp (i + 1)
  have h2 := sum_range_BSharp_prime_pow hp i
  rw [Finset.sum_range_succ] at h1
  linarith

/-- `B(1) = 1`. -/
@[simp] lemma BSharp_one : BSharp 1 = 1 := BSharp_isMultiplicative.1

/-- `B(p^1) = 1/(p−1)` for a prime `p`. -/
lemma BSharp_prime {p : ℕ} (hp : p.Prime) : BSharp (p ^ 1) = 1 / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [BSharp_prime_pow_succ hp 0, idG_pp1 hp, idG_pp0 hp]
  field_simp
  ring

/-- `B(p²) = −p/(p−1)` for a prime `p`. -/
lemma BSharp_prime_sq {p : ℕ} (hp : p.Prime) : BSharp (p ^ 2) = -(p : ℝ) / ((p : ℝ) - 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, BSharp_prime_pow_succ hp 1,
      idG_pp_ge2 (i := 1 + 1) hp (by norm_num), idG_pp1 hp]
  ring

/-- `B(p^k) = 0` for `k ≥ 3` and `p` prime. -/
lemma BSharp_prime_pow_high {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 3 ≤ k) : BSharp (p ^ k) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [BSharp_prime_pow_succ hp, idG_pp_ge2 (i := i + 1) hp (by omega),
      idG_pp_ge2 (i := i) hp (by omega), sub_zero]

/-! ## Reindexing the summatory function

`S(N) := ∑_{n≤N} g(n)`. From the keystone `∑_{e∣n} B(e) = n·g(n)` (so
`g(n) = (1/n)∑_{e∣n} B(e)`) and a divisor-pair swap, `S(N) = ∑_{e≤N}(B(e)/e)·H(⌊N/e⌋)`
with `H(M) = ∑_{m≤M} 1/m` the harmonic sum. This is the form on which the harmonic
bound + tail estimates assemble the sharp `log x + O(1)`. -/

/-- **Multiples reindex.** Summing `f` over `{n ∈ [1,N] : e ∣ n}` equals summing
`f(e·m)` over `m ∈ [1, ⌊N/e⌋]` (the bijection `n = e·m`). -/
lemma sum_filter_dvd_eq_sum_Icc_div {e N : ℕ} (he : 1 ≤ e) (f : ℕ → ℝ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => e ∣ n), f n
      = ∑ m ∈ Finset.Icc 1 (N / e), f (e * m) := by
  refine Finset.sum_nbij' (fun n => n / e) (fun m => e * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hdvd⟩ := hn
    rw [Finset.mem_Icc]
    exact ⟨(Nat.one_le_div_iff (by omega)).mpr (Nat.le_of_dvd hn1 hdvd), Nat.div_le_div_right hnN⟩
  · intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨hm1, hmN⟩ := hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos he hm1, ?_⟩, dvd_mul_right e m⟩
    calc e * m = m * e := mul_comm e m
      _ ≤ N := (Nat.le_div_iff_mul_le he).mp hmN
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro m _
    exact Nat.mul_div_cancel_left m he
  · intro n hn
    rw [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

/-- **Generalized Dirichlet divisor-pair swap.** `∑_{n≤N} ∑_{d∣n} φ(d,n) =
∑_{d≤N} ∑_{m≤⌊N/d⌋} φ(d, d·m)` (reindex divisor pairs `n = d·m`). Generalizes
`SingularSeries.dirichlet_hyperbola` to weights depending on the outer index. -/
theorem sum_divisorpairs (N : ℕ) (φ : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, φ d n
      = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), φ d (d * m) := by
  have lhs_def : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, φ d n
      = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then φ d n else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn1, le_trans (Nat.le_of_dvd hn1 hdvd) hnN⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [lhs_def, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
  rw [← Finset.sum_filter]
  exact sum_filter_dvd_eq_sum_Icc_div hd1 (φ d)

/-- **Weighted-harmonic form of the summatory function.**
`∑_{n≤N} μ²(n)/φ(n) = ∑_{e≤N} (B(e)/e)·∑_{m≤⌊N/e⌋} 1/m`. The entry point to the
sharp `log x + O(1)` (harmonic bound on the inner sum + tail estimates on `B(e)/e`). -/
theorem sum_g_eq_weighted_harmonic (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, gMoebiusSqTotient n
      = ∑ e ∈ Finset.Icc 1 N,
          (BSharp e / (e : ℝ)) * (∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) := by
  have step1 : ∀ n ∈ Finset.Icc 1 N,
      gMoebiusSqTotient n = ∑ d ∈ n.divisors, BSharp d / (n : ℝ) := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1; positivity
    rw [gMoebiusSqTotient_apply, ← Finset.sum_div, sum_divisors_BSharp n]
    exact (mul_div_cancel_left₀ _ hn0).symm
  calc ∑ n ∈ Finset.Icc 1 N, gMoebiusSqTotient n
      = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, BSharp d / (n : ℝ) :=
        Finset.sum_congr rfl step1
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), BSharp d / ((d * m : ℕ) : ℝ) :=
        sum_divisorpairs N (fun d n => BSharp d / (n : ℝ))
    _ = ∑ e ∈ Finset.Icc 1 N,
          (BSharp e / (e : ℝ)) * (∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd0 : (d : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; positivity
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm0 : (m : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; positivity
        push_cast
        rw [div_mul_div_comm, mul_one]

/-! ## The harmonic remainder

In the weighted-harmonic form `S(N) = ∑_{e≤N}(B(e)/e)·H(⌊N/e⌋)`, replace the inner
harmonic sum `H(⌊N/e⌋)` by `log(N/e)`. The remainder lies in `[0,1]` uniformly
(mathlib's two-sided floor-harmonic bound), so `∑_e b(e)·remainder_e = O(∑|b(e)|) = O(1)`
once the b-series is shown absolutely bounded (Aristotle job `830e5129`). -/

/-- **Harmonic remainder bound.** For `1 ≤ e ≤ N`,
`log(N/e) ≤ ∑_{m≤⌊N/e⌋} 1/m ≤ 1 + log(N/e)` (so the remainder is in `[0,1]`). -/
lemma harmonic_remainder_mem {N e : ℕ} (he : 1 ≤ e) (heN : e ≤ N) :
    Real.log ((N : ℝ) / (e : ℝ)) ≤ (∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m)
      ∧ (∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) ≤ 1 + Real.log ((N : ℝ) / (e : ℝ)) := by
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have hy1 : (1 : ℝ) ≤ (N : ℝ) / (e : ℝ) := by
    rw [le_div_iff₀ he0, one_mul]; exact_mod_cast heN
  have hfloor : ⌊(N : ℝ) / (e : ℝ)⌋₊ = N / e := by
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have hH : (harmonic (N / e) : ℝ) = ∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m :=
    BoundedGaps.Mertens.harmonic_eq_icc_sum (N / e)
  refine ⟨?_, ?_⟩
  · have h := log_le_harmonic_floor ((N : ℝ) / (e : ℝ)) (by positivity)
    rwa [hfloor, hH] at h
  · have h := harmonic_floor_le_one_add_log ((N : ℝ) / (e : ℝ)) hy1
    rwa [hfloor, hH] at h

/-- **Decomposition of the summatory function.** Writing `H(⌊N/e⌋) = log(N/e) + r_e`
and `log(N/e) = log N − log e`,
`∑_{n≤N} μ²(n)/φ(n) = P(N)·log N − Q(N) + R(N)` with
`P(N) = ∑_{e≤N} B(e)/e`, `Q(N) = ∑_{e≤N} (B(e)/e)·log e`,
`R(N) = ∑_{e≤N} (B(e)/e)·r_e` (`r_e = H(⌊N/e⌋) − log(N/e) ∈ [0,1]`).
**This reduces the sharp Mertens `= log x + O(1)` to three facts**: `P(N) → 1`
(signed b-series sum, telescoping Euler product), `Q(N) = O(1)` and `R(N) = O(1)`
(both from `∑|b(e)| < ∞`, Aristotle `830e5129`). -/
theorem sum_g_decomp (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, gMoebiusSqTotient n
      = (∑ e ∈ Finset.Icc 1 N, BSharp e / (e : ℝ)) * Real.log N
        - (∑ e ∈ Finset.Icc 1 N, (BSharp e / (e : ℝ)) * Real.log e)
        + ∑ e ∈ Finset.Icc 1 N, (BSharp e / (e : ℝ)) *
            ((∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) - Real.log ((N : ℝ) / (e : ℝ))) := by
  rw [sum_g_eq_weighted_harmonic N, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨he1, _⟩ := Finset.mem_Icc.mp he
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he0 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.log_div hN0 he0]
  ring

/-- **The remainder term `R(N)` is `O(1)`.** `|R(N)| ≤ ∑_{e≤N} |B(e)/e|`, since each
`r_e ∈ [0,1]`. Combined with the absolute b-series bound (`∑|b(e)| ≤ 8`, Aristotle
`830e5129`) this gives `|R(N)| ≤ 8`, one of the two `O(1)` error terms of `sum_g_decomp`. -/
theorem abs_remainder_term_le (N : ℕ) :
    |∑ e ∈ Finset.Icc 1 N, (BSharp e / (e : ℝ)) *
        ((∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) - Real.log ((N : ℝ) / (e : ℝ)))|
      ≤ ∑ e ∈ Finset.Icc 1 N, |BSharp e / (e : ℝ)| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨he1, heN⟩ := Finset.mem_Icc.mp he
  rw [abs_mul]
  have hr := harmonic_remainder_mem he1 heN
  have hr01 : |(∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) - Real.log ((N : ℝ) / (e : ℝ))| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  calc |BSharp e / (e : ℝ)|
          * |(∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) - Real.log ((N : ℝ) / (e : ℝ))|
        ≤ |BSharp e / (e : ℝ)| * 1 := mul_le_mul_of_nonneg_left hr01 (abs_nonneg _)
    _ = |BSharp e / (e : ℝ)| := mul_one _

/-- **The `log`-weighted term `Q(N)` is controlled by the `log`-weighted b-series.**
`|Q(N)| ≤ ∑_{e≤N} |B(e)/e|·|log e|`. The RHS is bounded (`∑ |b(e) log e| < ∞`, terms
`≪ p^{-2} log p`) — a future Euler-product estimate — giving the second `O(1)` error
term of `sum_g_decomp`. -/
theorem abs_logweighted_term_le (N : ℕ) :
    |∑ e ∈ Finset.Icc 1 N, (BSharp e / (e : ℝ)) * Real.log e|
      ≤ ∑ e ∈ Finset.Icc 1 N, |BSharp e / (e : ℝ)| * |Real.log e| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum (fun e _ => le_of_eq (abs_mul _ _))

/-! ## The main coefficient `P(N) = ∑_{e≤N} b(e) → 1` (signed Euler product)

`b(e) = B(e)/e` as an `ArithmeticFunction ℝ` (`bAF`). It is multiplicative, and
`∑'_e b(p^e) = 1 + b(p) + b(p²) = 1` at every prime (the local Euler factor is exactly
`1`). So mathlib's Euler product `∏'_p (∑'_e b(p^e)) = ∑'_n b(n)` gives
`∑'_n b(n) = ∏'_p 1 = 1`, hence the partial sums `P(N) → 1`. (Conditional on
`Summable ‖b‖`, supplied by the absolute bound `∑|b(e)| ≤ 8`, Aristotle `830e5129`.) -/

/-- `invR n = 1/n` as a (multiplicative) real arithmetic function. -/
noncomputable def invR : ArithmeticFunction ℝ := ⟨fun n => 1 / (n : ℝ), by simp⟩

@[simp] lemma invR_apply (n : ℕ) : invR n = 1 / (n : ℝ) := rfl

lemma invR_isMultiplicative : invR.IsMultiplicative := by
  refine ⟨by simp, ?_⟩
  intro m n _
  simp only [invR_apply]
  push_cast
  rw [one_div_mul_one_div]

/-- `b(e) = B(e)/e` as a real arithmetic function. -/
noncomputable def bAF : ArithmeticFunction ℝ := BSharp.pmul invR

@[simp] lemma bAF_apply (n : ℕ) : bAF n = BSharp n / (n : ℝ) := by
  rw [bAF, ArithmeticFunction.pmul_apply, invR_apply, mul_one_div]

lemma bAF_isMultiplicative : bAF.IsMultiplicative :=
  BSharp_isMultiplicative.pmul invR_isMultiplicative

/-- `B(p) = 1/(p−1)` at the prime `p` itself (not as `p^1`). -/
lemma BSharp_prime' {p : ℕ} (hp : p.Prime) : BSharp p = 1 / ((p : ℝ) - 1) := by
  conv_lhs => rw [← pow_one p]
  exact BSharp_prime hp

/-- `b(p) = 1/(p(p−1))` at a prime (value used by the absolute-bound port). -/
lemma bAF_prime {p : ℕ} (hp : p.Prime) : bAF p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpne : (p : ℝ) ≠ 0 := by linarith
  rw [bAF_apply, BSharp_prime' hp]
  field_simp

/-- `b(p²) = −1/(p(p−1))` at a prime square. -/
lemma bAF_prime_sq {p : ℕ} (hp : p.Prime) : bAF (p ^ 2) = -(1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpne : (p : ℝ) ≠ 0 := by linarith
  rw [bAF_apply, BSharp_prime_sq hp]
  push_cast; field_simp

/-- `b(p^k) = 0` for `k ≥ 3`. -/
lemma bAF_prime_pow_high {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 3 ≤ k) : bAF (p ^ k) = 0 := by
  rw [bAF_apply, BSharp_prime_pow_high hp hk, zero_div]

/-- **The local Euler factor is `1`.** For a prime `p`, `∑'_e b(p^e) = 1`
(`= 1 + b(p) + b(p²) = 1 + 1/(p(p−1)) − 1/(p(p−1))`). -/
lemma tsum_bAF_primePow {p : ℕ} (hp : p.Prime) : ∑' e : ℕ, bAF (p ^ e) = 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpne : (p : ℝ) ≠ 0 := by linarith
  have hsupp : ∀ e ∉ Finset.range 3, bAF (p ^ e) = 0 := by
    intro e he
    simp only [Finset.mem_range, not_lt] at he
    rw [bAF_apply, BSharp_prime_pow_high hp he, zero_div]
  rw [tsum_eq_sum hsupp]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [bAF_apply, bAF_apply, bAF_apply, pow_zero, BSharp_one, BSharp_prime hp, BSharp_prime_sq hp]
  push_cast
  field_simp
  ring

/-- **The b-series sums to `1`** (given absolute summability). Euler product:
`∑'_n b(n) = ∏'_p (∑'_e b(p^e)) = ∏'_p 1 = 1`. -/
theorem tsum_bAF_eq_one (hsum : Summable (fun n => ‖bAF n‖)) : ∑' n, bAF n = 1 := by
  have hep := bAF_isMultiplicative.eulerProduct_tprod hsum
  rw [← hep]
  have hone : (fun p : Nat.Primes => ∑' e : ℕ, bAF ((p : ℕ) ^ e)) = fun _ => (1 : ℝ) := by
    funext p
    exact tsum_bAF_primePow p.2
  rw [hone, tprod_one]

/-- **The main coefficient tends to `1`: `P(N) = ∑_{e≤N} B(e)/e → 1`.**
The signed-b-series partial sums converge to `∑'_n b(n) = 1` (Euler product), the last
piece of `sum_g_decomp`'s reduction. (Conditional on `Summable ‖b‖`, from `∑|b(e)| ≤ 8`,
Aristotle `830e5129`.) -/
theorem P_tendsto_one (hsum : Summable (fun n => ‖bAF n‖)) :
    Filter.Tendsto (fun N : ℕ => ∑ e ∈ Finset.Icc 1 N, BSharp e / (e : ℝ))
      Filter.atTop (nhds 1) := by
  have hHS : HasSum bAF 1 := by
    have h := hsum.of_norm.hasSum
    rwa [tsum_bAF_eq_one hsum] at h
  have htnat : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, bAF n)
      Filter.atTop (nhds 1) := hHS.tendsto_sum_nat
  have hshift : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), bAF n)
      Filter.atTop (nhds 1) := by
    have := htnat.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hbridge : ∀ N : ℕ, ∑ e ∈ Finset.Icc 1 N, BSharp e / (e : ℝ)
      = ∑ n ∈ Finset.range (N + 1), bAF n := by
    intro N
    rw [Finset.sum_range_succ', ArithmeticFunction.map_zero, add_zero]
    refine Finset.sum_nbij' (fun e => e - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
    · intro e he; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
    · intro e he; simp only [Finset.mem_Icc] at he; show e - 1 + 1 = e; omega
    · intro i _; show i + 1 - 1 = i; omega
    · intro e he; simp only [Finset.mem_Icc] at he
      have hee : e - 1 + 1 = e := by omega
      show BSharp e / (e : ℝ) = bAF (e - 1 + 1)
      rw [bAF_apply, hee]
  simpa only [hbridge] using hshift

/-! ## The capstone: sharp Mertens `∑_{n≤N} μ²(n)/φ(n) ∼ log N`

Combining `sum_g_decomp` (`S = P·log − Q + R`) with `P → 1` and `Q, R = O(1)`
(both `Q/log, R/log → 0`), the Cesàro ratio `S(N)/log N → 1`, i.e. leading
coefficient exactly `1` — precisely GPY/Maynard sub-step (c). Conditional on two
absolute-summability facts (the b-series and its `log`-weighted version), both
Euler-product estimates: `∑|b(e)| ≤ 8` is Aristotle `830e5129`, and
`∑|b(e)||log e| < ∞` is the near-identical companion. -/

/-- **Sharp Mertens (`∑μ²/φ ∼ log x`).** Given absolute summability of the b-series
and its `log`-weighted version, `(∑_{n≤N} μ²(n)/φ(n)) / log N → 1`. -/
theorem sharp_mertens_tendsto
    (hsum : Summable (fun n => ‖bAF n‖))
    (hsumlog : Summable (fun n => ‖bAF n‖ * |Real.log (n : ℝ)|)) :
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, gMoebiusSqTotient n) / Real.log N)
      Filter.atTop (nhds 1) := by
  have hlogtop : Filter.Tendsto (fun N : ℕ => Real.log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- The `Q/log → 0` error term.
  have hQ0 : Filter.Tendsto
      (fun N : ℕ => (∑ e ∈ Finset.Icc 1 N, (BSharp e / (e : ℝ)) * Real.log e) / Real.log N)
      Filter.atTop (nhds 0) := by
    have hg : Filter.Tendsto
        (fun N : ℕ => (∑' n, ‖bAF n‖ * |Real.log (n : ℝ)|) / Real.log N) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogtop
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hlogtop.eventually_ge_atTop 1] with N hlogN
    have hpos : 0 < Real.log N := lt_of_lt_of_le one_pos hlogN
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    gcongr
    refine (abs_logweighted_term_le N).trans ?_
    rw [show (∑ e ∈ Finset.Icc 1 N, |BSharp e / (e : ℝ)| * |Real.log e|)
          = ∑ e ∈ Finset.Icc 1 N, ‖bAF e‖ * |Real.log (e : ℝ)| from
        Finset.sum_congr rfl (fun e _ => by rw [bAF_apply, Real.norm_eq_abs])]
    exact hsumlog.sum_le_tsum _ (fun i _ => by positivity)
  -- The `R/log → 0` error term.
  have hR0 : Filter.Tendsto
      (fun N : ℕ => (∑ e ∈ Finset.Icc 1 N, (BSharp e / (e : ℝ)) *
        ((∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) - Real.log ((N : ℝ) / (e : ℝ)))) / Real.log N)
      Filter.atTop (nhds 0) := by
    have hg : Filter.Tendsto
        (fun N : ℕ => (∑' n, ‖bAF n‖) / Real.log N) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogtop
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hlogtop.eventually_ge_atTop 1] with N hlogN
    have hpos : 0 < Real.log N := lt_of_lt_of_le one_pos hlogN
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    gcongr
    refine (abs_remainder_term_le N).trans ?_
    rw [show (∑ e ∈ Finset.Icc 1 N, |BSharp e / (e : ℝ)|)
          = ∑ e ∈ Finset.Icc 1 N, ‖bAF e‖ from
        Finset.sum_congr rfl (fun e _ => by rw [bAF_apply, Real.norm_eq_abs])]
    exact hsum.sum_le_tsum _ (fun i _ => by positivity)
  -- Assemble: S/log = P − Q/log + R/log → 1 − 0 + 0.
  have htarget := ((P_tendsto_one hsum).sub hQ0).add hR0
  rw [sub_zero, add_zero] at htarget
  refine htarget.congr' ?_
  filter_upwards [hlogtop.eventually_ge_atTop 1, Filter.eventually_ge_atTop 1] with N hlogN hN1
  have hlog0 : Real.log N ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hlogN)
  rw [sum_g_decomp N hN1]
  field_simp

/-! ## Discharging summability from a uniform bound

The two summability hypotheses of `sharp_mertens_tendsto` reduce to *uniform
partial-sum bounds* (Euler-product estimates of the kind Aristotle handles). Once
the bound `∑_{e≤N}|b(e)| ≤ C` (Aristotle `830e5129`) ports, `summable_norm_bAF_of_bound`
turns it into `Summable ‖b‖`, discharging the first hypothesis; the `log`-weighted
companion is identical. -/

/-- General Icc→range bridge for a function vanishing at `0`:
`∑_{e=1}^N g(e) = ∑_{n<N+1} g(n)`. -/
lemma sum_Icc_eq_sum_range_succ {g : ℕ → ℝ} (hg0 : g 0 = 0) (N : ℕ) :
    ∑ e ∈ Finset.Icc 1 N, g e = ∑ n ∈ Finset.range (N + 1), g n := by
  rw [Finset.sum_range_succ', hg0, add_zero]
  refine Finset.sum_nbij' (fun e => e - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro e he; simp only [Finset.mem_Icc] at he; show e - 1 + 1 = e; omega
  · intro i _; show i + 1 - 1 = i; omega
  · intro e he; simp only [Finset.mem_Icc] at he
    show g e = g (e - 1 + 1)
    rw [show e - 1 + 1 = e from by omega]

/-- `‖b(0)‖ = 0`. -/
lemma norm_bAF_zero : ‖bAF 0‖ = 0 := by
  rw [show bAF 0 = (0 : ℝ) from ArithmeticFunction.map_zero, norm_zero]

/-- **Summability of `‖b‖` from a uniform partial-sum bound.** If `∑_{e≤N}‖b(e)‖ ≤ C`
for all `N`, then `‖b‖` is summable. -/
theorem summable_norm_bAF_of_bound {C : ℝ}
    (hC : ∀ N, ∑ e ∈ Finset.Icc 1 N, ‖bAF e‖ ≤ C) : Summable (fun n => ‖bAF n‖) := by
  apply summable_of_sum_range_le (fun n => norm_nonneg _)
  intro n
  cases n with
  | zero => simpa using hC 0
  | succ m =>
    rw [← sum_Icc_eq_sum_range_succ (g := fun i => ‖bAF i‖) norm_bAF_zero m]
    exact hC m

/-- **Companion: summability of the `log`-weighted series from its bound.** -/
theorem summable_norm_bAF_log_of_bound {C : ℝ}
    (hC : ∀ N, ∑ e ∈ Finset.Icc 1 N, ‖bAF e‖ * |Real.log (e : ℝ)| ≤ C) :
    Summable (fun n => ‖bAF n‖ * |Real.log (n : ℝ)|) := by
  apply summable_of_sum_range_le (fun n => by positivity)
  intro n
  cases n with
  | zero => simpa using hC 0
  | succ m =>
    calc ∑ i ∈ Finset.range (m + 1), ‖bAF i‖ * |Real.log (i : ℝ)|
        = ∑ e ∈ Finset.Icc 1 m, ‖bAF e‖ * |Real.log (e : ℝ)| :=
          (sum_Icc_eq_sum_range_succ (g := fun i => ‖bAF i‖ * |Real.log (i : ℝ)|)
            (by simp [norm_bAF_zero]) m).symm
      _ ≤ C := hC m

/-! ## Unconditional bound `∑_{e≤N} ‖b(e)‖ ≤ exp 2` — discharges hypothesis #1

Rather than the abstract Euler product on `babs` (Aristotle), we bound the partial sum
directly on the concrete `bAF`. The structural fact: `bAF e ≠ 0` forces every prime
exponent of `e` to be `≤ 2` (since `bAF (p^k) = 0` for `k ≥ 3`), so any `e ≤ N` in the
support divides the **primorial squared** `(N#)²`. Hence
  `∑_{e≤N} |bAF e| ≤ ∑_{d ∣ (N#)²} |bAF d| = ∏_{p ≤ N} (1 + 2/(p(p-1))) ≤ exp 2`,
the middle equality by multiplicativity of `ζ ⋆ |bAF|`, the last by `1+x ≤ eˣ` and the
convergent telescoping `∑_p 2/(p(p-1)) ≤ ∑_{2≤n≤N} 2/(n(n-1)) = 2 - 2/N ≤ 2`. -/

/-- `|bAF|` packaged as a (multiplicative) real arithmetic function. -/
noncomputable def gabs : ArithmeticFunction ℝ := ⟨fun n => |bAF n|, by simp⟩

@[simp] lemma gabs_apply (n : ℕ) : gabs n = |bAF n| := rfl

lemma gabs_isMultiplicative : gabs.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · show |bAF 1| = 1
    rw [bAF_isMultiplicative.1, abs_one]
  · intro m n hmn
    show |bAF (m * n)| = |bAF m| * |bAF n|
    rw [bAF_isMultiplicative.2 hmn, abs_mul]

/-- Telescoping value `∑_{2≤n≤N} 2/(n(n-1)) = 2 - 2/N` (for `N ≥ 1`). -/
lemma sum_Icc_two_div_eq : ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Finset.Icc 2 N, (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 2 - 2 / (N : ℝ) := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ M ih =>
    intro _
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ M + 1), ih hM]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
      have hMc : (M : ℝ) + 1 - 1 = (M : ℝ) := by ring
      push_cast
      rw [hMc]
      field_simp
      ring

/-- Uniform telescoping bound `∑_{2≤n≤N} 2/(n(n-1)) ≤ 2`. -/
lemma sum_Icc_two_div_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]; norm_num
  · rw [sum_Icc_two_div_eq N hN]
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have : (0 : ℝ) ≤ 2 / (N : ℝ) := by positivity
    linarith

/-- `bAF e ≠ 0` forces every prime exponent of `e` to be `≤ 2`
(because `bAF (p^k) = 0` for `k ≥ 3`, and `bAF` is multiplicative). -/
lemma factorization_le_two_of_bAF_ne_zero {e : ℕ} (h : bAF e ≠ 0) (p : ℕ) :
    e.factorization p ≤ 2 := by
  by_contra hlt
  push_neg at hlt
  have he : e ≠ 0 := by
    rintro rfl; exact h (by rw [ArithmeticFunction.map_zero])
  have hp : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime e hnp] at hlt; omega
  apply h
  rw [bAF_isMultiplicative.multiplicative_factorization _ he]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by omega))
    (bAF_prime_pow_high hp (by omega))

/-- Any `e ∈ [1,N]` in the support of `bAF` divides the primorial squared `(N#)²`. -/
lemma dvd_primorial_sq_of_bAF_ne_zero {e N : ℕ} (h1 : 1 ≤ e) (hN : e ≤ N)
    (h : bAF e ≠ 0) : e ∣ (primorial N) ^ 2 := by
  have he : e ≠ 0 := by omega
  have hM : (primorial N) ^ 2 ≠ 0 := pow_ne_zero _ (primorial_pos N).ne'
  rw [← Nat.factorization_prime_le_iff_dvd he hM]
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (e.factorization p) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have hpe : p ∣ e := Nat.dvd_of_factorization_pos (by omega)
    have hpN : p ≤ N := le_trans (Nat.le_of_dvd (by omega) hpe) hN
    have hmem : p ∈ (Finset.range (N + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    have hdvd : p ∣ primorial N := Finset.dvd_prod_of_mem _ hmem
    have hpp : 0 < (primorial N).factorization p :=
      hp.factorization_pos_of_dvd (primorial_pos N).ne' hdvd
    have h2 := factorization_le_two_of_bAF_ne_zero h p
    omega

/-- **The full divisor sum `∑_{d∣(N#)²} |bAF d| ≤ exp 2`** — the Euler-product estimate,
`= ∏_{p≤N}(1+2/(p(p-1))) ≤ exp(∑ 2/(p(p-1))) ≤ exp 2`. Reusable: the unweighted bound #1
and the restricted (multiples-of-`p`) sums for the log-weighted bound #2 both rest on it. -/
theorem sum_gabs_divisors_primorial_sq_le (N : ℕ) :
    ∑ d ∈ ((primorial N) ^ 2).divisors, gabs d ≤ Real.exp 2 := by
  set M := (primorial N) ^ 2 with hMdef
  set S := (Finset.range (N + 1)).filter Nat.Prime with hSdef
  have hMfact : M = ∏ p ∈ S, p ^ 2 := by
    rw [hMdef, show primorial N = ∏ p ∈ S, p from rfl, ← Finset.prod_pow]
  have hGmult : ((ζ : ArithmeticFunction ℝ) * gabs).IsMultiplicative :=
    isMultiplicative_zeta.natCast.mul gabs_isMultiplicative
  have hcop : (↑S : Set ℕ).Pairwise (fun a b => Nat.Coprime (a ^ 2) (b ^ 2)) := by
    intro p hp q hq hpq
    rw [hSdef] at hp hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp hq
    exact Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp.2 hq.2).mpr hpq)
  have hlocal : ∀ p ∈ S, ((ζ : ArithmeticFunction ℝ) * gabs) (p ^ 2)
      = 1 + 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hpp : p.Prime := by rw [hSdef] at hp; exact (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hppos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by apply mul_pos <;> linarith
    rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hpp,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        gabs_apply, gabs_apply, gabs_apply, pow_zero, pow_one,
        show bAF 1 = 1 from bAF_isMultiplicative.1, bAF_prime hpp, bAF_prime_sq hpp,
        abs_one, abs_of_pos (by positivity : (0:ℝ) < 1 / ((p:ℝ) * ((p:ℝ) - 1))),
        abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / ((p:ℝ) * ((p:ℝ) - 1)))]
    ring
  have hpos_term : ∀ p ∈ S, (0 : ℝ) ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hpp : p.Prime := by rw [hSdef] at hp; exact (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    apply div_nonneg (by norm_num); nlinarith
  calc ∑ d ∈ M.divisors, gabs d
      = ((ζ : ArithmeticFunction ℝ) * gabs) M := coe_zeta_mul_apply.symm
    _ = ∏ p ∈ S, ((ζ : ArithmeticFunction ℝ) * gabs) (p ^ 2) := by
        rw [hMfact]; exact hGmult.map_prod (fun p => p ^ 2) S hcop
    _ = ∏ p ∈ S, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) := Finset.prod_congr rfl hlocal
    _ ≤ ∏ p ∈ S, Real.exp (2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        apply Finset.prod_le_prod₀
        · exact fun p hp => by linarith [hpos_term p hp]
        · exact fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _
    _ = Real.exp (∑ p ∈ S, 2 / ((p : ℝ) * ((p : ℝ) - 1))) :=
        (Real.exp_sum S _).symm
    _ ≤ Real.exp 2 := by
        apply Real.exp_le_exp.mpr
        calc ∑ p ∈ S, 2 / ((p : ℝ) * ((p : ℝ) - 1))
            ≤ ∑ n ∈ Finset.Icc 2 N, 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro p hp
                rw [hSdef, Finset.mem_filter, Finset.mem_range] at hp
                rw [Finset.mem_Icc]
                exact ⟨hp.2.two_le, by omega⟩
              · intro n hn _
                rw [Finset.mem_Icc] at hn
                have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
                apply div_nonneg (by norm_num); nlinarith
          _ ≤ 2 := sum_Icc_two_div_le N

/-- **Unconditional bound** `∑_{e≤N} ‖b(e)‖ ≤ exp 2`. The support of `bAF` restricted to
`[1,N]` injects into the divisors of `(N#)²`, so this follows from
`sum_gabs_divisors_primorial_sq_le`. -/
theorem sum_norm_bAF_le (N : ℕ) :
    ∑ e ∈ Finset.Icc 1 N, ‖bAF e‖ ≤ Real.exp 2 := by
  have hMne : (primorial N) ^ 2 ≠ 0 := pow_ne_zero _ (primorial_pos N).ne'
  calc ∑ e ∈ Finset.Icc 1 N, ‖bAF e‖
      = ∑ e ∈ (Finset.Icc 1 N).filter (fun e => bAF e ≠ 0), gabs e := by
        rw [show (∑ e ∈ Finset.Icc 1 N, ‖bAF e‖)
              = ∑ e ∈ Finset.Icc 1 N, gabs e from
            Finset.sum_congr rfl (fun e _ => by rw [gabs_apply, Real.norm_eq_abs])]
        symm
        apply Finset.sum_filter_of_ne
        intro e _ hge h0
        rw [gabs_apply, h0, abs_zero] at hge
        exact hge rfl
    _ ≤ ∑ d ∈ ((primorial N) ^ 2).divisors, gabs d := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          rw [Finset.mem_filter, Finset.mem_Icc] at he
          obtain ⟨⟨ha, hb⟩, hne⟩ := he
          rw [Nat.mem_divisors]
          exact ⟨dvd_primorial_sq_of_bAF_ne_zero ha hb hne, hMne⟩
        · exact fun d _ _ => by rw [gabs_apply]; exact abs_nonneg _
    _ ≤ Real.exp 2 := sum_gabs_divisors_primorial_sq_le N

/-- **Summability of `‖b‖`, unconditionally** (from `sum_norm_bAF_le`). Discharges the
first hypothesis of `sharp_mertens_tendsto` with no axioms. -/
theorem summable_norm_bAF : Summable (fun n => ‖bAF n‖) :=
  summable_norm_bAF_of_bound (C := Real.exp 2) sum_norm_bAF_le

/-! ## Structural divisor lemmas toward the log-weighted bound #2

These build the reduction `∑_{d∣(N#)²} |bAF d|·log d ≤ (const)·∑_p (log p)/(p(p-1))`.
The divisor sum of the (multiplicative) `|bAF|` factors over coprime products, which lets
us isolate, for each prime `p`, the contribution of the multiples of `p`. -/

/-- The divisor sum of `gabs = |bAF|` is multiplicative over coprime products. -/
lemma gabs_sum_divisors_mul {m n : ℕ} (hmn : Nat.Coprime m n) :
    ∑ d ∈ (m * n).divisors, gabs d
      = (∑ d ∈ m.divisors, gabs d) * (∑ d ∈ n.divisors, gabs d) := by
  have h := (isMultiplicative_zeta.natCast.mul gabs_isMultiplicative).map_mul_of_coprime hmn
  simpa only [coe_zeta_mul_apply] using h

/-- `∑_{d∣n} gabs d ≥ 0`. -/
lemma sum_gabs_divisors_nonneg (n : ℕ) : 0 ≤ ∑ d ∈ n.divisors, gabs d :=
  Finset.sum_nonneg (fun d _ => by rw [gabs_apply]; exact abs_nonneg _)

/-- **(C) The multiples-of-`p` contribution.** For a prime `p ≤ N`, the divisors of `(N#)²`
divisible by `p` contribute at most `(|bAF p| + |bAF p²|)·exp 2`. Proof: split off the `p`-part,
`(N#)² = p²·Q²` with `p ⟂ Q`; the divisors not divisible by `p` are exactly the divisors of
`Q²` (summing to `B`), and the full sum is `(1+|bAF p|+|bAF p²|)·B`, so the multiples sum to
`(|bAF p|+|bAF p²|)·B ≤ (|bAF p|+|bAF p²|)·exp 2` (since `B ≤ (1+…)·B = full ≤ exp 2`). -/
theorem sum_gabs_divisors_multiples_le {N p : ℕ} (hp : p.Prime) (hpN : p ≤ N) :
    ∑ d ∈ (((primorial N) ^ 2).divisors.filter (fun d => p ∣ d)), gabs d
      ≤ (gabs p + gabs (p ^ 2)) * Real.exp 2 := by
  classical
  set S := (Finset.range (N + 1)).filter Nat.Prime with hSdef
  have hpS : p ∈ S := by rw [hSdef, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hp⟩
  set Q := ∏ q ∈ S.erase p, q with hQdef
  have hprim : primorial N = p * Q := by
    rw [hQdef]; exact (Finset.mul_prod_erase S (fun q => q) hpS).symm
  have hcopQ : Nat.Coprime p Q := by
    rw [hQdef]
    apply Nat.Coprime.prod_right
    intro q hq
    rw [Finset.mem_erase, hSdef, Finset.mem_filter] at hq
    exact (Nat.coprime_primes hp hq.2.2).mpr (Ne.symm hq.1)
  have hnpQ : ¬ p ∣ Q := by
    intro h
    have hg : Nat.gcd p Q = 1 := hcopQ
    have hg2 : Nat.gcd p Q = p := Nat.gcd_eq_left h
    have := hp.two_le
    omega
  have hcopM : Nat.Coprime (p ^ 2) (Q ^ 2) := Nat.Coprime.pow 2 2 hcopQ
  have hMeq : (primorial N) ^ 2 = p ^ 2 * Q ^ 2 := by rw [hprim]; ring
  have hMne : (primorial N) ^ 2 ≠ 0 := pow_ne_zero _ (primorial_pos N).ne'
  set B := ∑ d ∈ (Q ^ 2).divisors, gabs d with hBdef
  have hBnn : 0 ≤ B := sum_gabs_divisors_nonneg _
  have hA : ∑ d ∈ (p ^ 2).divisors, gabs d = 1 + gabs p + gabs (p ^ 2) := by
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, pow_one, show gabs 1 = 1 from gabs_isMultiplicative.1]
  have hfull : ∑ d ∈ ((primorial N) ^ 2).divisors, gabs d
      = (1 + gabs p + gabs (p ^ 2)) * B := by
    rw [hMeq, gabs_sum_divisors_mul hcopM, hA, hBdef]
  have hQ2M : Q ^ 2 ∣ (primorial N) ^ 2 := by rw [hMeq]; exact dvd_mul_left _ _
  have hcompl : ∑ d ∈ (((primorial N) ^ 2).divisors.filter (fun d => ¬ p ∣ d)), gabs d = B := by
    have hfilter_eq : ((primorial N) ^ 2).divisors.filter (fun d => ¬ p ∣ d)
        = ((primorial N) ^ 2).divisors.filter (fun d => d ∣ Q ^ 2) := by
      apply Finset.filter_congr
      intro d hd
      rw [Nat.mem_divisors] at hd
      constructor
      · intro hnpd
        have hcopdp : Nat.Coprime d (p ^ 2) :=
          Nat.Coprime.pow_right 2 (((Nat.coprime_or_dvd_of_prime hp d).resolve_right hnpd).symm)
        exact hcopdp.dvd_of_dvd_mul_left (hMeq ▸ hd.1)
      · intro hdQ2 hpd
        exact hnpQ (hp.prime.dvd_of_dvd_pow (hpd.trans hdQ2))
    rw [hfilter_eq, Nat.divisors_filter_dvd_of_dvd hMne hQ2M, hBdef]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (((primorial N) ^ 2).divisors) (fun d => p ∣ d) gabs
  have hApos : 0 ≤ gabs p + gabs (p ^ 2) := by rw [gabs_apply, gabs_apply]; positivity
  have hrestricted : ∑ d ∈ (((primorial N) ^ 2).divisors.filter (fun d => p ∣ d)), gabs d
      = (gabs p + gabs (p ^ 2)) * B := by
    have heq : ∑ d ∈ (((primorial N) ^ 2).divisors.filter (fun d => p ∣ d)), gabs d
        = (∑ d ∈ ((primorial N) ^ 2).divisors, gabs d)
          - ∑ d ∈ (((primorial N) ^ 2).divisors.filter (fun d => ¬ p ∣ d)), gabs d := by
      rw [← hsplit]; ring
    rw [heq, hfull, hcompl]; ring
  rw [hrestricted]
  have hBle : B ≤ Real.exp 2 :=
    calc B ≤ (1 + gabs p + gabs (p ^ 2)) * B := by nlinarith [hBnn, hApos]
      _ = ∑ d ∈ ((primorial N) ^ 2).divisors, gabs d := hfull.symm
      _ ≤ Real.exp 2 := sum_gabs_divisors_primorial_sq_le N
  exact mul_le_mul_of_nonneg_left hBle hApos

/-- A product of **distinct primes** is squarefree: each prime exponent is `≤ 1`. -/
lemma prod_primes_factorization_le_one {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) (p : ℕ) :
    (∏ q ∈ T, q).factorization p ≤ 1 := by
  classical
  rw [Nat.factorization_prod (fun q hq => (hT q hq).pos.ne'), Finset.sum_apply']
  have hcongr : ∑ q ∈ T, (q.factorization) p = ∑ q ∈ T, (if q = p then 1 else 0) :=
    Finset.sum_congr rfl (fun q hq => by rw [(hT q hq).factorization, Finsupp.single_apply])
  rw [hcongr, Finset.sum_ite_eq' T p (fun _ => 1)]
  split <;> norm_num

/-- The primorial is squarefree: `(N#).factorization p ≤ 1`. -/
lemma primorial_factorization_le_one (N p : ℕ) : (primorial N).factorization p ≤ 1 :=
  prod_primes_factorization_le_one (fun q hq => (Finset.mem_filter.mp hq).2) p

/-- **(A) Log bound.** For `d ∣ (N#)²` (all prime exponents `≤ 2`), `d ∣ rad(d)²`, so
`log d ≤ 2·log(rad d) = 2·∑_{p∣d} log p`. -/
lemma log_le_two_sum_log_primeFactors {N d : ℕ} (hd : d ∈ ((primorial N) ^ 2).divisors) :
    Real.log d ≤ 2 * ∑ p ∈ d.primeFactors, Real.log p := by
  obtain ⟨hdvd, hMne⟩ := Nat.mem_divisors.mp hd
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero hMne hdvd
  set rad := ∏ p ∈ d.primeFactors, p with hrad
  have hrad_pos : 0 < rad :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hfact2 : ∀ p, d.factorization p ≤ 2 := by
    intro p
    have h1 := (Nat.factorization_le_iff_dvd hd_ne hMne).mpr hdvd p
    have h2 : ((primorial N) ^ 2).factorization p ≤ 2 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have := primorial_factorization_le_one N p; omega
    omega
  have hd_dvd : d ∣ rad ^ 2 := by
    rw [← Nat.factorization_le_iff_dvd hd_ne (by positivity)]
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ d.primeFactors
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ rad := hrad ▸ Finset.dvd_prod_of_mem _ hp
      have hpos : 1 ≤ rad.factorization p :=
        hpr.factorization_pos_of_dvd hrad_pos.ne' hpdvd
      have := hfact2 p; omega
    · have : d.factorization p = 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.notMem_support_iff.mp hp
      omega
  have hle : (d : ℝ) ≤ (rad : ℝ) ^ 2 := by
    have := Nat.le_of_dvd (by positivity) hd_dvd
    push_cast; exact_mod_cast this
  have hlograd : Real.log (rad : ℝ) = ∑ p ∈ d.primeFactors, Real.log p := by
    rw [hrad, Nat.cast_prod,
        Real.log_prod (fun p hp =>
          Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).pos.ne')]
  calc Real.log d ≤ Real.log ((rad : ℝ) ^ 2) :=
        Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hd_ne) hle
    _ = 2 * Real.log (rad : ℝ) := by rw [Real.log_pow]; push_cast; ring
    _ = 2 * ∑ p ∈ d.primeFactors, Real.log p := by rw [hlograd]

/-- `|bAF p| + |bAF p²| = 2/(p(p-1))` at a prime. -/
lemma gabs_prime_add_sq {p : ℕ} (hp : p.Prime) :
    gabs p + gabs (p ^ 2) = 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by apply mul_pos <;> linarith
  rw [gabs_apply, gabs_apply, bAF_prime hp, bAF_prime_sq hp,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((p : ℝ) * ((p : ℝ) - 1))), abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((p : ℝ) * ((p : ℝ) - 1)))]
  ring

/-- The prime factors of `(N#)²` are exactly the primes `≤ N`. -/
lemma primorial_sq_primeFactors (N : ℕ) :
    ((primorial N) ^ 2).primeFactors = (Finset.range (N + 1)).filter Nat.Prime := by
  rw [Nat.primeFactors_pow _ (by norm_num : (2 : ℕ) ≠ 0)]
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hpr, hpd, _⟩
    refine ⟨?_, hpr⟩
    rw [show primorial N = ∏ q ∈ (Finset.range (N + 1)).filter Nat.Prime, q from rfl,
        hpr.prime.dvd_finsetProd_iff] at hpd
    obtain ⟨q, hqS, hpq⟩ := hpd
    have hq : q.Prime := (Finset.mem_filter.mp hqS).2
    rw [(Nat.prime_dvd_prime_iff_eq hpr hq).mp hpq]
    exact Finset.mem_range.mp (Finset.mem_filter.mp hqS).1
  · rintro ⟨hpN, hpr⟩
    refine ⟨hpr, ?_, (primorial_pos N).ne'⟩
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN, hpr⟩)

/-! ## Analytic crux of the log-weighted bound #2: `∑_p (log p)/(p(p-1)) < ∞`

The log-weighted summability hypothesis of `sharp_mertens_tendsto` reduces (after the
von-Mangoldt / divisor-sum split) to the convergent prime sum `∑_p (log p)/(p(p-1))`.
Its convergence is the genuine analytic content; we bound it via the pointwise estimate
`(log n)/(n(n-1)) ≤ 4·n^{-3/2}` (from `log n ≤ 2√n` and `n(n-1) ≥ n^{3/2}·√n`... i.e.
`log n · n^{3/2} ≤ 2n² ≤ 4n(n-1)`) and the `p`-series `∑ n^{-3/2} < ∞`. This is the
brick that ports onto the concrete prime sum when discharging bound #2. -/

/-- Pointwise: `(log n)/(n(n-1)) ≤ 4·n^{-3/2}` for `n ≥ 2`. -/
lemma term_log_div_le (n : ℕ) (hn : 2 ≤ n) :
    Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 4 / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hr1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
  have hlog : Real.log n ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h := Real.log_le_rpow_div (le_of_lt hr0) (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 2) / (1 / 2) = 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [div_eq_mul_inv, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]; ring
    rw [h2] at h; exact h
  have hsq : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
    rw [← Real.rpow_add hr0, show (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) := by
    rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hr0, Real.rpow_one]
  rw [h32, div_le_div_iff₀ (by positivity) (by positivity)]
  calc Real.log n * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ))
      ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right hlog; positivity
    _ = 2 * (n : ℝ) * (n : ℝ) := by
        rw [show (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ))
              = 2 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) * (n : ℝ) by ring, hsq]
    _ ≤ 4 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith [hr, hr0]

/-- The majorant `∑ 4·n^{-3/2}` is summable (`p`-series with `p = 3/2 > 1`). -/
lemma summable_four_div_rpow : Summable (fun n : ℕ => (4 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have h := (Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 3 / 2 by norm_num)).mul_left 4
  exact h.congr fun n => mul_one_div 4 _

/-- **Analytic crux**: the partial sums `∑_{2≤n≤N} (log n)/(n(n-1))` are uniformly bounded
by the convergent `∑' 4·n^{-3/2}`. -/
theorem sum_log_div_consecutive_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
      ≤ ∑' n : ℕ, (4 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  calc ∑ n ∈ Finset.Icc 2 N, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
      ≤ ∑ n ∈ Finset.Icc 2 N, (4 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
        apply Finset.sum_le_sum
        intro n hn
        exact term_log_div_le n (Finset.mem_Icc.mp hn).1
    _ ≤ ∑' n : ℕ, (4 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) :=
        summable_four_div_rpow.sum_le_tsum _ (fun i _ => by positivity)

/-- **The convergent prime sum** `∑_{p≤N} (log p)/(p(p-1)) ≤ ∑' 4·n^{-3/2}` — the brick the
log-weighted bound #2 needs once its von-Mangoldt/divisor reduction lands. -/
theorem sum_log_div_primes_le (N : ℕ) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑' n : ℕ, (4 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  refine le_trans ?_ (sum_log_div_consecutive_le N)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.2.two_le, by omega⟩
  · intro n hn _
    rw [Finset.mem_Icc] at hn
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)

/-- **Unconditional log-weighted bound #2** `∑_{e≤N} ‖b(e)‖·|log e| ≤ 4·exp 2·∑' 4·n^{-3/2}`.
Assembles: reduce to `∑_{d∣(N#)²} |bAF d|·log d` (support ⊆ divisors of `(N#)²`); bound
`log d ≤ 2∑_{p∣d} log p` (A); swap the order of summation to isolate each prime; bound the
multiples-of-`p` divisor sum by `(|bAF p|+|bAF p²|)·exp 2 = (2/(p(p-1)))·exp 2` (C); and close
with the convergent prime sum `∑_p (log p)/(p(p-1)) < ∞` (the analytic crux). -/
theorem sum_norm_bAF_log_le (N : ℕ) :
    ∑ e ∈ Finset.Icc 1 N, ‖bAF e‖ * |Real.log (e : ℝ)|
      ≤ 4 * Real.exp 2 * ∑' n : ℕ, (4 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  have hMne : (primorial N) ^ 2 ≠ 0 := pow_ne_zero _ (primorial_pos N).ne'
  have step12 : ∑ e ∈ Finset.Icc 1 N, ‖bAF e‖ * |Real.log (e : ℝ)|
      ≤ ∑ d ∈ ((primorial N) ^ 2).divisors, gabs d * Real.log d := by
    have hconv : ∑ e ∈ Finset.Icc 1 N, ‖bAF e‖ * |Real.log (e : ℝ)|
        = ∑ e ∈ Finset.Icc 1 N, gabs e * Real.log e :=
      Finset.sum_congr rfl (fun e he => by
        rw [Finset.mem_Icc] at he
        rw [gabs_apply, Real.norm_eq_abs,
            abs_of_nonneg (Real.log_nonneg (by exact_mod_cast he.1))])
    rw [hconv,
        show (∑ e ∈ Finset.Icc 1 N, gabs e * Real.log e)
            = ∑ e ∈ (Finset.Icc 1 N).filter (fun e => bAF e ≠ 0), gabs e * Real.log e from by
          symm
          apply Finset.sum_filter_of_ne
          intro e _ hge h0
          rw [gabs_apply, h0, abs_zero, zero_mul] at hge
          exact hge rfl]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      rw [Finset.mem_filter, Finset.mem_Icc] at he
      obtain ⟨⟨ha, hb⟩, hne⟩ := he
      rw [Nat.mem_divisors]
      exact ⟨dvd_primorial_sq_of_bAF_ne_zero ha hb hne, hMne⟩
    · intro d hd _
      rw [Nat.mem_divisors] at hd
      have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (ne_zero_of_dvd_ne_zero hd.2 hd.1)
      exact mul_nonneg (by rw [gabs_apply]; exact abs_nonneg _)
        (Real.log_nonneg (by exact_mod_cast hd1))
  have step3 : ∑ d ∈ ((primorial N) ^ 2).divisors, gabs d * Real.log d
      ≤ ∑ d ∈ ((primorial N) ^ 2).divisors,
          gabs d * (2 * ∑ p ∈ d.primeFactors, Real.log p) := by
    apply Finset.sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_left (log_le_two_sum_log_primeFactors hd)
      (by rw [gabs_apply]; exact abs_nonneg _)
  have step4 : ∑ d ∈ ((primorial N) ^ 2).divisors,
        gabs d * (2 * ∑ p ∈ d.primeFactors, Real.log p)
      = 2 * ∑ p ∈ ((primorial N) ^ 2).primeFactors,
          Real.log p * ∑ d ∈ (((primorial N) ^ 2).divisors.filter (fun d => p ∣ d)), gabs d := by
    rw [show (∑ d ∈ ((primorial N) ^ 2).divisors,
              gabs d * (2 * ∑ p ∈ d.primeFactors, Real.log p))
            = 2 * ∑ d ∈ ((primorial N) ^ 2).divisors,
                gabs d * (∑ p ∈ d.primeFactors, Real.log p) from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun d _ => by ring)]
    congr 1
    calc ∑ d ∈ ((primorial N) ^ 2).divisors, gabs d * (∑ p ∈ d.primeFactors, Real.log p)
        = ∑ d ∈ ((primorial N) ^ 2).divisors,
            gabs d * (∑ p ∈ ((primorial N) ^ 2).primeFactors,
              (if p ∣ d then Real.log p else 0)) := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [← Finset.sum_filter,
              Nat.primeFactors_filter_dvd_of_dvd hMne (Nat.mem_divisors.mp hd).1]
      _ = ∑ d ∈ ((primorial N) ^ 2).divisors,
            ∑ p ∈ ((primorial N) ^ 2).primeFactors,
              gabs d * (if p ∣ d then Real.log p else 0) := by
          exact Finset.sum_congr rfl (fun d _ => Finset.mul_sum _ _ _)
      _ = ∑ p ∈ ((primorial N) ^ 2).primeFactors,
            ∑ d ∈ ((primorial N) ^ 2).divisors,
              gabs d * (if p ∣ d then Real.log p else 0) := Finset.sum_comm
      _ = ∑ p ∈ ((primorial N) ^ 2).primeFactors,
            Real.log p * ∑ d ∈ (((primorial N) ^ 2).divisors.filter (fun d => p ∣ d)), gabs d := by
          apply Finset.sum_congr rfl
          intro p _
          rw [show (∑ d ∈ ((primorial N) ^ 2).divisors, gabs d * (if p ∣ d then Real.log p else 0))
                = ∑ d ∈ (((primorial N) ^ 2).divisors.filter (fun d => p ∣ d)), gabs d * Real.log p
              from by
                rw [Finset.sum_filter]
                exact Finset.sum_congr rfl (fun d _ => by split <;> simp)]
          rw [← Finset.sum_mul, mul_comm]
  have step5 : 2 * ∑ p ∈ ((primorial N) ^ 2).primeFactors,
          Real.log p * ∑ d ∈ (((primorial N) ^ 2).divisors.filter (fun d => p ∣ d)), gabs d
      ≤ 2 * ∑ p ∈ ((primorial N) ^ 2).primeFactors,
          Real.log p * ((gabs p + gabs (p ^ 2)) * Real.exp 2) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro p hp
    rw [primorial_sq_primeFactors] at hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hpN : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    exact mul_le_mul_of_nonneg_left (sum_gabs_divisors_multiples_le hpr hpN)
      (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
  have step6 : 2 * ∑ p ∈ ((primorial N) ^ 2).primeFactors,
          Real.log p * ((gabs p + gabs (p ^ 2)) * Real.exp 2)
      ≤ 4 * Real.exp 2 * ∑' n : ℕ, (4 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [primorial_sq_primeFactors]
    have hrw : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
            Real.log p * ((gabs p + gabs (p ^ 2)) * Real.exp 2)
        = Real.exp 2 * (2 * ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
            Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [gabs_prime_add_sq (Finset.mem_filter.mp hp).2]
      ring
    rw [hrw,
        show (2 : ℝ) * (Real.exp 2 * (2 * ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
              Real.log p / ((p : ℝ) * ((p : ℝ) - 1))))
            = 4 * Real.exp 2 * (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
              Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) from by ring]
    exact mul_le_mul_of_nonneg_left (sum_log_div_primes_le N) (by positivity)
  exact step12.trans (step3.trans (step4.le.trans (step5.trans step6)))

/-- **Sharp Mertens, fully unconditional.** `(∑_{n≤N} μ²/φ)/log N → 1` with no axioms beyond
`[propext, Classical.choice, Quot.sound]`: both partial-sum bounds (`sum_norm_bAF_le` and
`sum_norm_bAF_log_le`) are now proved directly on `bAF`. -/
theorem sharp_mertens_unconditional :
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, gMoebiusSqTotient n) / Real.log N)
      Filter.atTop (nhds 1) :=
  sharp_mertens_tendsto summable_norm_bAF (summable_norm_bAF_log_of_bound sum_norm_bAF_log_le)

/-- **Sharp Mertens from the two partial-sum bounds (one-shot).** Packages the full
reduction: given the unweighted and `log`-weighted Euler-product bounds (the two
Aristotle leaves), `(∑_{n≤N} μ²/φ)/log N → 1`. Porting `830e5129` (and its
`log`-weighted sister) into `h1`/`h2` makes the sharp Mertens fully unconditional. -/
theorem sharp_mertens_of_bounds {C₁ C₂ : ℝ}
    (h1 : ∀ N, ∑ e ∈ Finset.Icc 1 N, ‖bAF e‖ ≤ C₁)
    (h2 : ∀ N, ∑ e ∈ Finset.Icc 1 N, ‖bAF e‖ * |Real.log (e : ℝ)| ≤ C₂) :
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, gMoebiusSqTotient n) / Real.log N)
      Filter.atTop (nhds 1) :=
  sharp_mertens_tendsto (summable_norm_bAF_of_bound h1) (summable_norm_bAF_log_of_bound h2)

/-- **Sharp Mertens from the log-weighted bound ALONE** (the unweighted bound #1 is now
discharged unconditionally via `summable_norm_bAF`). So `(∑_{n≤N} μ²/φ)/log N → 1` rests on
the single remaining ingredient: the `log`-weighted partial-sum bound `h2` (the von-Mangoldt
/ divisor-sum reduction to the convergent `∑_p (log p)/(p(p-1))`, see `sum_log_div_primes_le`;
on Aristotle `blog 4b5e45de`). -/
theorem sharp_mertens_of_log_bound {C₂ : ℝ}
    (h2 : ∀ N, ∑ e ∈ Finset.Icc 1 N, ‖bAF e‖ * |Real.log (e : ℝ)| ≤ C₂) :
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, gMoebiusSqTotient n) / Real.log N)
      Filter.atTop (nhds 1) :=
  sharp_mertens_tendsto summable_norm_bAF (summable_norm_bAF_log_of_bound h2)

/-! ## The SECOND-ORDER asymptotic `∑_{n≤N} μ²/φ = log N + β + o(1)`

The first-order `sharp_mertens_unconditional` (`U(N)/log N → 1`) is NOT enough for the
W-coprime Mertens base at the prime `p = 2` (the geometric inversion in `CoprimeMertens`
becomes the alternating series `∑_k (-1)^k U(N/2^k)`, whose `(p-1)/p = 1/2` value relies on
the *convergent* correction `U(N) - log N → β`, not merely a bounded one). Here we upgrade
`sum_g_decomp` (`U = P·log − Q + R`) to that convergent second-order form, **fully
unconditionally** (both summability inputs are already discharged via `summable_norm_bAF` /
`summable_norm_bAF_log_of_bound sum_norm_bAF_log_le`). The limit constant is
`β = γ − ∑'_e b(e)·log e` (Euler–Mascheroni `γ` minus the convergent log-weighted b-series). -/

open Filter Topology

/-- **Pointwise harmonic remainder limit.** For each fixed `e ≥ 1`,
`r_e(N) = (∑_{m≤⌊N/e⌋} 1/m) − log(N/e) → γ` (Euler–Mascheroni). Proved by squeezing between
mathlib's `eulerMascheroniSeq M = harmonic M − log(M+1)` and
`eulerMascheroniSeq' M = harmonic M − log M` at `M = ⌊N/e⌋ → ∞`, using
`⌊N/e⌋ ≤ N/e < ⌊N/e⌋+1`. -/
theorem r_e_tendsto_gamma (e : ℕ) (he : 1 ≤ e) :
    Tendsto (fun N : ℕ =>
      (∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) - Real.log ((N : ℝ) / (e : ℝ)))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have he0n : 0 < e := he
  have hMtop : Tendsto (fun N : ℕ => N / e) atTop atTop := by
    apply tendsto_atTop_atTop_of_monotone
    · intro a b hab; exact Nat.div_le_div_right hab
    · intro K; exact ⟨K * e, by rw [Nat.mul_div_cancel _ he0n]⟩
  have hlow : Tendsto (fun N : ℕ => Real.eulerMascheroniSeq (N / e)) atTop
      (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_eulerMascheroniSeq.comp hMtop
  have hupp : Tendsto (fun N : ℕ => Real.eulerMascheroniSeq' (N / e)) atTop
      (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_eulerMascheroniSeq'.comp hMtop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop e] with N hN
    have hM1 : 1 ≤ N / e := (Nat.one_le_div_iff he0n).mpr hN
    have hcastle : ((N / e : ℕ) : ℝ) ≤ (N : ℝ) / (e : ℝ) := by exact_mod_cast Nat.cast_div_le
    have hNlt : (N : ℝ) / (e : ℝ) < ((N / e : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ he0]
      have hnat : N < (N / e + 1) * e := by
        have hdm := Nat.div_add_mod N e
        have hmod := Nat.mod_lt N he0n
        have hh : (N / e + 1) * e = e * (N / e) + e := by ring
        omega
      calc (N : ℝ) < (((N / e + 1) * e : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (((N / e : ℕ) : ℝ) + 1) * (e : ℝ) := by push_cast; ring
    have hharm : (∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) = (harmonic (N / e) : ℝ) :=
      (BoundedGaps.Mertens.harmonic_eq_icc_sum (N / e)).symm
    have hNepos : (0 : ℝ) < (N : ℝ) / (e : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast hM1) hcastle
    simp only [Real.eulerMascheroniSeq]
    rw [hharm]
    have hlog : Real.log ((N : ℝ) / (e : ℝ)) ≤ Real.log (((N / e : ℕ) : ℝ) + 1) :=
      Real.log_le_log hNepos hNlt.le
    linarith
  · filter_upwards [eventually_ge_atTop e] with N hN
    have hM1 : 1 ≤ N / e := (Nat.one_le_div_iff he0n).mpr hN
    have hcastle : ((N / e : ℕ) : ℝ) ≤ (N : ℝ) / (e : ℝ) := by exact_mod_cast Nat.cast_div_le
    have hMpos : (0 : ℝ) < ((N / e : ℕ) : ℝ) := by exact_mod_cast hM1
    have hharm : (∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) = (harmonic (N / e) : ℝ) :=
      (BoundedGaps.Mertens.harmonic_eq_icc_sum (N / e)).symm
    have hM0 : N / e ≠ 0 := by omega
    simp only [Real.eulerMascheroniSeq', ite_eq_right hM0]
    rw [hharm]
    have hlog : Real.log ((N / e : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / (e : ℝ)) :=
      Real.log_le_log hMpos hcastle
    linarith

/-- **The remainder term `R(N) → γ`** (dominated convergence). `R(N) = ∑_{e≤N} b(e)·r_e(N)`
with `r_e(N) → γ` pointwise (`r_e_tendsto_gamma`) and `|b(e)·r_e| ≤ ‖b(e)‖` (summable,
`r_e ∈ [0,1]`); Tannery / DCT (`tendsto_tsum_of_dominated_convergence`) gives
`R(N) → γ·∑'_e b(e) = γ·1 = γ`. -/
theorem R_tendsto_gamma :
    Tendsto (fun N : ℕ => ∑ e ∈ Finset.Icc 1 N, (BSharp e / (e : ℝ)) *
        ((∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) - Real.log ((N : ℝ) / (e : ℝ))))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  classical
  set rterm : ℕ → ℕ → ℝ := fun N e =>
    (BSharp e / (e : ℝ)) *
      ((∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) - Real.log ((N : ℝ) / (e : ℝ))) with hrterm
  set rfun : ℕ → ℕ → ℝ := fun N e => if e ∈ Finset.Icc 1 N then rterm N e else 0 with hrfun
  have hsum : Summable (fun e => ‖bAF e‖) := summable_norm_bAF
  have hab : ∀ e : ℕ, Tendsto (fun N => rfun N e) atTop
      (𝓝 (bAF e * Real.eulerMascheroniConstant)) := by
    intro e
    rcases Nat.eq_zero_or_pos e with rfl | he
    · have h0 : (fun N : ℕ => rfun N 0) = fun _ => (0 : ℝ) := by
        funext N; simp [hrfun]
      rw [h0, show bAF 0 * Real.eulerMascheroniConstant = 0 by
        rw [ArithmeticFunction.map_zero]; ring]
      exact tendsto_const_nhds
    · have hlim : Tendsto (fun N : ℕ => rterm N e) atTop
          (𝓝 (bAF e * Real.eulerMascheroniConstant)) := by
        have := (tendsto_const_nhds (x := BSharp e / (e : ℝ))).mul (r_e_tendsto_gamma e he)
        rw [hrterm]
        simp only
        rw [bAF_apply]
        exact this
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop e] with N hN
      simp only [hrfun]
      rw [ite_eq_left (Finset.mem_Icc.mpr ⟨he, hN⟩)]
  have hbound : ∀ᶠ N in atTop, ∀ e, ‖rfun N e‖ ≤ ‖bAF e‖ := by
    refine Eventually.of_forall (fun N e => ?_)
    simp only [hrfun]
    split_ifs with hmem
    · obtain ⟨he1, heN⟩ := Finset.mem_Icc.mp hmem
      have hr := harmonic_remainder_mem he1 heN
      have hr1 : |(∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m) - Real.log ((N : ℝ) / (e : ℝ))| ≤ 1 := by
        rw [abs_le]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      rw [hrterm]
      simp only
      rw [norm_mul]
      have habs : ‖(∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m)
          - Real.log ((N : ℝ) / (e : ℝ))‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact hr1
      calc ‖BSharp e / (e : ℝ)‖ * ‖(∑ m ∈ Finset.Icc 1 (N / e), (1 : ℝ) / m)
              - Real.log ((N : ℝ) / (e : ℝ))‖
          ≤ ‖BSharp e / (e : ℝ)‖ * 1 := mul_le_mul_of_nonneg_left habs (norm_nonneg _)
        _ = ‖BSharp e / (e : ℝ)‖ := mul_one _
        _ = ‖bAF e‖ := by rw [bAF_apply]
    · rw [norm_zero]; exact norm_nonneg _
  have hfinal := tendsto_tsum_of_dominated_convergence hsum hab hbound
  have hg : (∑' e : ℕ, bAF e * Real.eulerMascheroniConstant) = Real.eulerMascheroniConstant := by
    rw [tsum_mul_right, tsum_bAF_eq_one summable_norm_bAF, one_mul]
  rw [hg] at hfinal
  refine hfinal.congr (fun N => ?_)
  rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun e he => by simp only [hrfun]; rw [ite_eq_right he])]
  apply Finset.sum_congr rfl
  intro e he
  simp only [hrfun]; rw [ite_eq_left he, hrterm]

/-- **The log-weighted term `Q(N) → ∑'_e b(e)·log e`** (a convergent constant, since
`∑|b(e)|·|log e| < ∞`). -/
theorem Q_tendsto :
    Tendsto (fun N : ℕ => ∑ e ∈ Finset.Icc 1 N, (BSharp e / (e : ℝ)) * Real.log e) atTop
      (𝓝 (∑' e : ℕ, bAF e * Real.log e)) := by
  have hsummable : Summable (fun e => bAF e * Real.log e) := by
    apply Summable.of_norm
    have heq : (fun e => ‖bAF e * Real.log (e : ℝ)‖) = fun e => ‖bAF e‖ * |Real.log (e : ℝ)| := by
      funext e; rw [norm_mul, Real.norm_eq_abs (Real.log (e : ℝ))]
    rw [heq]; exact summable_norm_bAF_log_of_bound sum_norm_bAF_log_le
  have hHS : HasSum (fun e => bAF e * Real.log e) (∑' e, bAF e * Real.log e) := hsummable.hasSum
  have hshift : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), bAF n * Real.log n) atTop
      (𝓝 (∑' e, bAF e * Real.log e)) := by
    have := hHS.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hg0 : (fun n : ℕ => bAF n * Real.log (n : ℝ)) 0 = 0 := by
    simp only [ArithmeticFunction.map_zero, zero_mul]
  have hbridge : ∀ N : ℕ, ∑ e ∈ Finset.Icc 1 N, (BSharp e / (e : ℝ)) * Real.log e
      = ∑ n ∈ Finset.range (N + 1), bAF n * Real.log n := by
    intro N
    rw [← sum_Icc_eq_sum_range_succ hg0 N]
    exact Finset.sum_congr rfl (fun e _ => by rw [bAF_apply])
  simpa only [hbridge] using hshift

set_option maxHeartbeats 400000 in
-- The tail-tsum `≤`-chain (norm_tsum_le_tsum_norm, tsum_mul_right, Summable.tsum_le_tsum)
-- pushes elaboration past the 200k default; 400k suffices.
/-- **The main coefficient gives `(P(N) − 1)·log N → 0`.** Since `P(N) = ∑_{e≤N} b(e) → 1`
with `1 − P(N) = ∑'_{i} b(i+N+1)`, and the log-weighted b-series is summable, the tail
satisfies `log N · ∑'_{i}|b(i+N+1)| ≤ ∑'_{i} ‖b(i+N+1)‖·|log(i+N+1)| → 0` (because for
`e > N`, `log N ≤ log e`). This is the rate `P(N) − 1 = o(1/log N)` that the second-order
asymptotic needs. -/
theorem P_minus_one_mul_log_tendsto_zero :
    Tendsto (fun N : ℕ => ((∑ e ∈ Finset.Icc 1 N, BSharp e / (e : ℝ)) - 1) * Real.log N) atTop
      (𝓝 0) := by
  set h : ℕ → ℝ := fun e => ‖bAF e‖ * |Real.log (e : ℝ)| with hh
  have hsumh : Summable h := by
    rw [hh]; exact summable_norm_bAF_log_of_bound sum_norm_bAF_log_le
  have hsumb : Summable bAF := summable_norm_bAF.of_norm
  have htail0 : Tendsto (fun N : ℕ => ∑' i, h (i + (N + 1))) atTop (𝓝 0) := by
    have := (tendsto_sum_nat_add h).comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hbz : (fun n : ℕ => bAF n) 0 = 0 := ArithmeticFunction.map_zero
  have hbridgeP : ∀ N : ℕ, ∑ e ∈ Finset.Icc 1 N, BSharp e / (e : ℝ)
      = ∑ n ∈ Finset.range (N + 1), bAF n := by
    intro N
    rw [← sum_Icc_eq_sum_range_succ hbz N]
    exact Finset.sum_congr rfl (fun e _ => by rw [bAF_apply])
  refine squeeze_zero_norm' ?_ htail0
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hlogN : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hPtail : (∑ e ∈ Finset.Icc 1 N, BSharp e / (e : ℝ)) - 1 = -(∑' i, bAF (i + (N + 1))) := by
    have hsplit := hsumb.sum_add_tsum_nat_add (N + 1)
    rw [tsum_bAF_eq_one summable_norm_bAF] at hsplit
    rw [hbridgeP N]; linarith
  rw [Real.norm_eq_abs, hPtail, neg_mul, abs_neg, abs_mul, abs_of_nonneg hlogN]
  have hnormtail_sum : Summable (fun i => ‖bAF (i + (N + 1))‖) :=
    (summable_nat_add_iff (f := fun n => ‖bAF n‖) (N + 1)).mpr summable_norm_bAF
  have htailsum : Summable (fun i => h (i + (N + 1))) := (summable_nat_add_iff (f := h) (N + 1)).mpr hsumh
  calc |∑' i, bAF (i + (N + 1))| * Real.log N
      ≤ (∑' i, ‖bAF (i + (N + 1))‖) * Real.log N := by
        apply mul_le_mul_of_nonneg_right _ hlogN
        rw [← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm hnormtail_sum
    _ = ∑' i, ‖bAF (i + (N + 1))‖ * Real.log N := by rw [tsum_mul_right]
    _ ≤ ∑' i, h (i + (N + 1)) := by
        refine Summable.tsum_le_tsum (fun i => ?_) (hnormtail_sum.mul_right _) htailsum
        rw [hh]
        simp only
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [abs_of_nonneg (Real.log_nonneg (by
          have : (1 : ℝ) ≤ ((i + (N + 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega)
          exact this))]
        apply Real.log_le_log (by exact_mod_cast hN1)
        exact_mod_cast by omega

/-- **Sharp Mertens, second order (UNCONDITIONAL): `∑_{n≤N} μ²/φ − log N → β`.**
With `β = γ − ∑'_e b(e)·log e`. Combines `sum_g_decomp` (`U = P·log − Q + R`) with the three
sub-limits `(P−1)·log → 0`, `Q → ∑'b·log`, `R → γ`. This is the convergent correction needed
to evaluate the `p = 2` W-coprime Mertens base (`CoprimeMertens`), where the first-order
`sharp_mertens_unconditional` is insufficient. -/
theorem sum_g_second_order :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, gMoebiusSqTotient n) - Real.log N)
      atTop (𝓝 (Real.eulerMascheroniConstant - ∑' e : ℕ, bAF e * Real.log e)) := by
  have key := ((P_minus_one_mul_log_tendsto_zero.sub Q_tendsto).add R_tendsto_gamma)
  have hval : (0 : ℝ) - (∑' e : ℕ, bAF e * Real.log e) + Real.eulerMascheroniConstant
      = Real.eulerMascheroniConstant - ∑' e : ℕ, bAF e * Real.log e := by ring
  rw [hval] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN1
  rw [sum_g_decomp N hN1]; ring

/-- **Existential second-order form.** There is a constant `β` with `U(N) − log N → β`.
The convenient interface for the `p = 2` alternating-sum cancellation in `CoprimeMertens`. -/
theorem exists_sum_g_second_order :
    ∃ β : ℝ, Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, gMoebiusSqTotient n) - Real.log N)
      atTop (𝓝 β) :=
  ⟨_, sum_g_second_order⟩

end BoundedGaps.SharpMertens
