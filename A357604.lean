import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# OEIS A357604의 증가폭 기록에 대한 형식 증명

Lean 4.19.0과 mathlib v4.19.0을 사용한다.
마지막 정리 `Upward.A357604_upward`와 바로 앞의 `Upward.count`가 정리의 뜻을 명시한다.
n은 양수이며 기록은 앞선 모든 양의 인덱스에서의 증가폭보다 엄격히 커야 한다.
증가폭은 정수로 계산한다. 첫 기록은 n = 1이다.

핵심은 `dyadic_max`이다. J(N) = a(N) - a(N-1)로 두면 2^k ≤ N < 2^(k+1)
구간에서 J(N)은 J(2^k)를 넘을 수 없다. `F_step`은 양 끝의 변화를 결정한다.
지수 0을 제외하고, 2^j - 1이 소수가 아닐 때만 새 기록이 생긴다.
하락폭에 관한 별도 주장은 이 파일의 범위에 포함되지 않는다.

문제 출처  https://oeis.org/A357604
관련 수열  https://oeis.org/A135972
-/

set_option autoImplicit false

/-! ## 1. 수열의 정의와 보조 기호 -/

namespace Upward
open Finset
open scoped Classical

/-- Indicator of positive powers of primes, including primes themselves. -/
noncomputable def P (x : ℕ) : ℤ := if IsPrimePow x then 1 else 0
/-- Count the indices, with repeated quotients counted separately. -/
noncomputable def a (n : ℕ) : ℤ := ∑ k ∈ Icc 1 n, P (n / k)
/-- Signed upward jump, indexed by the right endpoint. -/
noncomputable def J (N : ℕ) : ℤ := a N - a (N-1)
noncomputable def gain (N : ℕ) : ℤ := ∑ d ∈ N.divisors, P d
noncomputable def loss (N : ℕ) : ℤ := ∑ d ∈ N.divisors, P (d-1)
noncomputable def om (m : ℕ) : ℕ := m.primeFactorsList.length
noncomputable def cut (m : ℕ) : ℕ :=
  (if 3 ∣ m then 1 else 0) + (if 9 ∣ m then 1 else 0) + (if 5 ∣ m then 1 else 0)
noncomputable def remCount (m : ℕ) : ℕ := om m - cut m
noncomputable def RecordAt (n : ℕ) : Prop :=
  0 < n ∧ ∀ i : ℕ, 0 < i → i < n → a (i+1) - a i < a (n+1) - a n
end Upward

/-! ## 2. 정수 몫의 변화와 약수 합 -/

namespace Upward
open Finset

/-- Padding by the next index does not change the count, since its quotient is zero. -/
private theorem pad_count (n : ℕ) : a n = ∑ k ∈ Icc 1 (n + 1), P (n / k) := by
  unfold a
  apply Finset.sum_subset
  · intro k hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩
  · intro k hk hk'
    have hl := (mem_Icc.mp hk).1
    have hnk : n < k := lt_of_not_ge fun hkn => hk' (mem_Icc.mpr ⟨hl, hkn⟩)
    rw [Nat.div_eq_of_lt hnk]
    simp [P, not_isPrimePow_zero]

/-- The quotient increases precisely for divisors. Pair each such divisor k
with its complementary divisor N/k to express the net change. -/
theorem jump_eq {N : ℕ} (h : 0 < N) : J N = gain N - loss N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  unfold J
  rw [Nat.succ_sub_one, pad_count n, a, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ k ∈ (n + 1).divisors, (P ((n + 1) / k) - P (n / k)) := by
      symm
      apply Finset.sum_subset
      · intro k hk
        have hd := (Nat.mem_divisors.mp hk).1
        exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd h, Nat.le_of_dvd h hd⟩
      · intro k _ hk
        have hn : ¬ k ∣ n + 1 := fun hd => hk (Nat.mem_divisors.mpr ⟨hd, h.ne'⟩)
        rw [Nat.succ_div_of_not_dvd hn, sub_self]
    _ = ∑ k ∈ (n + 1).divisors, (P ((n + 1) / k) - P ((n + 1) / k - 1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.succ_div_of_dvd (Nat.mem_divisors.mp hk).1, Nat.add_sub_cancel]
    _ = _ := by
      unfold gain loss
      rw [← Finset.sum_sub_distrib]
      exact Nat.sum_div_divisors (n + 1) (fun d => P d - P (d - 1))

end Upward

/-! ## 3. 새로 들어오는 항과 소인수의 중복도 -/

namespace Upward
open Finset
open scoped Classical

private lemma gain_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    gain (p ^ k) = (om (p ^ k) : ℤ) := by
  rw [gain, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ',
    om, hp.primeFactorsList_pow, List.length_replicate]
  simp [P, not_isPrimePow_one, isPrimePow_pow_iff (Nat.succ_ne_zero _), hp.prime.isPrimePow]

private lemma gain_mul {x y : ℕ} (hxy : Nat.Coprime x y)
    (hx : gain x = (om x : ℤ)) (hy : gain y = (om y : ℤ)) :
    gain (x * y) = (om (x * y) : ℤ) := by
  simp only [gain, P, ← Finset.sum_filter] at hx hy ⊢
  rw [Nat.mul_divisors_filter_prime_pow hxy, Finset.filter_union,
    Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hxy), hx, hy]
  simp only [om, (Nat.perm_primeFactorsList_mul_of_coprime hxy).length_eq,
    List.length_append, Nat.cast_add]

/-- The prime-power divisors contribute one for each prime factor, with repetition. -/
theorem gain_eq (N : ℕ) : gain N = (om N : ℤ) := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · simp [h0, gain, om]
    by_cases h1 : n = 1
    · simpa [h1] using (gain_pow Nat.prime_two 0)
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hk : 0 < n.factorization p :=
      hp.factorization_pos_of_dvd h0 (Nat.minFac_dvd n)
    have hlt : ordCompl[p] n < n :=
      Nat.div_lt_self (Nat.pos_of_ne_zero h0) (Nat.one_lt_pow hk.ne' hp.one_lt)
    have hcop : Nat.Coprime (ordProj[p] n) (ordCompl[p] n) :=
      (Nat.coprime_ordCompl hp h0).pow_left _
    have h := gain_mul hcop (gain_pow hp _) (ih _ hlt)
    rw [Nat.ordProj_mul_ordCompl_eq_self] at h
    exact h

end Upward

/-! ## 4. 3, 9, 5에서 빠지는 항의 하한 -/

namespace Upward
open Finset

/-- Besides the divisors of the power of two, each of 3, 9, 5 dividing
    the other factor contributes a distinct term of value one. -/
theorem loss_lower (u m : ℕ) (hm : 0 < m) :
    loss (2^u) + (cut m : ℤ) ≤ loss (2^u * m) := by
  let extra := ({3, 9, 5} : Finset ℕ).filter (fun d => d ∣ m)
  have hsum : (∑ d ∈ extra, P (d - 1)) = (cut m : ℤ) := by
    have h2 : P 2 = 1 := if_pos Nat.prime_two.isPrimePow
    have h8 : P 8 = 1 := if_pos ((isPrimePow_nat_iff 8).mpr
      ⟨2, 3, Nat.prime_two, by decide, rfl⟩)
    have h4 : P 4 = 1 := if_pos ((isPrimePow_nat_iff 4).mpr
      ⟨2, 2, Nat.prime_two, by decide, rfl⟩)
    unfold extra
    rw [sum_filter, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp [cut, h2, h8, h4, apply_ite (fun n : ℕ => (n : ℤ)), add_assoc]
  have hd : Disjoint (2^u : ℕ).divisors extra := by
    have h3 : ¬ 3 ∣ (2 : ℕ)^u := fun h =>
      (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow h)
    have h5 : ¬ 5 ∣ (2 : ℕ)^u := fun h =>
      (by decide : ¬ 5 ∣ (2 : ℕ)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
    refine disjoint_left.mpr ?_
    intro d hd he
    have h := Nat.dvd_of_mem_divisors hd
    have hc := (mem_filter.mp he).1
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact h3 h
    · exact h3 (dvd_trans (by decide : 3 ∣ (9 : ℕ)) h)
    · exact h5 h
  have hn : 2^u * m ≠ 0 := by positivity
  have hs : (2^u : ℕ).divisors ∪ extra ⊆ (2^u * m).divisors := by
    refine union_subset (Nat.divisors_subset_of_dvd hn (dvd_mul_right _ _)) ?_
    intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (mem_filter.mp hd).2 _, hn⟩
  unfold loss
  rw [← hsum, ← sum_union hd]
  apply sum_le_sum_of_subset_of_nonneg hs
  intro d _ _
  unfold P
  split <;> simp

end Upward

/-! ## 5. 메르센 수와 소수 거듭제곱 -/

namespace Upward

private theorem two_le_exponent {j : ℕ} (h : 2 ≤ 2^j - 1) : 2 ≤ j := by
  by_contra hj
  have hb : j = 0 ∨ j = 1 := by omega
  rcases hb with rfl | rfl <;> norm_num at h

/-- For odd p, an even power of p is 1 modulo 2(p+1). -/
private theorem even_exp {p : ℕ} (ho : Odd p) (n : ℕ) :
    ∃ q : ℕ, p ^ (2*n) = 2 * (p+1) * q + 1 := by
  obtain ⟨b, rfl⟩ := ho
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * (2*b+1)^2 + b, ?_⟩
    rw [Nat.mul_succ, pow_add, hq]
    ring

private theorem odd_dvd_two_exp {c j : ℕ} (hd : 2*c+1 ∣ 2^j) :
    2*c+1 = 1 := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases k with
  | zero => simpa using hk
  | succ k =>
    rw [pow_succ] at hk
    omega

/-- A prime power of the form 2^j - 1 must be prime. -/
theorem mersenne_pp (j : ℕ) : IsPrimePow (2^j - 1 : ℕ) ↔ Nat.Prime (2^j - 1) := by
  refine ⟨fun h => ?_, fun h => h.isPrimePow⟩
  have hj := two_le_exponent h.two_le
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp h
  have hv : p^k + 1 = 2^j := by
    rw [he, Nat.sub_add_cancel Nat.one_le_two_pow]
  obtain ⟨s,hs⟩ : ∃ s : ℕ, 2^j = 4*s := by
    refine ⟨2^(j-2), ?_⟩
    calc
      2^j = 2^(2+(j-2)) := by rw [Nat.add_sub_of_le hj]
      _ = 4 * 2^(j-2) := by rw [pow_add]; rfl
  have ho : Odd p := by
    apply hp.odd_of_ne_two
    intro h2
    subst p
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ] at hv
      omega
  obtain ⟨n,hn⟩ : ∃ n : ℕ, k = 2*n ∨ k = 2*n+1 := ⟨k/2, by omega⟩
  obtain ⟨q,hq⟩ := even_exp ho n
  rcases hn with hn | hn
  · obtain ⟨b,hb⟩ := ho
    rw [hn,hq,hb,hs] at hv
    have heven : 2*(2*b+1+1)*q = 4*((b+1)*q) := by ring
    rw [heven] at hv
    omega
  · have heq : 2^j = (2*(q*p)+1)*(p+1) := by
      rw [← hv,hn,pow_succ,hq]
      ring
    have hodd := odd_dvd_two_exp (c := q*p) (j := j) ⟨p+1, heq⟩
    rw [hodd,one_mul] at heq
    rw [heq,Nat.add_sub_cancel]
    exact hp

private theorem pow_sub_dvd {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    x - 1 ∣ x^n - 1 := by
  have h : ∃ z : ℕ, x^n = (x-1)*z+1 := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨z*x+1, ?_⟩
      rw [pow_succ,hz]
      have hh : x-1+1 = x := Nat.sub_add_cancel hx
      calc
        _ = (x-1)*(z*x)+(x-1+1) := by rw [add_mul, one_mul, mul_assoc, hh]
        _ = _ := by ring
  obtain ⟨z,hz⟩ := h
  exact ⟨z, by rw [hz,Nat.add_sub_cancel]⟩

/-- The exponent of a Mersenne prime is prime. -/
theorem exponent_prime {j : ℕ} (h : Nat.Prime (2^j - 1)) : Nat.Prime j := by
  refine Nat.prime_def.mpr ⟨two_le_exponent h.two_le, ?_⟩
  intro d hd
  have hv := pow_sub_dvd (x := 2^d) Nat.one_le_two_pow (j / d)
  rw [← pow_mul, Nat.mul_div_cancel' hd] at hv
  have hm : ∀ u v : ℕ, 2^u - 1 = 2^v - 1 → u = v := by
    intro u v huv
    apply Nat.pow_right_injective (a := 2) le_rfl
    change (2:ℕ)^u = 2^v
    have hu : 1 ≤ 2^u := Nat.one_le_two_pow
    have hv' : 1 ≤ 2^v := Nat.one_le_two_pow
    omega
  exact (h.eq_one_or_self_of_dvd _ hv).imp (hm d 1) (hm d j)

end Upward

/-! ## 6. 연속 구간에서 소수가 아닌 지수의 개수 -/

namespace Upward

/-- Count 1 and the multiples of 2 or 3 other than those two primes. -/
private noncomputable def baseline (i : ℕ) : ℤ :=
  ((i / 2 : ℕ) : ℤ) + (i / 3 : ℕ) - (i / 6 : ℕ)
  + (if 1 ≤ i then 1 else 0) - (if 2 ≤ i then 1 else 0)
  - (if 3 ≤ i then 1 else 0)

private theorem baseline_range (i : ℕ) :
    -5 ≤ 3 * baseline i - 2 * (i : ℤ) ∧ 3 * baseline i - 2 * (i : ℤ) ≤ 1 := by
  have hi : i % 6 < 6 := Nat.mod_lt _ (by decide)
  unfold baseline
  interval_cases h : i % 6 <;> omega

private theorem baseline_step (i : ℕ) :
    baseline (i+1) ≤ baseline i + 1 := by
  have hi : i % 6 < 6 := Nat.mod_lt _ (by decide)
  unfold baseline
  interval_cases h : i % 6 <;> omega

private theorem baseline_prime (i : ℕ) (p : Nat.Prime (i+1)) :
    baseline (i+1) ≤ baseline i := by
  have h₂ := (Nat.dvd_prime_two_le p (m := 2) (by decide)).mp
  have h₃ := (Nat.dvd_prime_two_le p (m := 3) (by decide)).mp
  have hp := p.two_le
  have hi : i % 6 < 6 := Nat.mod_lt _ (by decide)
  unfold baseline
  interval_cases h : i % 6 <;> omega

/-- In an interval of length L, at least ⌈2L/3⌉ − 2 exponents are nonprime. -/
theorem block_bound (f : ℕ → ℤ) (step : ∀ i, f i ≤ f (i+1))
    (grow : ∀ i, ¬ Nat.Prime (i+1) → f i + 1 ≤ f (i+1)) (u L : ℕ) :
    f u + (L : ℤ) - ((L / 3 : ℕ) : ℤ) - 2 ≤ f (u + L) := by
  have h : f u + baseline (u+L) - baseline u ≤ f (u+L) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [← Nat.add_assoc]
      by_cases hp : Nat.Prime (u+L+1)
      · have := baseline_prime (u+L) hp
        have := step (u+L)
        omega
      · have := baseline_step (u+L)
        have := grow (u+L) hp
        omega
  have hu := (baseline_range u).2
  have hv := (baseline_range (u+L)).1
  omega

end Upward

/-! ## 7. 홀수 부분의 크기와 보정한 소인수 개수 -/

namespace Upward

private theorem list_size_bound (b : ℕ) (l : List ℕ)
    (h : ∀ p ∈ l, b ≤ p) : b ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, List.prod_cons, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

private theorem factor_size_bound {m b r : ℕ} (hm : 0 < m) (hb : 0 < b)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → b ≤ p)
    (hr : r ≤ om m) : b ^ r ≤ m := by
  calc
    b ^ r ≤ b ^ m.primeFactorsList.length := Nat.pow_le_pow_right hb hr
    _ ≤ m.primeFactorsList.prod := list_size_bound b _ (fun p hp =>
      h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
    _ = m := Nat.prod_primeFactorsList hm.ne'

private theorem factor_five_bound {m r : ℕ} (hm : 0 < m)
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (hr : r ≤ om m) : 5 ^ r ≤ m := by
  apply factor_size_bound hm (by decide) _ hr
  intro p hp hd
  have hl := hp.two_le
  have hn2 : p ≠ 2 := by rintro rfl; exact h2 hd
  have hn3 : p ≠ 3 := by rintro rfl; exact h3 hd
  have hn4 : p ≠ 4 := by rintro rfl; exact h2 (Nat.dvd_trans (by decide : 2 ∣ 4) hd)
  omega

private theorem outside_nine_bound {m : ℕ} (hm : 0 < m) (h2 : ¬ 2 ∣ m)
    (h9 : ¬ 9 ∣ m) (hr : 2 ≤ remCount m) : 4 ^ remCount m * 2 ≤ m := by
  by_cases h3 : 3 ∣ m
  · have hc : 1 ≤ cut m := by unfold cut; rw [if_pos h3]; omega
    obtain ⟨s, rfl⟩ := h3
    have hs : 0 < s := by omega
    have hs2 : ¬ 2 ∣ s := fun h => h2 (dvd_mul_of_dvd_right h 3)
    have hs3 : ¬ 3 ∣ s := fun h => h9 (Nat.mul_dvd_mul_left 3 h)
    have he : om (3*s) = 1 + om s := by
      unfold om
      rw [(Nat.perm_primeFactorsList_mul (by decide : 3 ≠ 0) hs.ne').length_eq,
        List.length_append, Nat.primeFactorsList_prime (by decide : Nat.Prime 3)]
      rfl
    have hu : remCount (3*s) ≤ om s := by unfold remCount; omega
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (by decide : 2 ≤ 3)
      ((Nat.pow_le_pow_left (by decide : 4 ≤ 5) _).trans (factor_five_bound hs hs2 hs3 hu))
  by_cases h5 : 5 ∣ m
  · have hc : cut m = 1 := by simp [cut, h3, h9, h5]
    have hu : remCount m + 1 ≤ om m := by unfold remCount at *; omega
    calc
      _ ≤ 5 ^ remCount m * 5 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 4 ≤ 5) _) (by decide)
      _ = 5 ^ (remCount m + 1) := (Nat.pow_succ _ _).symm
      _ ≤ m := factor_five_bound hm h2 h3 hu
  have hu : 7 ^ remCount m ≤ m := by
    apply factor_size_bound hm (by decide) _ (Nat.sub_le (om m) (cut m))
    intro p hp hd
    have hl := hp.two_le
    have hn2 : p ≠ 2 := by rintro rfl; exact h2 hd
    have hn3 : p ≠ 3 := by rintro rfl; exact h3 hd
    have hn4 : p ≠ 4 := by rintro rfl; exact h2 (Nat.dvd_trans (by decide : 2 ∣ 4) hd)
    have hn5 : p ≠ 5 := by rintro rfl; exact h5 hd
    have hn6 : p ≠ 6 := by rintro rfl; exact h2 (Nat.dvd_trans (by decide : 2 ∣ 6) hd)
    omega
  apply le_trans _ hu
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hr
  rw [hj, Nat.pow_add, Nat.pow_add, Nat.mul_right_comm]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide : 4 ≤ 7) _)

theorem rem_size {m : ℕ} (hm : 0 < m) (ho : Odd m) (hr : 2 ≤ remCount m) :
    3 * remCount m + 4 ≤ 2 * Nat.log 2 m := by
  have h2 : ¬ 2 ∣ m := by
    obtain ⟨a,ha⟩ := ho
    rintro ⟨b,hb⟩
    omega
  by_cases h9 : 9 ∣ m
  · have h3 : 3 ∣ m := Nat.dvd_trans (by decide : 3 ∣ 9) h9
    have hc : 2 ≤ cut m := by unfold cut; rw [if_pos h3, if_pos h9]; omega
    have hu : remCount m + 2 ≤ om m := by unfold remCount at *; omega
    have hpow : 3 ^ (remCount m + 2) ≤ m := by
      apply factor_size_bound hm (by decide) _ hu
      intro p hp hd
      have hl := hp.two_le
      have hn2 : p ≠ 2 := by rintro rfl; exact h2 hd
      omega
    have he : 3 * (remCount m + 2) < (Nat.log 2 m + 1) * 2 := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      calc
        _ = (2 ^ 3) ^ (remCount m + 2) := Nat.pow_mul _ _ _
        _ ≤ (3 ^ 2) ^ (remCount m + 2) := Nat.pow_le_pow_left (by decide) _
        _ = (3 ^ (remCount m + 2)) ^ 2 := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        _ ≤ m ^ 2 := Nat.pow_le_pow_left hpow _
        _ < (2 ^ (Nat.log 2 m + 1)) ^ 2 :=
          Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m) (by decide)
        _ = _ := (Nat.pow_mul _ _ _).symm
    omega
  have hpow : 2 ^ (2 * remCount m + 1) ≤ m := by
    rw [Nat.pow_succ, Nat.pow_mul]
    exact outside_nine_bound hm h2 h9 hr
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
  omega

end Upward

/-! ## 8. 2의 거듭제곱에서의 증가폭과 작은 예외 -/

namespace Upward

/-- Restrict the signed jump to powers of two. -/
noncomputable def F (i : ℕ) : ℤ := J (2^i)

theorem F_eq (i : ℕ) : F i = (i : ℤ) - loss (2^i) := by
  rw [F, jump_eq (by positivity), gain_eq, om, Nat.prime_two.primeFactorsList_pow,
    List.length_replicate]

/-- A new divisor contributes exactly one unless its predecessor is prime. -/
theorem F_step (i : ℕ) :
    F (i+1) = F i + (if Nat.Prime (2^(i+1)-1) then 0 else 1) := by
  rw [F_eq, F_eq, loss, loss, Nat.sum_divisors_prime_pow Nat.prime_two,
      Nat.sum_divisors_prime_pow Nat.prime_two, Finset.sum_range_succ]
  have hp : P (2^(i+1)-1) = if Nat.Prime (2^(i+1)-1) then 1 else 0 := by
    simp only [P, mersenne_pp]
  rw [hp]
  split <;> omega

theorem F_mono : Monotone F := by
  apply monotone_nat_of_le_succ
  intro i
  rw [F_step]
  split <;> omega

theorem F_grow (i : ℕ) (h : ¬ Nat.Prime (i+1)) : F i + 1 ≤ F (i+1) := by
  rw [F_step, if_neg (mt exponent_prime h)]

/-- Prime powers dividing the odd part give at most this many extra gains,
after subtracting the losses known from the three distinguished divisors. -/
theorem odd_bound (u m : ℕ) (hm : 0 < m) :
    J (2^u * m) ≤ F u + (remCount m : ℤ) := by
  have hp : 0 < (2 : ℕ)^u := by positivity
  have hlen : om (2^u * m) = u + om m := by
    simp only [om, (Nat.perm_primeFactorsList_mul hp.ne' hm.ne').length_eq,
      List.length_append, Nat.prime_two.primeFactorsList_pow, List.length_replicate]
  have hl := loss_lower u m hm
  rw [jump_eq (Nat.mul_pos hp hm), gain_eq, hlen, F_eq, remCount]
  omega

/-- Only the pair of successive primes 2,3 can obstruct growth over two steps. -/
theorem F_two_steps (u : ℕ) (hu : u ≠ 1) : F u + 1 ≤ F (u+2) := by
  by_cases hp : Nat.Prime (u+1)
  · have hn : ¬ Nat.Prime (u+2) := by
      intro h
      have ha := hp.eq_two_or_odd
      have hb := h.eq_two_or_odd
      have hc := hp.two_le
      omega
    exact (add_le_add_right (F_mono (Nat.le_succ u)) 1).trans (F_grow (u+1) hn)
  · exact (F_grow u hp).trans (F_mono (Nat.le_succ (u+1)))

theorem F_three_steps (u : ℕ) : F u + 1 ≤ F (u+3) := by
  by_cases hu : u = 1
  · subst u
    exact (add_le_add_right (F_mono (by decide : 1 ≤ 3)) 1).trans (F_grow 3 (by decide))
  · exact (F_two_steps u hu).trans (F_mono (Nat.le_succ (u+2)))

/-- For small odd parts the only possible single residual gain comes from 7. -/
theorem small_one {m : ℕ} (ho : Odd m) (hb : m < 8) (hr : remCount m = 1) :
    m = 7 := by
  have h := Nat.odd_iff.mp ho
  have hc : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by omega
  rcases hc with rfl | rfl | rfl | h7
  · simp [remCount, om] at hr
  · simp [remCount, cut, om, Nat.primeFactorsList_prime Nat.prime_three] at hr
  · simp [remCount, cut, om, Nat.primeFactorsList_prime (by decide : Nat.Prime 5)] at hr
  · exact h7

theorem one_residual (u m : ℕ) (hm : 0 < m) (ho : Odd m) (hr : remCount m = 1) :
    J (2^u * m) ≤ F (u + Nat.log 2 m) := by
  have hx := odd_bound u m hm
  rw [hr, Nat.cast_one] at hx
  by_cases hb : m < 8
  · obtain rfl := small_one ho hb hr
    rw [show Nat.log 2 7 = 2 from Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)]
    by_cases hu : u = 1
    · subst u
      -- N = 14. Evaluate the original floor sums in the kernel.
      exact le_of_eq (show J (2^1 * 7) = F (1 + 2) by decide +kernel)
    · exact hx.trans (F_two_steps u hu)
  · have hL : 3 ≤ Nat.log 2 m :=
      Nat.le_log_of_pow_le (by decide) (by change 8 ≤ m; omega)
    exact hx.trans ((F_three_steps u).trans (F_mono (Nat.add_le_add_left hL u)))

end Upward

/-! ## 9. 각 구간의 최댓값과 기록 위치의 필요충분조건 -/

namespace Upward

/-- The jump at the left endpoint of a dyadic interval is a maximum on that
interval. Equality at other points is allowed. -/
theorem dyadic_max {N : ℕ} (hn : 0 < N) : J N ≤ F (Nat.log 2 N) := by
  obtain ⟨u, m, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
  have he : Nat.log 2 (2^u * m) = u + Nat.log 2 m := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hm.ne')
    · rw [Nat.add_assoc, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) m) (by positivity)
  rw [he]
  have hx := odd_bound u m hm
  rcases (show remCount m = 0 ∨ remCount m = 1 ∨ 2 ≤ remCount m by omega) with h0 | h1 | hr
  · rw [h0, Nat.cast_zero, add_zero] at hx
    exact hx.trans (F_mono (Nat.le_add_right _ _))
  · exact one_residual u m hm ho h1
  · have hs := rem_size hm ho hr
    have hb := block_bound F (fun i => F_mono (Nat.le_succ i)) F_grow u (Nat.log 2 m)
    omega

theorem jump_succ (n : ℕ) : J (n+1) = a (n+1) - a n := by
  rw [J, Nat.add_one_sub_one]

/-- A strict record must occur at the very start of its dyadic block. -/
theorem record_power {n : ℕ} (h : RecordAt n) : n+1 = 2^(Nat.log 2 (n+1)) := by
  have hn := h.1
  have hl : 1 ≤ Nat.log 2 (n+1) := Nat.le_log_of_pow_le (by decide) (by simp; omega)
  have hp : 1 < 2^(Nat.log 2 (n+1)) := Nat.one_lt_pow (by omega) (by decide)
  have hle : 2 ^ Nat.log 2 (n+1) ≤ n+1 := Nat.pow_log_le_self 2 (by omega)
  by_contra he
  have hs := h.2 (2^(Nat.log 2 (n+1))-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^(Nat.log 2 (n+1))), ← jump_succ] at hs
  exact (not_lt_of_ge (dyadic_max (Nat.succ_pos n))) hs

theorem record_nonprime {n : ℕ} (h : RecordAt n) : ¬ Nat.Prime n := by
  intro hp
  obtain ⟨k, he⟩ : ∃ k : ℕ, n+1 = 2^(k+1) := by
    have hn := record_power h
    cases hq : Nat.log 2 (n+1) with
    | zero => rw [hq, pow_zero] at hn; have := h.1; omega
    | succ k => exact ⟨k, by rw [hq] at hn; exact hn⟩
  have ha := hp.two_le
  have hprev : 1 < 2^k := by rw [pow_succ] at he; omega
  have hs := h.2 (2^k-1) (by omega) (by rw [pow_succ] at he; omega)
  rw [Nat.sub_add_cancel hprev.le, ← jump_succ, he] at hs
  change F k < F (k+1) at hs
  rw [F_step, if_pos (by rwa [← he, Nat.add_one_sub_one]), add_zero] at hs
  exact (lt_irrefl _) hs

/-- Every nonprime Mersenne number with a positive exponent gives a strict
record. Earlier dyadic blocks all have strictly smaller maxima. -/
theorem record_of_nonprime {n j : ℕ} (hj : 0 < j) (he : n+1 = 2^j)
    (hn : ¬ Nat.Prime n) : RecordAt n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hp : 1 < 2^(k+1) := Nat.one_lt_pow (by omega) (by decide)
  refine ⟨by omega, ?_⟩
  intro i _ hi
  rw [← jump_succ, ← jump_succ, he]
  have hlog : Nat.log 2 (i+1) ≤ k := by
    have ht : i+1 < 2^(k+1) := by omega
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero i) ht)
  have hs : J (i+1) ≤ F k := (dyadic_max (Nat.succ_pos i)).trans (F_mono hlog)
  change J (i+1) < F (k+1)
  rw [F_step, if_neg (by rwa [← he, Nat.add_one_sub_one])]
  omega

/-- Exact positive positions of strict upward records in A357604. -/
theorem record_iff (n : ℕ) :
    RecordAt n ↔ (∃ j : ℕ, 0 < j ∧ n+1 = 2^j) ∧ ¬ Nat.Prime n := by
  constructor
  · intro h
    have hp := h.1
    exact ⟨⟨Nat.log 2 (n+1), Nat.log_pos (by decide) (by omega), record_power h⟩,
      record_nonprime h⟩
  · rintro ⟨⟨j, hj, he⟩, hn⟩
    exact record_of_nonprime hj he hn

end Upward

/-! ## 10. 소수와 양의 지수만으로 정의한 원래 수열에 대한 정리 -/

namespace Upward

open Finset

/-- A direct count using only primality, positive exponents and floor division.
    This definition does not use the divisor formula. -/
noncomputable def count (n : ℕ) : ℕ := by
  classical
  exact ((Icc 1 n).filter fun k =>
    ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ p^e = n / k).card

theorem count_eq (n : ℕ) : (count n : ℤ) = a n := by
  classical
  unfold count a P
  simp only [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hf : ((Icc 1 n).filter fun k =>
      ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ p^e = n / k) =
      ((Icc 1 n).filter fun k => IsPrimePow (n / k)) := by
    ext k
    simp only [Finset.mem_filter, isPrimePow_nat_iff]
  rw [hf]

/-- Strict upward record theorem, stated directly in terms of the count.
    At n=1 the strict comparison is vacuous. -/
theorem A357604_upward (n : ℕ) :
    (0 < n ∧ ∀ i : ℕ, 0 < i → i < n →
        (count (i+1) : ℤ) - (count i : ℤ) <
        (count (n+1) : ℤ) - (count n : ℤ)) ↔
    (∃ j : ℕ, 0 < j ∧ n + 1 = 2^j) ∧ ¬ Nat.Prime n := by
  simp only [count_eq]
  exact record_iff n

end Upward
#print Upward.count
#check Upward.A357604_upward
#print axioms Upward.A357604_upward
