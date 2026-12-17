import Mathlib.Tactic

/-!
# Even and odd integers

Mathlib provides the tactics; the definitions and theorems are ours.
-/

namespace Steve

/-- An integer `n` is even if `n = 2 * k` for some integer `k`. -/
def Even (n : ℤ) : Prop := ∃ k : ℤ, n = 2 * k

/-- An integer `n` is odd if `n = 2 * k + 1` for some integer `k`. -/
def Odd (n : ℤ) : Prop := ∃ k : ℤ, n = 2 * k + 1

/-- The sum of two even integers is even. -/
theorem Even.add {m n : ℤ} (hm : Even m) (hn : Even n) : Even (m + n) := by
  -- Since m and n are even, write m = 2 * a and n = 2 * b.
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  -- Then m + n = 2 * a + 2 * b = 2 * (a + b), which is even.
  use a + b
  rw [ha, hb, mul_add]

/-- The sum of two odd integers is even. -/
theorem Odd.add_odd {m n : ℤ} (hm : Odd m) (hn : Odd n) : Even (m + n) := by
  -- Since m and n are odd, write m = 2 * a + 1 and n = 2 * b + 1.
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  -- Then m + n = 2 * a + 2 * b + 2 = 2 * (a + b + 1), which is even.
  use a + b + 1
  rw [ha, hb]
  ring

/-- The product of two odd integers is odd. -/
theorem Odd.mul {m n : ℤ} (hm : Odd m) (hn : Odd n) : Odd (m * n) := by
  -- Since m and n are odd, write m = 2 * a + 1 and n = 2 * b + 1.
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  -- Then m * n = 2 * (2 * a * b + a + b) + 1, which is odd.
  use 2 * a * b + a + b
  rw [ha, hb]
  ring

/-- If an integer is odd, then it is not even. -/
theorem Odd.not_even {n : ℤ} (hn : Odd n) : ¬ Even n := by
  -- Suppose, for contradiction, that n is also even.
  intro hn_even
  -- Since n is odd, write n = 2 * a + 1.
  obtain ⟨a, ha⟩ := hn
  -- Since n is even, write n = 2 * b.
  obtain ⟨b, hb⟩ := hn_even
  -- Then 2 * b = 2 * a + 1, so 2 * (b - a) = 1.
  rw [hb] at ha
  -- This is impossible, since the only integer divisors of 1 are 1 and -1.
  omega

/-- Every integer is either even or odd. -/
theorem Int.even_or_odd (n : ℤ) : Even n ∨ Odd n := by
  -- The remainder of n divided by 2 is either 0 or 1.
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  obtain h0 | h1 := h
  -- Case 1: the remainder is 0, so n = 2 * (n / 2) is even.
  · left
    use n / 2
    omega
  -- Case 2: the remainder is 1, so n = 2 * (n / 2) + 1 is odd.
  · right
    use n / 2
    omega

/-- If `n * n` is even, then `n` is even. -/
theorem Int.even_of_even_mul_self {n : ℤ} (h_n_mul_n : Even (n * n)) : Even n := by
  -- The integer n is either even or odd.
  obtain he | ho := Int.even_or_odd n
  -- If n is even, we are done.
  · exact he
  -- If n is odd, then n * n is odd, hence not even. This contradicts the hypothesis.
  · have h_odd : Odd (n * n) := Odd.mul ho ho
    have h_not_even : ¬ Even (n * n) := Odd.not_even h_odd
    contradiction

/-- If `n` is odd, then `n * n + 1` is even. -/
theorem Int.odd_mul_self_add_one {n : ℤ} (hn : Odd n) : Even (n * n + 1) := by
  -- Since n is odd, so is n * n.
  have hn_mul_n : Odd (n * n) := Odd.mul hn hn
  -- Since 1 = 2 * 0 + 1, the integer 1 is odd.
  have h_one_is_odd : Odd 1 := by
    use 0
    omega
  -- The sum of two odd integers is even.
  have hn_mul_n_add_one : Even (n * n + 1) := Odd.add_odd hn_mul_n h_one_is_odd
  exact hn_mul_n_add_one

/-- The equation `2 * (q * q) = p * p` has no integer solution in lowest terms. -/
theorem sqrt_two_aux : ¬ ∃ (p q : ℤ),
  (¬ ∃ k m n : ℤ, k > 1 ∧ p = k * m ∧ q = k * n) ∧
  (2 * (q * q) = p * p) := by
  -- Suppose, for contradiction, that there is a solution (p, q) in lowest terms.
  intro h
  obtain ⟨p, q, h_lowest_terms, hpq⟩ := h
  -- Then p * p is even, so p is even.
  have hp_mul_p : Even (p * p) := by
    use (q * q)
    symm
    exact hpq
  have hp : Even p := Int.even_of_even_mul_self hp_mul_p
  -- Write p = 2 * r. Substituting, we get q * q = 2 * (r * r).
  obtain ⟨r, hr⟩ := hp
  rw [hr] at hpq
  replace hpq : q * q = 2 * (r * r) := by linarith
  -- Hence q * q is even, so q is even. Write q = 2 * s.
  have hq_mul_q : Even (q * q) := by
    use (r * r)
  have hq : Even q := Int.even_of_even_mul_self hq_mul_q
  obtain ⟨s, hs⟩ := hq
  -- So 2 divides both p and q, contradicting the assumption of lowest terms.
  contrapose h_lowest_terms
  use 2, r, s
  exact ⟨by norm_num, hr, hs⟩

end Steve
