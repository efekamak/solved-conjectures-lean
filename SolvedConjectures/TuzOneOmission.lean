import Mathlib

namespace SolvedConjectures.TuzOneOmission

/-- Tengely–Ulas–Zygadło, solutions of the Erdős–Graham equation that omit one index.

Source: Cinna Davis, solved-conjectures, `results/tengely-ulas-zygadlo/PROOF.md`, Section 1
(commit ed71428). No Lean proof there.

The Erdős–Graham equation asks for n / 2^n = a₁ / 2^a₁ + ⋯ + a_k / 2^a_k with k ≥ 2 and positive
integers a₁ < ⋯ < a_k. Take the k indices that run from n + 1 to n + k + 1 and leave out exactly one
of them, n + k + 1 − j with 1 ≤ j ≤ k (the last index n + k + 1 always stays). Such a solution
exists for some positive integer n exactly when

* j = 3 and k ≡ 3 (mod 6), or
* j = 2^h − 2 for some h ≥ 2, and k ≡ h − 2 (mod 2j).

In the source, `m = k + 1` and the omitted index is written n + m − j. -/
lemma sum_eq_iff (n k j : ℕ) (hjk : j ≤ k) :
    ((n : ℚ) / 2 ^ n =
        ∑ s ∈ (Finset.Icc (n + 1) (n + k + 1)).erase (n + k + 1 - j), (s : ℚ) / 2 ^ s) ↔
      2 ^ (k + 2) = n + k + 3 + (n + k + 1 - j) * 2 ^ j := by
  have hsum : ∀ k : ℕ, ∑ s ∈ Finset.Icc (n+1) (n+k+1), (s:ℚ)/2^s
      = ((n:ℚ)+2)/2^n - ((n:ℚ)+k+3)/2^(n+k+1) := by
    intro k
    induction k with
    | zero =>
      rw [show n + 0 + 1 = n + 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
      push_cast
      field_simp
      ring
    | succ k ih =>
      rw [show n + (k+1) + 1 = (n+k+1)+1 by ring, Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      field_simp
      ring
  obtain ⟨m, hm⟩ : ∃ m, m = n + k + 1 - j := ⟨_, rfl⟩
  rw [← hm]
  have hmj : m + j = n + k + 1 := by omega
  have hmem : m ∈ Finset.Icc (n+1) (n+k+1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  rw [Finset.sum_erase_eq_sub hmem, hsum k]
  have h3 : (2:ℚ)^(n+k+1) = 2^m * 2^j := by rw [← pow_add, hmj]
  have hQ : (2:ℚ)^n * 2^(k+2) = 2 * (2^m * 2^j) := by
    have h : (2:ℚ)^(n+(k+2)) = 2^(1+(m+j)) := by
      congr 1; omega
    rw [pow_add (2:ℚ) n (k+2), pow_add (2:ℚ) 1 (m+j), pow_add (2:ℚ) m j] at h
    simpa using h
  have hP : (2:ℚ)^n ≠ 0 := by positivity
  have hx : (2:ℚ)^m ≠ 0 := by positivity
  have hy : (2:ℚ)^j ≠ 0 := by positivity
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  rw [h3]
  generalize (2:ℚ)^n = P at hP hQ ⊢
  generalize (2:ℚ)^m = x at hx hQ ⊢
  generalize (2:ℚ)^j = y at hy hQ ⊢
  generalize (2:ℚ)^(k+2) = Q at hQ ⊢
  have key : (n:ℚ)/P - (((n:ℚ)+2)/P - ((n:ℚ)+k+3)/(x*y) - m/x)
      = (P*((n:ℚ)+k+3+m*y) - 2*(x*y))/(P*x*y) := by
    field_simp
    ring
  rw [← sub_eq_zero, key, div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · have h' : P * Q = P * ((n:ℚ)+k+3+m*y) := by linarith
      exact mul_left_cancel₀ hP h'
    · exfalso
      simp [hP, hx, hy] at h
  · intro h
    left
    have h' : P * Q = P * ((n:ℚ)+k+3+m*y) := by rw [h]
    linarith

lemma exists_n_iff_dvd (k j : ℕ) (hk : 2 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k) :
    (∃ n : ℕ, 0 < n ∧ 2 ^ (k + 2) = n + k + 3 + (n + k + 1 - j) * 2 ^ j) ↔
      (2 ^ j + 1) ∣ 2 ^ (k + 2) - (j + 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have key : (2 ^ j + 1) * (d + 2) + (j + 2) ≤ 2 ^ (j + d + 2) := by
    have h1 : j < 2 ^ j := Nat.lt_two_pow_self
    have h2 : d < 2 ^ d := Nat.lt_two_pow_self
    have h3 : 2 ^ (j + d + 2) = 4 * (2 ^ j * 2 ^ d) := by
      rw [pow_add, pow_add]; ring
    rw [h3]
    have h4 : 2 ^ j * (d + 1) ≤ 2 ^ j * 2 ^ d := Nat.mul_le_mul_left _ h2
    have h5 : (j + 1) * (3 * d + 2) ≤ 2 ^ j * (3 * d + 2) := Nat.mul_le_mul_right _ h1
    nlinarith [h4, h5, Nat.zero_le (j * d)]
  constructor
  · rintro ⟨n, hn, h⟩
    have e : n + (j + d) + 1 - j = n + d + 1 := by omega
    rw [e] at h
    refine ⟨n + d + 1, ?_⟩
    have : (2 ^ j + 1) * (n + d + 1) = (n + d + 1) * 2 ^ j + (n + d + 1) := by ring
    omega
  · rintro ⟨m, hm⟩
    have hm2 : (2 ^ j + 1) * m = m * 2 ^ j + m := by ring
    have hge : d + 2 ≤ m := by
      by_contra hlt
      have h1 : m + 1 ≤ d + 2 := by omega
      have h2 := Nat.mul_le_mul_left (2 ^ j + 1) h1
      have expand : (2 ^ j + 1) * (m + 1) = (2 ^ j + 1) * m + (2 ^ j + 1) := by ring
      have pos : 0 < 2 ^ j := by positivity
      omega
    refine ⟨m - (d + 1), by omega, ?_⟩
    have e : m - (d + 1) + (j + d) + 1 - j = m := by omega
    rw [e]
    omega

lemma dvd_iff_modEq (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    (2 ^ j + 1) ∣ 2 ^ (k + 2) - (j + 2) ↔
      2 ^ ((k + 2) % (2 * j)) ≡ j + 2 [MOD 2 ^ j + 1] := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ j = c + 1 :=
    ⟨2 ^ j - 1, by have := Nat.one_le_two_pow (n := j); omega⟩
  have h1 : 2 ^ (2 * j) ≡ 1 [MOD 2 ^ j + 1] := by
    have e : 2 ^ (2 * j) = (2 ^ j + 1) * c + 1 := by
      rw [two_mul, pow_add, hc]; ring
    rw [e]
    have h0 : (2 ^ j + 1) * c ≡ 0 [MOD 2 ^ j + 1] :=
      Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)
    simpa using h0.add_right 1
  have h2 : 2 ^ (k + 2) ≡ 2 ^ ((k + 2) % (2 * j)) [MOD 2 ^ j + 1] := by
    have := (h1.pow ((k + 2) / (2 * j))).mul_right (2 ^ ((k + 2) % (2 * j)))
    rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this
    exact this
  have hlt : k + 2 < 2 ^ (k + 2) := by
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.lt_two_pow _
      | exact Nat.lt_two_pow_self _
  have hle : j + 2 ≤ 2 ^ (k + 2) := by omega
  rw [← Nat.modEq_iff_dvd' hle]
  constructor
  · intro h
    exact h2.symm.trans h.symm
  · intro h
    exact h.symm.trans h2.symm

lemma pow_modEq_iff (j r : ℕ) (hj : 1 ≤ j) (hr : r < 2 * j) :
    2 ^ r ≡ j + 2 [MOD 2 ^ j + 1] ↔
      ((j = 3 ∧ r = 5) ∨ ∃ h : ℕ, 2 ≤ h ∧ j = 2 ^ h - 2 ∧ r = h) := by
  have key : ∀ n : ℕ, 2 ≤ n → n + 2 < 2 ^ n + 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have key2 : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have key3 : ∀ n : ℕ, 4 ≤ n → 2 * (n + 1) < 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  constructor
  · intro h
    by_cases hrj : r < j
    · have hj2 : 2 ≤ j := by
        by_contra hc
        have : j = 1 := by omega
        subst this
        have : r = 0 := by omega
        subst this
        exact absurd h (by decide)
      have hlt : j + 2 < 2 ^ j + 1 := key j hj2
      have hpr : 2 ^ r < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) hrj
      unfold Nat.ModEq at h
      have e1 : 2 ^ r % (2 ^ j + 1) = 2 ^ r := Nat.mod_eq_of_lt (by omega)
      have e2 : (j + 2) % (2 ^ j + 1) = j + 2 := Nat.mod_eq_of_lt hlt
      rw [e1, e2] at h
      have h2 : 2 ≤ r := by
        by_contra hc
        have h' : r ≤ 1 := by omega
        have : 2 ^ r ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h'
        omega
      right
      exact ⟨r, h2, by omega, rfl⟩
    · push_neg at hrj
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrj
      have hs : s < j := by omega
      have h1 : 2 ^ (j + s) + 2 ^ s ≡ 0 [MOD 2 ^ j + 1] := by
        apply (Nat.modEq_zero_iff_dvd).2
        exact ⟨2 ^ s, by rw [pow_add]; ring⟩
      have h2 : 2 ^ (j + s) + 2 ^ s ≡ j + 2 + 2 ^ s [MOD 2 ^ j + 1] := h.add_right _
      have h3 : (2 ^ j + 1) ∣ j + 2 + 2 ^ s := (Nat.modEq_zero_iff_dvd).1 (h2.symm.trans h1)
      obtain ⟨c, hc⟩ := h3
      have hle : 2 * 2 ^ s ≤ 2 ^ j := by
        calc 2 * 2 ^ s = 2 ^ (s + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hs
      have hjle := key2 j
      have hc1 : c = 1 := by
        rcases Nat.lt_or_ge c 2 with hc2 | hc2
        · interval_cases c
          · omega
          · rfl
        · exfalso
          have : (2 ^ j + 1) * 2 ≤ (2 ^ j + 1) * c := Nat.mul_le_mul_left _ hc2
          omega
      subst hc1
      have hj3 : j ≤ 3 := by
        by_contra hcon
        have := key3 j (by omega)
        omega
      interval_cases j <;> interval_cases s <;>
        first
        | (exfalso; omega)
        | (right; exact ⟨2, by decide, by decide, by decide⟩)
        | (left; exact ⟨by decide, by decide⟩)
  · rintro (⟨hj3, hr5⟩ | ⟨h, hh, hjh, hrh⟩)
    · subst hj3; subst hr5
      unfold Nat.ModEq
      norm_num
    · have h4 : 4 ≤ 2 ^ h := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
      have hj2 : j + 2 = 2 ^ h := by omega
      rw [hj2, hrh]

lemma reindex (k j : ℕ) (hj : 1 ≤ j) :
    ((j = 3 ∧ (k + 2) % (2 * j) = 5) ∨
        ∃ h : ℕ, 2 ≤ h ∧ j = 2 ^ h - 2 ∧ (k + 2) % (2 * j) = h) ↔
      ((j = 3 ∧ k % 6 = 3) ∨ ∃ h : ℕ, 2 ≤ h ∧ j = 2 ^ h - 2 ∧ k % (2 * j) = h - 2) := by
  have key : ∀ k m h : ℕ, 2 ≤ h → h < m → ((k + 2) % m = h ↔ k % m = h - 2) := by
    intro k m h h2 hm
    have hm0 : 0 < m := by omega
    have hr := Nat.mod_lt k hm0
    have e : (k + 2) % m = (k % m + 2) % m := (Nat.mod_add_mod k m 2).symm
    by_cases hc : k % m + 2 < m
    · rw [e, Nat.mod_eq_of_lt hc]
      omega
    · have : (k % m + 2) % m = k % m + 2 - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [e, this]
      omega
  have hpow : ∀ h : ℕ, 2 ≤ h → 2 * h ≤ 2 ^ h := by
    intro h hh
    induction h, hh using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      omega
  constructor
  · rintro (⟨rfl, h⟩ | ⟨h, h2, hj', hk⟩)
    · left
      exact ⟨rfl, by omega⟩
    · right
      refine ⟨h, h2, hj', ?_⟩
      have := hpow h h2
      exact (key k (2 * j) h h2 (by omega)).1 hk
  · rintro (⟨rfl, h⟩ | ⟨h, h2, hj', hk⟩)
    · left
      exact ⟨rfl, by omega⟩
    · right
      refine ⟨h, h2, hj', ?_⟩
      have := hpow h h2
      exact (key k (2 * j) h h2 (by omega)).2 hk

theorem tuz_one_omission (k j : ℕ) (hk : 2 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k) :
    (∃ n : ℕ, 0 < n ∧
      (n : ℚ) / 2 ^ n =
        ∑ s ∈ (Finset.Icc (n + 1) (n + k + 1)).erase (n + k + 1 - j), (s : ℚ) / 2 ^ s) ↔
    ((j = 3 ∧ k % 6 = 3) ∨ ∃ h : ℕ, 2 ≤ h ∧ j = 2 ^ h - 2 ∧ k % (2 * j) = h - 2) := by
  have key :
      (∃ n : ℕ, 0 < n ∧
        (n : ℚ) / 2 ^ n =
          ∑ s ∈ (Finset.Icc (n + 1) (n + k + 1)).erase (n + k + 1 - j), (s : ℚ) / 2 ^ s) ↔
      ∃ n : ℕ, 0 < n ∧ 2 ^ (k + 2) = n + k + 3 + (n + k + 1 - j) * 2 ^ j :=
    exists_congr fun n => and_congr_right fun _ => sum_eq_iff n k j hjk
  have hr : (k + 2) % (2 * j) < 2 * j := Nat.mod_lt _ (by omega)
  rw [key, exists_n_iff_dvd k j hk hj hjk, dvd_iff_modEq k j hj hjk,
    pow_modEq_iff j ((k + 2) % (2 * j)) hj hr, reindex k j hj]

end SolvedConjectures.TuzOneOmission
