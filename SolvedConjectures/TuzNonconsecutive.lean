import Mathlib

namespace SolvedConjectures.TuzNonconsecutive

/-- Tengely–Ulas–Zygadło, the sharp bound for nonconsecutive solutions of the Erdős–Graham
equation.

Source: Cinna Davis, solved-conjectures, `results/tengely-ulas-zygadlo/PROOF.md`, Section 3
(commit ed71428). No Lean proof there. The source proves k ≥ 8 in writing and takes 4 ≤ k ≤ 7 from
the complete lists in Tengely–Ulas–Zygadło's Theorem 2.5.

The equation is n / 2^n = Σ_{a ∈ A} a / 2^a, where n is a positive integer and A is a set of
k positive integers. A solution is consecutive when A = {n + 1, …, n + k}. For k ≥ 4 every
nonconsecutive solution has largest index M ≤ B_k = (2^(k+2) + 6) / 5, written here as
5M ≤ 2^(k+2) + 6. Equality holds exactly when 4 ∣ k and A consists of n + 1, …, n + k + 1 without
n + k − 1; and for every k divisible by 4 such a solution exists. -/
lemma mem_gt (k n : ℕ) (A : Finset ℕ) (hk : 4 ≤ k) (hn : 0 < n) (hcard : A.card = k)
    (hpos : ∀ a ∈ A, 0 < a)
    (heq : (n : ℚ) / 2 ^ n = ∑ a ∈ A, (a : ℚ) / 2 ^ a) :
    ∀ a ∈ A, n < a := by
  intro a ha
  by_contra h
  push_neg at h
  have key : ∀ m, a ≤ m → (m:ℚ)/2^m ≤ (a:ℚ)/2^a := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have h1 : 1 ≤ m := le_trans (hpos a ha) hm
      have h2 : (1:ℚ) ≤ m := by exact_mod_cast h1
      refine le_trans ?_ ih
      rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have : (0:ℚ) < 2^m := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h2 this.le]
  have h1 := key n h
  have : (a:ℚ)/2^a < ∑ b ∈ A, (b:ℚ)/2^b := by
    obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a
    apply Finset.single_lt_sum hne ha hb
    · have : (0:ℚ) < b := by exact_mod_cast hpos b hb
      exact div_pos this (by positivity)
    · intro c _ _
      positivity
  linarith

lemma card_missing (k n M : ℕ) (A : Finset ℕ) (hnM : n ≤ M)
    (hsub : A ⊆ Finset.Icc (n + 1) M) (hcard : A.card = k) :
    n + k + (Finset.Icc (n + 1) M \ A).card = M := by
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  have h2 : (Finset.Icc (n + 1) M).card = M + 1 - (n + 1) := Nat.card_Icc _ _
  omega

lemma missing_identity (n M : ℕ) (A : Finset ℕ) (hsub : A ⊆ Finset.Icc (n + 1) M)
    (hM : M ∈ A) (heq : (n : ℚ) / 2 ^ n = ∑ a ∈ A, (a : ℚ) / 2 ^ a) :
    M * (1 + ∑ j ∈ Finset.Icc (n + 1) M \ A, 2 ^ (M - j)) + 2
      = 2 ^ (M - n + 1) + ∑ j ∈ Finset.Icc (n + 1) M \ A, (M - j) * 2 ^ (M - j) := by
  have hnM : n ≤ M := by
    have := Finset.mem_Icc.mp (hsub hM)
    omega
  have tele : ∀ m, n ≤ m → ∑ j ∈ Finset.Icc (n + 1) m, (j : ℚ) / 2 ^ j
      = ((n : ℚ) + 2) / 2 ^ n - ((m : ℚ) + 2) / 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [Finset.Icc_eq_empty (by omega)]; simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
      push_cast
      field_simp
      ring
  have hS : ∑ j ∈ Finset.Icc (n + 1) M \ A, (j : ℚ) / 2 ^ j
      = 2 / 2 ^ n - ((M : ℚ) + 2) / 2 ^ M := by
    have h := Finset.sum_sdiff (f := fun j : ℕ => (j : ℚ) / 2 ^ j) hsub
    rw [tele M hnM, ← heq] at h
    have e : ((n : ℚ) + 2) / 2 ^ n = n / 2 ^ n + 2 / 2 ^ n := by ring
    linarith
  have hle : ∀ j ∈ Finset.Icc (n + 1) M \ A, j ≤ M := by
    intro j hj
    exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).2
  generalize Finset.Icc (n + 1) M \ A = S at *
  have h1 : ∑ j ∈ S, (j : ℚ) * 2 ^ (M - j) = 2 ^ M * ∑ j ∈ S, (j : ℚ) / 2 ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_sub₀ _ two_ne_zero (hle j hj)]
    ring
  have h2 : ∑ j ∈ S, ((M : ℚ) - j) * 2 ^ (M - j)
      = M * ∑ j ∈ S, (2 : ℚ) ^ (M - j) - ∑ j ∈ S, (j : ℚ) * 2 ^ (M - j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h3 : (2 : ℚ) ^ (M - n + 1) = 2 ^ M * (2 / 2 ^ n) := by
    rw [pow_succ, pow_sub₀ _ two_ne_zero hnM]
    ring
  have key : (M : ℚ) * (1 + ∑ j ∈ S, (2 : ℚ) ^ (M - j)) + 2
      = 2 ^ (M - n + 1) + ∑ j ∈ S, ((M : ℚ) - j) * 2 ^ (M - j) := by
    rw [h2, h1, hS, h3, mul_sub (2 ^ M : ℚ), mul_div_cancel₀ _ (by positivity)]
    ring
  have h4 : ∑ j ∈ S, ((M - j : ℕ) : ℚ) * 2 ^ (M - j)
      = ∑ j ∈ S, ((M : ℚ) - j) * 2 ^ (M - j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.cast_sub (hle j hj)]
  rw [← h4] at key
  exact_mod_cast key
lemma tuz_gap_form (n M : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1))
    (hid : M * (1 + ∑ j ∈ J, 2 ^ (M - j)) + 2
      = 2 ^ (M - n + 1) + ∑ j ∈ J, (M - j) * 2 ^ (M - j)) :
    ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1) := by
  have key : ∀ j ∈ J, M * 2 ^ (M - j) = j * 2 ^ (M - j) + (M - j) * 2 ^ (M - j) := by
    intro j hj
    have := Finset.mem_Icc.mp (hJ hj)
    rw [← add_mul]
    congr 1
    omega
  have hsum : M * ∑ j ∈ J, 2 ^ (M - j)
      = ∑ j ∈ J, j * 2 ^ (M - j) + ∑ j ∈ J, (M - j) * 2 ^ (M - j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl key
  rw [mul_add, mul_one, hsum] at hid
  omega

/-- Weighted sum of a full interval: `∑_{u < a < M} a 2^(M-a) + 2M + 2 = (u+2) 2^(M-u)`.
Induction on `M` starting at `M = u + 1` (empty sum, `2(u+1) + 2 = (u+2) * 2`): passing from `M`
to `M + 1` doubles every term and adds the term `a = M`, i.e. `M * 2`. -/
lemma tuz_interval_weight (u M : ℕ) (h : u < M) :
    ∑ a ∈ Finset.Ioo u M, a * 2 ^ (M - a) + 2 * M + 2 = (u + 2) * 2 ^ (M - u) := by
  induction M, h using Nat.le_induction with
  | base =>
    have he : Finset.Ioo u (u + 1) = ∅ := by
      ext x
      constructor
      · intro hx
        have := Finset.mem_Ioo.mp hx
        omega
      · intro hx
        simp at hx
    rw [he, Finset.sum_empty]
    have e : u + 1 - u = 1 := by omega
    rw [e]
    simp only [pow_one, Nat.succ_eq_add_one]
    omega
  | succ M hM ih =>
    have hsplit : Finset.Ioo u (M + 1) = insert M (Finset.Ioo u M) := by
      ext x
      simp only [Finset.mem_Ioo, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h2 : ∑ a ∈ Finset.Ioo u M, a * 2 ^ (M + 1 - a)
        = 2 * ∑ a ∈ Finset.Ioo u M, a * 2 ^ (M - a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have := Finset.mem_Ioo.mp ha
      have e : M + 1 - a = (M - a) + 1 := by omega
      rw [e, pow_succ]
      ring
    have e1 : M + 1 - M = 1 := by omega
    have e2 : M + 1 - u = (M - u) + 1 := by omega
    rw [h2, e1, e2, pow_one, pow_succ]
    nlinarith [ih]

/-- Split a weighted sum over `J` at `u`. Use `Finset.sum_filter_add_sum_filter_not`; for `j ≤ u`
write `2 ^ (M - j) = 2 ^ (u - j) * 2 ^ (M - u)` (as `M - j = (u - j) + (M - u)`) and pull the
common factor out with `Finset.sum_mul`. -/
lemma tuz_sum_split (J : Finset ℕ) (M u : ℕ) (hu : u ≤ M) (hJM : ∀ j ∈ J, j ≤ M) :
    ∑ j ∈ J, j * 2 ^ (M - j)
      = (∑ j ∈ J.filter (· ≤ u), j * 2 ^ (u - j)) * 2 ^ (M - u)
        + ∑ j ∈ J.filter (fun j => u < j), j * 2 ^ (M - j) := by
  rw [← Finset.sum_filter_add_sum_filter_not J (· ≤ u)]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have := (Finset.mem_filter.mp hj).2
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  · apply Finset.sum_congr
    · ext j
      simp only [Finset.mem_filter, not_le]
    · intro j _
      rfl

/-- The omitted indices above `u` lie in `Finset.Ioo u M` (because `J ⊆ [n+1, M-1]`), so their
weighted sum is at most that of the whole interval; conclude with `tuz_interval_weight`. -/
lemma tuz_tail_le (n M u : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1)) (hu : u < M) :
    ∑ j ∈ J.filter (fun j => u < j), j * 2 ^ (M - j) + 2 * M + 2 ≤ (u + 2) * 2 ^ (M - u) := by
  have hsub : J.filter (fun j => u < j) ⊆ Finset.Ioo u M := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    have := Finset.mem_Icc.mp (hJ hj1)
    exact Finset.mem_Ioo.mpr ⟨hj2, by omega⟩
  have h1 := Finset.sum_le_sum_of_subset (f := fun a => a * 2 ^ (M - a)) hsub
  have h2 := tuz_interval_weight u M hu
  try simp only at h1
  omega

/-- By `tuz_sum_split` at `u` and the equation `hG`,
`P u * 2^(M-u) + (T + M + 2) = 2^(M-n+1)` where `T` is the sum over `J` above `u`. Both
`P u * 2^(M-u)` and `2^(M-n+1)` are multiples of `2^(M-u)` (since `M - u ≤ M - n + 1`), hence so is
`T + M + 2` (`Nat.dvd_sub'` or `(Nat.dvd_add_right _).mp`). -/
lemma tuz_tail_dvd (n M u : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1))
    (hnu : n ≤ u) (huM : u < M)
    (hG : ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1)) :
    2 ^ (M - u) ∣ ∑ j ∈ J.filter (fun j => u < j), j * 2 ^ (M - j) + M + 2 := by
  have hJM : ∀ j ∈ J, j ≤ M := fun j hj => by
    have := Finset.mem_Icc.mp (hJ hj)
    omega
  have hsplit := tuz_sum_split J M u huM.le hJM
  rw [hsplit] at hG
  have h1 : 2 ^ (M - u) ∣ 2 ^ (M - n + 1) := pow_dvd_pow 2 (by omega)
  have h2 : 2 ^ (M - u) ∣ (∑ j ∈ J.filter (· ≤ u), j * 2 ^ (u - j)) * 2 ^ (M - u) :=
    dvd_mul_left _ _
  rw [← hG, add_assoc, add_assoc] at h1
  have h3 := (Nat.dvd_add_right h2).mp h1
  rwa [← add_assoc] at h3

/-- `s u ≤ u + 1` for `n ≤ u < M`. Write `T + M + 2 = q * 2^(M-u)` (`tuz_tail_dvd`). By
`tuz_tail_le`, `q * 2^(M-u) ≤ (u+2) 2^(M-u) - M < (u+2) 2^(M-u)`, so `q ≤ u + 1`. By `tuz_sum_split`
and `hG`, `(P u + q) * 2^(M-u) = 2^(M-n+1) = 2^(u-n+1) * 2^(M-u)`, so `P u + q = 2^(u-n+1)`. -/
lemma tuz_tail_bound (n M u : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1))
    (hnu : n ≤ u) (huM : u < M)
    (hG : ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1)) :
    2 ^ (u - n + 1) ≤ ∑ j ∈ J.filter (· ≤ u), j * 2 ^ (u - j) + u + 1 := by
  have hJM : ∀ j ∈ J, j ≤ M := fun j hj => by
    have := Finset.mem_Icc.mp (hJ hj)
    omega
  have hsplit := tuz_sum_split J M u huM.le hJM
  have hle := tuz_tail_le n M u J hJ huM
  obtain ⟨q, hq⟩ := tuz_tail_dvd n M u J hJ hnu huM hG
  have hpos : 0 < 2 ^ (M - u) := by positivity
  have hq1 : q ≤ u + 1 := by
    by_contra hcon
    push_neg at hcon
    have h1 : (u + 2) * 2 ^ (M - u) ≤ q * 2 ^ (M - u) := Nat.mul_le_mul_right _ hcon
    nlinarith
  have hpow : 2 ^ (M - n + 1) = 2 ^ (u - n + 1) * 2 ^ (M - u) := by
    rw [← pow_add]
    congr 1
    omega
  have key : (∑ j ∈ J.filter (· ≤ u), j * 2 ^ (u - j) + q) * 2 ^ (M - u)
      = 2 ^ (u - n + 1) * 2 ^ (M - u) := by
    rw [← hpow, ← hG, hsplit]
    nlinarith
  have key2 := Nat.eq_of_mul_eq_mul_right hpos key
  omega

/-- Recursion for `P`. `J.filter (· ≤ t + 1)` is `J.filter (· ≤ t)` plus possibly `t + 1`; every
old term gets one more factor `2` (`t + 1 - j = (t - j) + 1` for `j ≤ t`), and the new index
contributes `(t + 1) * 2 ^ 0`. Holds for every finite set `J`. -/
lemma tuz_P_succ (J : Finset ℕ) (t : ℕ) :
    ∑ j ∈ J.filter (· ≤ t + 1), j * 2 ^ (t + 1 - j)
      = 2 * ∑ j ∈ J.filter (· ≤ t), j * 2 ^ (t - j) + (if t + 1 ∈ J then t + 1 else 0) := by
  have hsplit : J.filter (· ≤ t + 1)
      = (J.filter (· ≤ t)) ∪ (J.filter (· = t + 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    by_cases hx : x ∈ J <;> simp [hx] <;> omega
  have hdisj : Disjoint (J.filter (· ≤ t)) (J.filter (· = t + 1)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have := (Finset.mem_filter.mp hj).2
    have e : t + 1 - j = (t - j) + 1 := by omega
    rw [e, pow_succ]
    ring
  · by_cases h : t + 1 ∈ J
    · have : J.filter (· = t + 1) = {t + 1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun hx => hx.2
        · intro hx
          rw [hx]
          exact ⟨h, rfl⟩
      rw [this, Finset.sum_singleton, if_pos h]
      simp
    · have : J.filter (· = t + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hx2
        rw [hx2] at hx
        exact h hx
      rw [this, Finset.sum_empty, if_neg h]

/-- Counting version of `tuz_P_succ`: `J.filter (· ≤ t + 1)` is `J.filter (· ≤ t)` together with
`t + 1` when `t + 1 ∈ J`. -/
lemma tuz_card_succ (J : Finset ℕ) (t : ℕ) :
    (J.filter (· ≤ t + 1)).card = (J.filter (· ≤ t)).card + (if t + 1 ∈ J then 1 else 0) := by
  have hsplit : J.filter (· ≤ t + 1)
      = (J.filter (· ≤ t)) ∪ (J.filter (· = t + 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    by_cases hx : x ∈ J <;> simp [hx] <;> omega
  have hdisj : Disjoint (J.filter (· ≤ t)) (J.filter (· = t + 1)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  by_cases h : t + 1 ∈ J
  · have : J.filter (· = t + 1) = {t + 1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun hx => hx.2
      · intro hx
        rw [hx]
        exact ⟨h, rfl⟩
    rw [this, Finset.card_singleton, if_pos h]
  · have : J.filter (· = t + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hx2
      rw [hx2] at hx
      exact h hx
    rw [this, Finset.card_empty, if_neg h]

/-- Every element of `J` exceeds `n`. -/
lemma tuz_filter_base (n M : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1)) :
    J.filter (· ≤ n) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro x hx
  have := Finset.mem_Icc.mp (hJ hx)
  omega

/-- `J.filter (· ≤ t) ⊆ Finset.Icc (n + 1) t`, whose card is `t - n`. -/
lemma tuz_card_filter_le (n M t : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1)) :
    (J.filter (· ≤ t)).card ≤ t - n := by
  have hsub : J.filter (· ≤ t) ⊆ Finset.Icc (n + 1) t := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    have := Finset.mem_Icc.mp (hJ hj1)
    exact Finset.mem_Icc.mpr ⟨this.1, hj2⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  omega

/-- Doubling bound `s t ≤ 2 ^ (c t + 1)`, i.e. `2^(t-n+1) ≤ P t + 2^(c t + 1)` for `n ≤ t < M`.
Induction on `t` (`Nat.le_induction`). Base `t = n`: `P n = 0` and `c n = 0` (`tuz_filter_base`).
Step `t → t + 1` (with `t + 1 < M`), using `tuz_P_succ`, `tuz_card_succ`, and
`tuz_card_filter_le` for the subtractions: if `t + 1 ∉ J`, then `P` doubles and `c` grows by one,
so the bound doubles; if `t + 1 ∈ J`, then `P (t+1) = 2 P t + (t+1)` and `c` is unchanged; add
the induction hypothesis `2^(t-n+1) ≤ P t + 2^(c t + 1)` to `tuz_tail_bound` at `u = t`,
`2^(t-n+1) ≤ P t + t + 1`. -/
lemma tuz_doubling (n M : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1))
    (hG : ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1)) :
    ∀ t, n ≤ t → t < M →
      2 ^ (t - n + 1) ≤ ∑ j ∈ J.filter (· ≤ t), j * 2 ^ (t - j)
        + 2 ^ (t - n - (J.filter (· ≤ t)).card + 1) := by
  intro t hnt
  induction t, hnt using Nat.le_induction with
  | base =>
    intro _
    rw [tuz_filter_base n M J hJ]
    simp
  | succ t hnt ih =>
    intro htM
    have ih' := ih (by omega)
    have hP := tuz_P_succ J t
    have hc := tuz_card_succ J t
    have hcle := tuz_card_filter_le n M t J hJ
    have htail := tuz_tail_bound n M t J hJ hnt (by omega) hG
    rw [hP, hc]
    have e1 : t + 1 - n + 1 = (t - n + 1) + 1 := by omega
    rw [e1]
    have e3 : 2 ^ (t - n + 1 + 1) = 2 * 2 ^ (t - n + 1) := pow_succ' 2 _
    rw [e3]
    by_cases hmem : t + 1 ∈ J
    · simp only [hmem, if_true]
      have e2 : t + 1 - n - ((J.filter (· ≤ t)).card + 1) + 1
          = t - n - (J.filter (· ≤ t)).card + 1 := by omega
      rw [e2]
      linarith
    · simp only [hmem, if_false, add_zero]
      have e2 : t + 1 - n - (J.filter (· ≤ t)).card + 1
          = (t - n - (J.filter (· ≤ t)).card + 1) + 1 := by omega
      rw [e2]
      have e4 : 2 ^ (t - n - (J.filter (· ≤ t)).card + 1 + 1)
          = 2 * 2 ^ (t - n - (J.filter (· ≤ t)).card + 1) := pow_succ' 2 _
      rw [e4]
      linarith

/-- With `L = max J`, all of `J` lies at or below `L`, so `J.filter (fun j => L < j) = ∅`, and
`tuz_sum_split` at `u = L` turns `hG` into this identity. -/
lemma tuz_last_identity (n M L : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1))
    (hG : ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1))
    (hL : L ∈ J) (hmax : ∀ j ∈ J, j ≤ L) :
    (∑ j ∈ J.filter (· ≤ L), j * 2 ^ (L - j)) * 2 ^ (M - L) + M + 2 = 2 ^ (M - n + 1) := by
  have hJM : ∀ j ∈ J, j ≤ M := fun j hj => by
    have := Finset.mem_Icc.mp (hJ hj)
    omega
  have hLM : L ≤ M := hJM L hL
  have hsplit := tuz_sum_split J M L hLM hJM
  have hempty : J.filter (fun j => L < j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    have := hmax x hx
    omega
  rw [hempty, Finset.sum_empty, add_zero] at hsplit
  rw [← hsplit]
  exact hG

/-- Counting with `L = max J`: `J.filter (· ≤ L - 1) = J.erase L` has `J.card - 1` elements, and
`n + 1 ≤ L ≤ M - 1`; so `c (L - 1) = L - n - J.card = k - (M - L)` by `hcardJ`. -/
lemma tuz_last_card (n M k L : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1))
    (hcardJ : n + k + J.card = M) (hL : L ∈ J) (hmax : ∀ j ∈ J, j ≤ L) :
    (L - 1) - n - (J.filter (· ≤ L - 1)).card + (M - L) = k ∧
      (J.filter (· ≤ L - 1)).card ≤ (L - 1) - n := by
  have hLr := Finset.mem_Icc.mp (hJ hL)
  have heq : J.filter (· ≤ L - 1) = J.erase L := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hx, hx2⟩
      exact ⟨by omega, hx⟩
    · rintro ⟨hx1, hx⟩
      have := hmax x hx
      exact ⟨hx, by omega⟩
  have hc := Finset.card_erase_of_mem hL
  have hcle := tuz_card_filter_le n M (L - 1) J hJ
  rw [heq] at hcle ⊢
  have hpos : 0 < J.card := Finset.card_pos.mpr ⟨L, hL⟩
  constructor
  · omega
  · exact hcle

/-- Key inequality at `L = max J`. Put `X = P (L - 1)`, `p = M - L`, `c = c (L - 1)`, so
`c + p = k` (`tuz_last_card`). By `tuz_P_succ` at `t = L - 1`, `P L = 2 X + L`; by
`tuz_last_identity`, `(2X + L) 2^p + M + 2 = 2^(M-n+1)`; by `tuz_doubling` at `t = L - 1`,
`2^(L-n) ≤ X + 2^(c+1)`. Multiply the last one by `2^(p+1)`:
`2^(M-n+1) ≤ 2 X 2^p + 2^(k+2)`. Compare: `L 2^p + M + 2 ≤ 2^(k+2)`. -/
lemma tuz_last_bound (n M k L : ℕ) (J : Finset ℕ) (hn : 0 < n)
    (hJ : J ⊆ Finset.Icc (n + 1) (M - 1)) (hcardJ : n + k + J.card = M)
    (hG : ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1))
    (hL : L ∈ J) (hmax : ∀ j ∈ J, j ≤ L) :
    L * 2 ^ (M - L) + M + 2 ≤ 2 ^ (k + 2) := by
  have hLr := Finset.mem_Icc.mp (hJ hL)
  have hid := tuz_last_identity n M L J hJ hG hL hmax
  obtain ⟨hcard, hcle⟩ := tuz_last_card n M k L J hJ hcardJ hL hmax
  have hP := tuz_P_succ J (L - 1)
  have hL1 : L - 1 + 1 = L := by omega
  rw [hL1] at hP
  simp only [hL, if_true] at hP
  have hd := tuz_doubling n M J hJ hG (L - 1) (by omega) (by omega)
  rw [hP] at hid
  have e1 : 2 ^ (M - n + 1) = 2 ^ (L - 1 - n + 1) * (2 * 2 ^ (M - L)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have e2 : 2 ^ (k + 2)
      = 2 ^ (L - 1 - n - (J.filter (· ≤ L - 1)).card + 1) * (2 * 2 ^ (M - L)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [e1] at hid
  rw [e2]
  have h3 := Nat.mul_le_mul_right (2 * 2 ^ (M - L)) hd
  nlinarith

/-- `4p + 1 ≤ 2^(p+1)` for `p ≥ 3`; induction on `p`. -/
lemma tuz_pow_ge (p : ℕ) (hp : 3 ≤ p) : 4 * p + 1 ≤ 2 ^ (p + 1) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    rw [pow_succ]
    omega

/-- Case `L ≤ M - 2`. Put `p = M - L ≥ 2`. If `p = 2`: the hypothesis reads `5 M - 6 ≤ 2^(k+2)`.
If `p ≥ 3`: since `L ≥ 2` and `2^(p+1) ≥ 4p + 1` (`tuz_pow_ge`),
`L 2^p - 4L = L (2^p - 4) ≥ 2 (2^p - 4) ≥ 4p - 7`, so
`5 M = 5L + 5p ≤ L 2^p + L + p + 7 ≤ 2^(k+2) + 5`, which is strict. -/
lemma tuz_arith_far (k L M : ℕ) (hL : 2 ≤ L) (hLM : L + 2 ≤ M)
    (h : L * 2 ^ (M - L) + M + 2 ≤ 2 ^ (k + 2)) :
    5 * M ≤ 2 ^ (k + 2) + 6 ∧ (5 * M = 2 ^ (k + 2) + 6 → M = L + 2) := by
  obtain ⟨p, hp⟩ : ∃ p, M - L = p := ⟨_, rfl⟩
  rw [hp] at h
  have hMp : M = L + p := by omega
  subst hMp
  rcases (show p = 2 ∨ 3 ≤ p by omega) with rfl | hp3
  · rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at h
    constructor
    · omega
    · intro _
      rfl
  · have hg := tuz_pow_ge p hp3
    have hq : 2 ^ (p + 1) = 2 * 2 ^ p := by
      rw [pow_succ]
      ring
    obtain ⟨a, rfl⟩ : ∃ a, L = a + 2 := ⟨L - 2, by omega⟩
    have e : (a + 2) * 2 ^ p = a * 2 ^ p + 2 * 2 ^ p := by ring
    rw [e] at h
    have h4 : a * 4 ≤ a * 2 ^ p := Nat.mul_le_mul (le_refl a) (by omega)
    constructor
    · omega
    · intro he
      omega

/-- There is a last index of `A` below `M`. The set `Finset.Icc (n + 1) (M - 1) \ J` has
`(M - 1 - n) - J.card = k - 1 ≥ 1` elements (`hcardJ`, `Finset.card_sdiff`); take its `max'`. -/
lemma tuz_last_take (n M k : ℕ) (J : Finset ℕ) (hk : 2 ≤ k)
    (hJ : J ⊆ Finset.Icc (n + 1) (M - 1)) (hcardJ : n + k + J.card = M) :
    ∃ τ, n < τ ∧ τ < M ∧ τ ∉ J ∧ ∀ x, τ < x → x < M → x ∈ J := by
  set S := Finset.Icc (n + 1) (M - 1) \ J with hS
  have hcard : S.card = (M - 1 + 1 - (n + 1)) - J.card := by
    have h0 : (Finset.Icc (n + 1) (M - 1) \ J).card + J.card = (Finset.Icc (n + 1) (M - 1)).card := by
      first
        | exact Finset.card_sdiff_add_card_eq_card hJ
        | (rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJ]
           have := Finset.card_le_card hJ
           omega)
        | (rw [Finset.card_sdiff hJ]
           have := Finset.card_le_card hJ
           omega)
    rw [Nat.card_Icc] at h0
    rw [hS]
    omega
  have hne : S.Nonempty := by
    rw [← Finset.card_pos, hcard]
    omega
  have hmem : S.max' hne ∈ Finset.Icc (n + 1) (M - 1) \ J := Finset.max'_mem S hne
  rw [Finset.mem_sdiff, Finset.mem_Icc] at hmem
  refine ⟨S.max' hne, by omega, by omega, hmem.2, ?_⟩
  intro x hx1 hx2
  by_contra hxJ
  have hxS : x ∈ S := by
    show x ∈ Finset.Icc (n + 1) (M - 1) \ J
    rw [Finset.mem_sdiff, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hxJ⟩
  have := Finset.le_max' S x hxS
  omega

/-- If every index strictly between `τ` and `M` is omitted, then
`J.filter (fun j => τ < j) = Finset.Ioo τ M`; `tuz_sum_split` at `u = τ`, `tuz_interval_weight`
and `hG` give `P τ * 2^(M-τ) + (τ + 2) 2^(M-τ) - 2M - 2 + M + 2 = 2^(M-n+1)`. -/
lemma tuz_run_identity (n M τ : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1))
    (hG : ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1))
    (hnτ : n < τ) (hτM : τ < M) (hrun : ∀ x, τ < x → x < M → x ∈ J) :
    (∑ j ∈ J.filter (· ≤ τ), j * 2 ^ (τ - j) + τ + 2) * 2 ^ (M - τ) = 2 ^ (M - n + 1) + M := by
  have hJM : ∀ j ∈ J, j ≤ M := fun j hj => by
    have := Finset.mem_Icc.mp (hJ hj)
    omega
  have hsplit := tuz_sum_split J M τ hτM.le hJM
  have hfil : J.filter (fun j => τ < j) = Finset.Ioo τ M := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨hx, hx2⟩
      have := Finset.mem_Icc.mp (hJ hx)
      exact ⟨hx2, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hrun x h1 h2, h1⟩
  have hw := tuz_interval_weight τ M hτM
  rw [hsplit, hfil] at hG
  nlinarith [hG, hw]

/-- `2^(M-τ)` divides the left side and `2^(M-n+1)` (as `M - τ ≤ M - n + 1`), hence divides `M`. -/
lemma tuz_run_dvd (n M τ X : ℕ) (hnτ : n < τ) (hτM : τ < M)
    (h : (X + τ + 2) * 2 ^ (M - τ) = 2 ^ (M - n + 1) + M) :
    2 ^ (M - τ) ∣ M := by
  have h1 : 2 ^ (M - τ) ∣ 2 ^ (M - n + 1) + M := ⟨X + τ + 2, by rw [← h]; ring⟩
  have h2 : 2 ^ (M - τ) ∣ 2 ^ (M - n + 1) := pow_dvd_pow 2 (by omega)
  exact (Nat.dvd_add_right h2).mp h1

/-- Powers of two modulo `2^(g+1) - 1`. Write `k = (g+1) q + e` with `e = k % (g+1)`. Since
`2^(g+1) ≡ 1`, `2^k ≡ 2^e`, and `2^e ≤ 2^g < 2^(g+1) - 1` because `g ≥ 1`. -/
lemma tuz_pow_mod_mersenne (k g : ℕ) (hg : 1 ≤ g) :
    2 ^ k % (2 ^ (g + 1) - 1) = 2 ^ (k % (g + 1)) := by
  have h1 : 2 ≤ 2 ^ g := by
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hg
    rwa [pow_one] at this
  have h2 : 2 ^ (g + 1) = 2 * 2 ^ g := by
    rw [pow_succ, Nat.mul_comm]
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ (g + 1) = q + 1 := ⟨2 ^ (g + 1) - 1, by omega⟩
  have hq' : 2 ^ (g + 1) - 1 = q := by omega
  rw [hq']
  have hblock : ∀ a : ℕ, ∃ c, 2 ^ ((g + 1) * a) = q * c + 1 := by
    intro a
    induction a with
    | zero => exact ⟨0, by ring⟩
    | succ a ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c * q + c + 1, ?_⟩
      rw [show (g + 1) * (a + 1) = (g + 1) * a + (g + 1) by ring, pow_add, hc, hq]
      ring
  have he : k % (g + 1) ≤ g := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos g))
  have h3 : 2 ^ (k % (g + 1)) ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) he
  obtain ⟨c, hc⟩ := hblock (k / (g + 1))
  have hk : 2 ^ k = 2 ^ ((g + 1) * (k / (g + 1))) * 2 ^ (k % (g + 1)) := by
    rw [← pow_add, Nat.div_add_mod]
  rw [hk, hc]
  have e : (q * c + 1) * 2 ^ (k % (g + 1))
      = 2 ^ (k % (g + 1)) + q * (c * 2 ^ (k % (g + 1))) := by ring
  rw [e, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- The source's forced-omission step. Modulo `q = 2^(g+1) - 1`, the right side is
`2^e + g - 1` with `e = k % (g+1) ≤ g` (`tuz_pow_mod_mersenne`). This is positive and at most
`2^g + g - 1 < q` (as `g < 2^g`), so the right side is not a multiple of `q`. -/
lemma tuz_mersenne (k g m : ℕ) (hg : 1 ≤ g) : m * (2 ^ (g + 1) - 1) ≠ 2 ^ k + g - 1 := by
  intro h
  have hpm := tuz_pow_mod_mersenne k g hg
  have hlt : ∀ x : ℕ, x < 2 ^ x := by
    intro x
    induction x with
    | zero => norm_num
    | succ x ih =>
      rw [pow_succ]
      omega
  have hglt := hlt g
  have h2 : 2 ^ (g + 1) = 2 * 2 ^ g := by
    rw [pow_succ, Nat.mul_comm]
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ (g + 1) = q + 1 := ⟨2 ^ (g + 1) - 1, by omega⟩
  have hq' : 2 ^ (g + 1) - 1 = q := by omega
  rw [hq'] at h hpm
  have he : k % (g + 1) ≤ g := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos g))
  have h3 : 2 ^ (k % (g + 1)) ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) he
  have h4 : 0 < 2 ^ (k % (g + 1)) := pow_pos (by norm_num) _
  have hdm := Nat.div_add_mod (2 ^ k) q
  rw [hpm] at hdm
  have hx : m * q = q * (2 ^ k / q) + (2 ^ (k % (g + 1)) + g - 1) := by omega
  have hd2 : q ∣ q * (2 ^ k / q) + (2 ^ (k % (g + 1)) + g - 1) := by
    rw [← hx]
    exact Dvd.intro_left m rfl
  have hd3 : q ∣ 2 ^ (k % (g + 1)) + g - 1 := (Nat.dvd_add_right (dvd_mul_right q _)).mp hd2
  have h0 := Nat.eq_zero_of_dvd_of_lt hd3 (by omega)
  omega

/-- Arithmetic of the case "the only omitted indices are the run `(τ, M)`". Put
`G = 2^(M-τ) = 2^(g+1)` with `g = M - τ - 1 ≥ 1`. Then `M - n + 1 = (M - τ) + k`, so `h` reads
`(τ + 2) G = 2^k G + M`. Hence `G ∣ M`; write `M = G m`, so `τ + 2 = 2^k + m`. Also
`M = τ + 1 + g`, so `m (G - 1) = 2^k + g - 1`, contradicting `tuz_mersenne`. -/
lemma tuz_run_only_arith (n M k τ : ℕ) (hnτ : n < τ) (hτ1 : τ + 1 < M) (hk : k = τ + 1 - n)
    (h : (τ + 2) * 2 ^ (M - τ) = 2 ^ (M - n + 1) + M) : False := by
  obtain ⟨g, hgdef⟩ : ∃ g, g = M - τ - 1 := ⟨_, rfl⟩
  have hg : 1 ≤ g := by omega
  have hMτ : M - τ = g + 1 := by omega
  have hMn : M - n + 1 = (g + 1) + k := by omega
  rw [hMτ, hMn, pow_add 2 (g + 1) k] at h
  obtain ⟨G, hG⟩ : ∃ G, 2 ^ (g + 1) = G := ⟨_, rfl⟩
  rw [hG] at h
  have hG4 : 4 ≤ G := by
    rw [← hG]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdvd : G ∣ M := by
    have h1 : G ∣ G * 2 ^ k + M := ⟨τ + 2, by rw [← h]; ring⟩
    exact (Nat.dvd_add_right (dvd_mul_right G _)).mp h1
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at h
  have h2 : τ + 2 = 2 ^ k + m := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < G by omega)
    calc G * (τ + 2) = (τ + 2) * G := by ring
      _ = G * 2 ^ k + G * m := h
      _ = G * (2 ^ k + m) := by ring
  apply tuz_mersenne k g m hg
  rw [hG]
  obtain ⟨G', rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have e1 : (G' + 1) * m = G' * m + m := by ring
  have e2 : m * G' = G' * m := Nat.mul_comm _ _
  omega

/-- No omitted index below `τ`: then `J = Finset.Ioo τ M` (from `hJ`, `hrun`, `hbelow`), so
`J.card = M - 1 - τ`, `J.filter (· ≤ τ) = ∅` (the sum `P τ` is `0`) and `k = τ + 1 - n` by
`hcardJ`. `tuz_run_identity` and `tuz_run_only_arith` finish. -/
lemma tuz_run_only (n M k τ : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1))
    (hcardJ : n + k + J.card = M)
    (hG : ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1))
    (hnτ : n < τ) (hτ1 : τ + 1 < M) (hrun : ∀ x, τ < x → x < M → x ∈ J)
    (hbelow : ∀ j ∈ J, τ < j) : False := by
  have hJeq : J = Finset.Ioo τ M := by
    ext x
    constructor
    · intro hx
      have h1 := Finset.mem_Icc.mp (hJ hx)
      have h2 := hbelow x hx
      exact Finset.mem_Ioo.mpr ⟨h2, by omega⟩
    · intro hx
      obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hx
      exact hrun x h1 h2
  have hcard : J.card = M - τ - 1 := by
    rw [hJeq, Nat.card_Ioo]
  have hfil : J.filter (· ≤ τ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    have := hbelow x hx
    omega
  have hid := tuz_run_identity n M τ J hJ hG hnτ (by omega) hrun
  rw [hfil, Finset.sum_empty, zero_add] at hid
  exact tuz_run_only_arith n M k τ hnτ hτ1 (by omega) hid

/-- If `J` has nothing in `(u, t]`, the two filters agree. -/
lemma tuz_filter_shift (J : Finset ℕ) (u t : ℕ) (hut : u ≤ t)
    (hgap : ∀ j ∈ J, u < j → t < j) :
    J.filter (· ≤ t) = J.filter (· ≤ u) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hxt⟩
    refine ⟨hx, ?_⟩
    by_contra h
    push_neg at h
    have := hgap x hx h
    omega
  · rintro ⟨hx, hxu⟩
    exact ⟨hx, by omega⟩

/-- If `J` has nothing in `(u, t]`, then `P t = P u * 2^(t-u)`: by `tuz_filter_shift` the sums run
over the same indices, and `2^(t-j) = 2^(u-j) * 2^(t-u)` for `j ≤ u`. -/
lemma tuz_P_shift (J : Finset ℕ) (u t : ℕ) (hut : u ≤ t)
    (hgap : ∀ j ∈ J, u < j → t < j) :
    ∑ j ∈ J.filter (· ≤ t), j * 2 ^ (t - j) = (∑ j ∈ J.filter (· ≤ u), j * 2 ^ (u - j)) * 2 ^ (t - u) := by
  rw [tuz_filter_shift J u t hut hgap, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have := (Finset.mem_filter.mp hj).2
  rw [mul_assoc, ← pow_add]
  congr 2
  omega

/-- Counting in the case `L = M - 1`. Let `L'` be the largest omitted index below `τ`. Then `J` is
the disjoint union of `J.filter (· ≤ L' - 1)`, `{L'}` and `Finset.Ioo τ M` (nothing of `J` in
`(L', τ]`, all of `(τ, M)` in `J`). So `J.card = cf + 1 + (M - 1 - τ)` with
`cf = (J.filter (· ≤ L' - 1)).card ≤ L' - 1 - n`, and `hcardJ` gives the claim, i.e.
`c (L' - 1) = k - 1 - (τ - L')`. -/
lemma tuz_earlier_card (n M k τ L' : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1))
    (hcardJ : n + k + J.card = M) (hτM : τ < M) (hτJ : τ ∉ J)
    (hrun : ∀ x, τ < x → x < M → x ∈ J) (hL' : L' ∈ J) (hL'τ : L' < τ)
    (hmax' : ∀ j ∈ J, j < τ → j ≤ L') :
    (L' - 1) - n - (J.filter (· ≤ L' - 1)).card + (τ - L') + 1 = k ∧
      (J.filter (· ≤ L' - 1)).card ≤ (L' - 1) - n := by
  have hLr := Finset.mem_Icc.mp (hJ hL')
  have h1 : J.filter (fun j => ¬ j < τ) = Finset.Ioo τ M := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioo, not_lt]
    constructor
    · rintro ⟨hx, hx2⟩
      have := Finset.mem_Icc.mp (hJ hx)
      have hne : x ≠ τ := fun h => hτJ (h ▸ hx)
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hrun x h1 h2, by omega⟩
  have h2 : J.filter (fun j => j < τ) = insert L' (J.filter (· ≤ L' - 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hx2⟩
      have := hmax' x hx hx2
      by_cases hxe : x = L'
      · left
        exact hxe
      · right
        exact ⟨hx, by omega⟩
    · rintro (hx | ⟨hx, hx2⟩)
      · rw [hx]
        exact ⟨hL', hL'τ⟩
      · exact ⟨hx, by omega⟩
  have hnot : L' ∉ J.filter (· ≤ L' - 1) := by
    simp only [Finset.mem_filter, not_and]
    intro _
    omega
  have hc : (J.filter (fun j => j < τ)).card + (J.filter (fun j => ¬ j < τ)).card = J.card := by
    first
      | exact Finset.card_filter_add_card_filter_not _
      | exact Finset.filter_card_add_filter_neg_card_eq_card _
      | exact Finset.card_filter_add_card_filter_neg _
      | (rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_neg J J _),
            Finset.filter_union_filter_neg_eq])
  rw [h2, h1, Finset.card_insert_eq_ite, if_neg hnot, Nat.card_Ioo] at hc
  have hcle := tuz_card_filter_le n M (L' - 1) J hJ
  constructor <;> omega

/-- Key inequality in the case `L = M - 1`. Put `X = P (L' - 1)`, `p' = τ - L' ≥ 1`,
`c = c (L' - 1)`, so `c + p' + 1 = k` (`tuz_earlier_card`). By `tuz_P_shift` (nothing of `J` in
`(L', τ]`) and `tuz_P_succ`, `P τ = (2X + L') 2^p'`. By `tuz_doubling` at `L' - 1`,
`2^(L'-n) ≤ X + 2^(c+1)`; times `2^(p'+1)`: `2^(τ-n+1) ≤ 2X 2^p' + 2^(k+1)`, so
`2^(τ-n+1) + L' 2^p' ≤ P τ + 2^(k+1)`. Multiply by `2^(M-τ)` and use `tuz_run_identity`
(`2^(τ-n+1) 2^(M-τ) = 2^(M-n+1)`). -/
lemma tuz_run_with_earlier (n M k τ L' : ℕ) (J : Finset ℕ) (hn : 0 < n)
    (hJ : J ⊆ Finset.Icc (n + 1) (M - 1)) (hcardJ : n + k + J.card = M)
    (hG : ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1))
    (hnτ : n < τ) (hτM : τ < M) (hτJ : τ ∉ J) (hrun : ∀ x, τ < x → x < M → x ∈ J)
    (hL' : L' ∈ J) (hL'τ : L' < τ) (hmax' : ∀ j ∈ J, j < τ → j ≤ L') :
    (L' * 2 ^ (τ - L') + τ + 2) * 2 ^ (M - τ) ≤ 2 ^ (k + 1) * 2 ^ (M - τ) + M := by
  have hL'r := Finset.mem_Icc.mp (hJ hL')
  have hid := tuz_run_identity n M τ J hJ hG hnτ hτM hrun
  have hshift := tuz_P_shift J L' τ hL'τ.le (by
    intro j hj hj1
    by_contra hcon
    push_neg at hcon
    rcases lt_or_eq_of_le hcon with h | h
    · have := hmax' j hj h
      omega
    · exact hτJ (by rw [← h]; exact hj))
  obtain ⟨hcard, hcle⟩ := tuz_earlier_card n M k τ L' J hJ hcardJ hτM hτJ hrun hL' hL'τ hmax'
  have hP := tuz_P_succ J (L' - 1)
  have hL1 : L' - 1 + 1 = L' := by omega
  rw [hL1] at hP
  simp only [hL', if_true] at hP
  have hd := tuz_doubling n M J hJ hG (L' - 1) (by omega) (by omega)
  rw [hshift, hP] at hid
  have e1 : 2 ^ (M - n + 1) = 2 ^ (L' - 1 - n + 1) * (2 * 2 ^ (τ - L')) * 2 ^ (M - τ) := by
    rw [← pow_succ', ← pow_add, ← pow_add]
    congr 1
    omega
  have e2 : 2 ^ (k + 1)
      = 2 ^ (L' - 1 - n - (J.filter (· ≤ L' - 1)).card + 1) * (2 * 2 ^ (τ - L')) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [e1] at hid
  rw [e2]
  have h3 := Nat.mul_le_mul_right ((2 * 2 ^ (τ - L')) * 2 ^ (M - τ)) hd
  nlinarith

/-- `L 2^(t-L) ≥ 2(L + (t - L) - 1) = 2t - 2` for `1 ≤ L < t`: `2^d ≥ 2d` for `d ≥ 1`, and
`L (2^d - 2) ≥ 2^d - 2 ≥ 2 (d - 1)`. -/
lemma tuz_shift_ge (L t : ℕ) (h1 : 1 ≤ L) (h : L < t) : 2 * t ≤ L * 2 ^ (t - L) + 2 := by
  have hpow : ∀ e : ℕ, 2 * e ≤ 2 ^ e := by
    intro e
    induction e with
    | zero => norm_num
    | succ e ih =>
      rw [pow_succ]
      have : 0 < 2 ^ e := pow_pos (by norm_num) e
      omega
  obtain ⟨d, rfl⟩ : ∃ d, t = L + d := ⟨t - L, by omega⟩
  have hd : L + d - L = d := by omega
  rw [hd]
  have h2 := hpow d
  obtain ⟨a, rfl⟩ : ∃ a, L = a + 1 := ⟨L - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ d = q + 2 := ⟨2 ^ d - 2, by omega⟩
  rw [hq] at h2 ⊢
  nlinarith

/-- Final arithmetic of the case `L = M - 1`, with `M = 2^(g+1) m`. From `h`,
`6M ≤ 2^(k+2) + 2m + 6g + 6`, so `5M ≤ 2^(k+2) + 5` once `M ≥ 2m + 6g + 1`, which holds unless
`(g, m)` is one of `(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)` (use `2^(g+1) ≥ 6g + 3` for `g ≥ 4`).
In those cases `M ≤ 16`: for `k ≥ 5` the claim is clear, and for `k = 4` the two cases with
`M = 16` violate `h`. -/
lemma tuz_arith_near_core (k g m : ℕ) (hk : 4 ≤ k) (hg : 1 ≤ g) (hm : 1 ≤ m)
    (h : 3 * (2 ^ (g + 1) * m) ≤ 2 ^ (k + 1) + m + 3 * g + 3) :
    5 * (2 ^ (g + 1) * m) < 2 ^ (k + 2) + 6 := by
  have hT2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have hTcase : 2 ^ (k + 1) = 32 ∨ 64 ≤ 2 ^ (k + 1) := by
    rcases (show k = 4 ∨ 5 ≤ k by omega) with rfl | h5
    · left
      norm_num
    · right
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hT2]
  rcases (show g ≤ 3 ∨ 4 ≤ g by omega) with hg3 | hg4
  · obtain ⟨G, hG⟩ : ∃ G, 2 ^ (g + 1) = G := ⟨_, rfl⟩
    rw [hG] at h ⊢
    interval_cases g
    · have hG' : G = 4 := by rw [← hG]; norm_num
      subst hG'
      omega
    · have hG' : G = 8 := by rw [← hG]; norm_num
      subst hG'
      omega
    · have hG' : G = 16 := by rw [← hG]; norm_num
      subst hG'
      omega
  · have hpow : ∀ d : ℕ, 6 * d + 27 ≤ 2 ^ (d + 5) := by
      intro d
      induction d with
      | zero => norm_num
      | succ d ih =>
        rw [show d + 1 + 5 = (d + 5) + 1 by omega, pow_succ]
        omega
    have hG0 := hpow (g - 4)
    rw [show g - 4 + 5 = g + 1 by omega] at hG0
    have hG : 6 * g + 3 ≤ 2 ^ (g + 1) := by omega
    have hA : (6 * g + 3) * m ≤ 2 ^ (g + 1) * m := Nat.mul_le_mul hG (le_refl m)
    have hB : g * 1 ≤ g * m := Nat.mul_le_mul (le_refl g) hm
    have e : (6 * g + 3) * m = 6 * (g * m) + 3 * m := by ring
    omega

/-- Write `M = 2^(M-τ) m` (`hdvd`, `m ≥ 1` as `M > 0`) and `g = M - τ - 1 ≥ 1`. Cancel `2^(M-τ)` in
`h`: `L' 2^(τ-L') + τ + 2 ≤ 2^(k+1) + m`. With `tuz_shift_ge`, `3τ ≤ 2^(k+1) + m`, and
`τ = M - 1 - g` gives `3M ≤ 2^(k+1) + m + 3g + 3`. Apply `tuz_arith_near_core`. -/
lemma tuz_arith_near (k τ L' M : ℕ) (hk : 4 ≤ k) (h1 : 1 ≤ L') (hL : L' < τ) (hτ : τ + 1 < M)
    (hdvd : 2 ^ (M - τ) ∣ M)
    (h : (L' * 2 ^ (τ - L') + τ + 2) * 2 ^ (M - τ) ≤ 2 ^ (k + 1) * 2 ^ (M - τ) + M) :
    5 * M < 2 ^ (k + 2) + 6 := by
  obtain ⟨m, hm⟩ := hdvd
  have hpos : 0 < 2 ^ (M - τ) := by positivity
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hm
      omega
    · exact h0
  have hg : M - τ = (M - τ - 1) + 1 := by omega
  have h2 : L' * 2 ^ (τ - L') + τ + 2 ≤ 2 ^ (k + 1) + m := by
    have h4 : (L' * 2 ^ (τ - L') + τ + 2) * 2 ^ (M - τ) ≤ (2 ^ (k + 1) + m) * 2 ^ (M - τ) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_right h4 hpos
  have h3 := tuz_shift_ge L' τ h1 hL
  have h4 : 3 * (2 ^ (M - τ - 1 + 1) * m) ≤ 2 ^ (k + 1) + m + 3 * (M - τ - 1) + 3 := by
    rw [← hg, ← hm]
    omega
  have h5 := tuz_arith_near_core k (M - τ - 1) m hk (by omega) hm1 h4
  rw [← hg, ← hm] at h5
  exact h5

/-- Case `L = M - 1` (the last index below `M` is omitted): the bound is strict. Take `τ` from
`tuz_last_take`; `τ ≠ M - 1` since `M - 1 ∈ J`, so `τ + 1 < M`. If no omitted index lies below `τ`,
`tuz_run_only` gives a contradiction. Otherwise let `L'` be the largest one
(`(J.filter (· < τ)).max'`); `L' ≥ n + 1 ≥ 1`. Combine `tuz_run_with_earlier`, `tuz_run_identity`,
`tuz_run_dvd` and `tuz_arith_near`. -/
lemma tuz_near_strict (n M k : ℕ) (J : Finset ℕ) (hk : 4 ≤ k) (hn : 0 < n)
    (hJ : J ⊆ Finset.Icc (n + 1) (M - 1)) (hcardJ : n + k + J.card = M)
    (hG : ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1))
    (hnear : M - 1 ∈ J) :
    5 * M < 2 ^ (k + 2) + 6 := by
  obtain ⟨τ, hnτ, hτM, hτJ, hrun⟩ := tuz_last_take n M k J (by omega) hJ hcardJ
  have hτ1 : τ + 1 < M := by
    by_contra hcon
    have he : τ = M - 1 := by omega
    exact hτJ (by rw [he]; exact hnear)
  have hid := tuz_run_identity n M τ J hJ hG hnτ hτM hrun
  have hdvd := tuz_run_dvd n M τ _ hnτ hτM hid
  by_cases hex : ∃ j ∈ J, j < τ
  · have hne : (J.filter (· < τ)).Nonempty := by
      obtain ⟨j, hj, hjτ⟩ := hex
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjτ⟩⟩
    have hL'mem := Finset.mem_filter.mp ((J.filter (· < τ)).max'_mem hne)
    have hmax' : ∀ j ∈ J, j < τ → j ≤ (J.filter (· < τ)).max' hne := fun j hj hjτ =>
      (J.filter (· < τ)).le_max' j (Finset.mem_filter.mpr ⟨hj, hjτ⟩)
    have hL'r := Finset.mem_Icc.mp (hJ hL'mem.1)
    have hw := tuz_run_with_earlier n M k τ _ J hn hJ hcardJ hG hnτ hτM hτJ hrun
      hL'mem.1 hL'mem.2 hmax'
    exact tuz_arith_near k τ _ M hk (by omega) hL'mem.2 hτ1 hdvd hw
  · push_neg at hex
    exfalso
    refine tuz_run_only n M k τ J hJ hcardJ hG hnτ hτ1 hrun ?_
    intro j hj
    rcases lt_or_eq_of_le (hex j hj) with h | h
    · exact h
    · exact absurd (by rw [h]; exact hj) hτJ

/-! ### Equality case -/

/-- `5 M = 2^(k+2) + 6` forces `2^(k+2) ≡ 4 (mod 5)`. The powers of `2` modulo `5` are
`1, 2, 4, 3` with period `4`, so `k + 2 ≡ 2 (mod 4)`. Reduce with `Nat.pow_mod` after writing
`k = 4 q + r`, `r < 4`. -/
lemma tuz_four_dvd (k M : ℕ) (h5 : 5 * M = 2 ^ (k + 2) + 6) : 4 ∣ k := by
  have h16 : ∀ q : ℕ, 2 ^ (4 * q) % 5 = 1 := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [show 4 * (q + 1) = 4 * q + 4 by ring, pow_add, Nat.mul_mod, ih]
      norm_num
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r :=
    ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 4).symm⟩
  have hmod : (2 ^ (4 * q) * 2 ^ (r + 2) + 6) % 5 = 0 := by
    rw [← pow_add, show 4 * q + (r + 2) = 4 * q + r + 2 by ring, ← h5]
    simp
  rw [Nat.add_mod, Nat.mul_mod, h16] at hmod
  interval_cases r <;> norm_num at hmod <;> omega

/-- Equality is tight in `tuz_doubling` at `L - 1`. As in `tuz_last_bound` with `p = M - L = 2`:
`(2X + L) * 4 + M + 2 = 2^(M-n+1)` and `2^(L-n) ≤ X + 2^(c+1)` with `X = P (L-1)`,
`c = c (L-1) = k - 2`. Since `4L + M + 2 = 5M - 6 = 2^(k+2)` by `h5`, the first gives
`8 · 2^(L-n) = 8X + 2^(k+2) = 8 (X + 2^(c+1))`. -/
lemma tuz_eq_tight (n M k L : ℕ) (J : Finset ℕ) (hn : 0 < n)
    (hJ : J ⊆ Finset.Icc (n + 1) (M - 1)) (hcardJ : n + k + J.card = M)
    (hG : ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1))
    (hL : L ∈ J) (hmax : ∀ j ∈ J, j ≤ L) (hML : M = L + 2) (h5 : 5 * M = 2 ^ (k + 2) + 6) :
    ∑ j ∈ J.filter (· ≤ L - 1), j * 2 ^ (L - 1 - j)
      + 2 ^ ((L - 1) - n - (J.filter (· ≤ L - 1)).card + 1) = 2 ^ ((L - 1) - n + 1) := by
  have hLr := Finset.mem_Icc.mp (hJ hL)
  have hid := tuz_last_identity n M L J hJ hG hL hmax
  obtain ⟨hcard, hcle⟩ := tuz_last_card n M k L J hJ hcardJ hL hmax
  have hP := tuz_P_succ J (L - 1)
  have hL1 : L - 1 + 1 = L := by omega
  rw [hL1] at hP
  simp only [hL, if_true] at hP
  have hd := tuz_doubling n M J hJ hG (L - 1) (by omega) (by omega)
  rw [hP] at hid
  have hML2 : M - L = 2 := by omega
  rw [hML2] at hid
  have e1 : 2 ^ (M - n + 1) = 2 ^ (L - 1 - n + 1) * 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
    congr 1
    omega
  have e2 : 2 ^ (k + 2) = 2 ^ (L - 1 - n - (J.filter (· ≤ L - 1)).card + 1) * 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
    congr 1
    omega
  rw [e1] at hid
  rw [e2] at h5
  norm_num at hid
  linarith

/-- Tightness passes back over indices of `A`. If `J` has nothing in `(t, v]`, then
`P v = P t * 2^(v-t)` (`tuz_P_shift`) and `c v = c t + (v - t)` (`tuz_filter_shift`,
`tuz_card_filter_le`), so the tight equation at `v` is the one at `t` times `2^(v-t)`. -/
lemma tuz_tight_back (n M t v : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1))
    (hnt : n ≤ t) (htv : t ≤ v) (hgap : ∀ j ∈ J, t < j → v < j)
    (htight : ∑ j ∈ J.filter (· ≤ v), j * 2 ^ (v - j)
      + 2 ^ (v - n - (J.filter (· ≤ v)).card + 1) = 2 ^ (v - n + 1)) :
    ∑ j ∈ J.filter (· ≤ t), j * 2 ^ (t - j)
      + 2 ^ (t - n - (J.filter (· ≤ t)).card + 1) = 2 ^ (t - n + 1) := by
  have hfil := tuz_filter_shift J t v htv hgap
  have hPs := tuz_P_shift J t v htv hgap
  have hcle := tuz_card_filter_le n M t J hJ
  rw [hPs, hfil] at htight
  have e1 : 2 ^ (v - n + 1) = 2 ^ (t - n + 1) * 2 ^ (v - t) := by
    rw [← pow_add]
    congr 1
    omega
  have e2 : 2 ^ (v - n - (J.filter (· ≤ t)).card + 1)
      = 2 ^ (t - n - (J.filter (· ≤ t)).card + 1) * 2 ^ (v - t) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e1, e2, ← add_mul] at htight
  exact Nat.eq_of_mul_eq_mul_right (by positivity) htight

/-- Tightness at an omitted index `t` forces `s (t - 1) = t`. With `X = P (t-1)` and
`c = c (t-1)`: `P t = 2X + t` and `c t = c` (`tuz_P_succ`, `tuz_card_succ` at `t - 1`;
`t ≥ n + 1`). `tuz_doubling` at `t - 1`: `2^(t-n) ≤ X + 2^(c+1)`; `tuz_tail_bound` at `t - 1`:
`2^(t-n) ≤ X + t`. Their sum is `2^(t-n+1) ≤ 2X + t + 2^(c+1)`, which is the tight equation at
`t`, so both are equalities. -/
lemma tuz_tight_skip (n M t : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc (n + 1) (M - 1))
    (hG : ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1))
    (htJ : t ∈ J)
    (htight : ∑ j ∈ J.filter (· ≤ t), j * 2 ^ (t - j)
      + 2 ^ (t - n - (J.filter (· ≤ t)).card + 1) = 2 ^ (t - n + 1)) :
    ∑ j ∈ J.filter (· ≤ t - 1), j * 2 ^ (t - 1 - j) + t = 2 ^ ((t - 1) - n + 1) := by
  have htr := Finset.mem_Icc.mp (hJ htJ)
  have hP := tuz_P_succ J (t - 1)
  have hc := tuz_card_succ J (t - 1)
  have ht1 : t - 1 + 1 = t := by omega
  rw [ht1] at hP hc
  simp only [htJ, if_true] at hP hc
  have hcle := tuz_card_filter_le n M (t - 1) J hJ
  have hd := tuz_doubling n M J hJ hG (t - 1) (by omega) (by omega)
  have hb := tuz_tail_bound n M (t - 1) J hJ (by omega) (by omega) hG
  rw [hP, hc] at htight
  have e1 : t - n - ((J.filter (· ≤ t - 1)).card + 1) + 1
      = t - 1 - n - (J.filter (· ≤ t - 1)).card + 1 := by omega
  have e2 : 2 ^ (t - n + 1) = 2 * 2 ^ (t - 1 - n + 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [e1, e2] at htight
  linarith

/-- Arithmetic: `2^(k-1) = L - 1` and `5 (L + 2) = 2^(k+2) + 6` give `3 · 2^(k-1) = 9`,
impossible (for `k = 0` the first equation already fails with the second). -/
lemma tuz_eq_adjacent_arith (k L : ℕ) (h1 : 2 ^ (k - 1) = L - 1)
    (h2 : 5 * (L + 2) = 2 ^ (k + 2) + 6) : False := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have e0 : (2 : ℕ) ^ (0 - 1) = 1 := by norm_num
    have e1 : (2 : ℕ) ^ (0 + 2) = 4 := by norm_num
    rw [e0] at h1
    rw [e1] at h2
    omega
  · have e : 2 ^ (k + 2) = 8 * 2 ^ (k - 1) := by
      rw [show k + 2 = (k - 1) + 3 by omega, pow_add]
      ring
    rw [e] at h2
    have hP : 2 ^ (k - 1) = 3 := by omega
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | h0
    · rw [h0] at hP
      norm_num at hP
    · rw [show k - 1 = (k - 2) + 1 by omega, pow_succ] at hP
      omega

/-- From `X + t = 2^(t-n)` and `2^(t-n+2) ≤ 2 (2X + t) + t + 2`: substituting `X` gives
`4 · 2^(t-n) ≤ 4 · 2^(t-n) - t + 2`, so `t ≤ 2`; with `0 < n < t` this is `t = 2`, `n = 1`. -/
lemma tuz_small_t (n t X : ℕ) (hn : 0 < n) (hnt : n < t) (hX : X + t = 2 ^ ((t - 1) - n + 1))
    (hb : 2 ^ ((t + 1) - n + 1) ≤ 2 * (2 * X + t) + (t + 1) + 1) : t = 2 ∧ n = 1 := by
  have e1 : (t - 1) - n + 1 = t - n := by omega
  have e2 : (t + 1) - n + 1 = (t - n) + 1 + 1 := by omega
  rw [e1] at hX
  rw [e2, pow_succ, pow_succ] at hb
  omega

/-- Arithmetic: `2^(L-2) + 2^(k-1) = 2^(L-1)` forces `k - 1 = L - 2`; then `2^(L-1) ≤ 2^(L-2) + L`
gives `2^(L-2) ≤ L`, so `L ≤ 4` and `k ≤ 3`, contradicting `k ≥ 4`. -/
lemma tuz_small_t_arith (k L : ℕ) (hk : 4 ≤ k) (hL : 3 ≤ L)
    (h1 : 2 ^ (L - 2) + 2 ^ (k - 1) = 2 ^ (L - 1)) (h2 : 2 ^ (L - 1) ≤ 2 ^ (L - 2) + L) :
    False := by
  have e : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [show L - 1 = (L - 2) + 1 by omega, pow_succ]
    ring
  rw [e] at h1 h2
  have h3 : 2 ^ (k - 1) = 2 ^ (L - 2) := by omega
  have h4 : k - 1 = L - 2 := Nat.pow_right_injective (le_refl 2) h3
  have hm : ∀ m, 3 ≤ m → m + 3 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ]
      omega
  have := hm (L - 2) (by omega)
  omega

/-- In the equality case no omitted index lies below `L = M - 2`. Otherwise let `t` be the largest
(`(J.filter (· < L)).max'`). By `tuz_eq_tight` and `tuz_tight_back` (from `L - 1` to `t`), tightness
holds at `t`; by `tuz_tight_skip`, `P (t-1) + t = 2^(t-n)`, hence `P t = 2^(t-n+1) - t`.
If `t = L - 1`, the tight equation at `L - 1` (where `c + 1 = k - 1` by `tuz_last_card`) gives
`2^(k-1) = L - 1`: contradiction by `tuz_eq_adjacent_arith`. If `t + 1 ≤ L - 1`, then `t + 1 ∉ J`
and `tuz_tail_bound` at `t + 1` with `tuz_P_succ` gives `t = 2`, `n = 1` (`tuz_small_t`); then
`P (L-1) = 2 · 2^(L-3) = 2^(L-2)` (`tuz_P_shift`), the tight equation reads
`2^(L-2) + 2^(k-1) = 2^(L-1)`, and `tuz_tail_bound` at `L - 1` gives `2^(L-1) ≤ 2^(L-2) + L`:
contradiction by `tuz_small_t_arith`. -/
lemma tuz_eq_no_earlier (n M k L : ℕ) (J : Finset ℕ) (hk : 4 ≤ k) (hn : 0 < n)
    (hJ : J ⊆ Finset.Icc (n + 1) (M - 1)) (hcardJ : n + k + J.card = M)
    (hG : ∑ j ∈ J, j * 2 ^ (M - j) + M + 2 = 2 ^ (M - n + 1))
    (hL : L ∈ J) (hmax : ∀ j ∈ J, j ≤ L) (hML : M = L + 2) (h5 : 5 * M = 2 ^ (k + 2) + 6) :
    ∀ j ∈ J, j = L := by
  have hLr := Finset.mem_Icc.mp (hJ hL)
  intro j hj
  by_contra hjL
  have hjlt : j < L := lt_of_le_of_ne (hmax j hj) hjL
  have hne : (J.filter (· < L)).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hjlt⟩⟩
  have htm := Finset.mem_filter.mp ((J.filter (· < L)).max'_mem hne)
  have htmax : ∀ i ∈ J, i < L → i ≤ (J.filter (· < L)).max' hne := fun i hi hiL =>
    (J.filter (· < L)).le_max' i (Finset.mem_filter.mpr ⟨hi, hiL⟩)
  generalize (J.filter (· < L)).max' hne = t at htm htmax
  have htr := Finset.mem_Icc.mp (hJ htm.1)
  have hgap : ∀ i ∈ J, t < i → L - 1 < i := by
    intro i hi hti
    by_contra hcon
    have := htmax i hi (by omega)
    omega
  have htight := tuz_eq_tight n M k L J hn hJ hcardJ hG hL hmax hML h5
  have htt := tuz_tight_back n M t (L - 1) J hJ (by omega) (by omega) hgap htight
  have hs := tuz_tight_skip n M t J hJ hG htm.1 htt
  obtain ⟨hcard, hcle⟩ := tuz_last_card n M k L J hJ hcardJ hL hmax
  have hP := tuz_P_succ J (t - 1)
  have ht1 : t - 1 + 1 = t := by omega
  rw [ht1] at hP
  simp only [htm.1, if_true] at hP
  have hexp : L - 1 - n - (J.filter (· ≤ L - 1)).card + 1 = k - 1 := by omega
  rw [hexp] at htight
  rcases Nat.lt_or_ge (t + 1) L with hlt | hge
  · have ht1J : t + 1 ∉ J := fun h => by
      have := hgap (t + 1) h (by omega)
      omega
    have hP2 := tuz_P_succ J t
    simp only [ht1J, if_false, add_zero] at hP2
    have hb := tuz_tail_bound n M (t + 1) J hJ (by omega) (by omega) hG
    rw [hP2, hP] at hb
    obtain ⟨ht2, hn1⟩ := tuz_small_t n t _ hn (by omega) hs hb
    subst ht2
    subst hn1
    have h22 : (2 : ℕ) ^ (2 - 1 - 1 + 1) = 2 := by norm_num
    rw [h22] at hs
    have hPt : ∑ j ∈ J.filter (· ≤ 2), j * 2 ^ (2 - j) = 2 := by
      rw [hP]
      omega
    have hsh := tuz_P_shift J 2 (L - 1) (by omega) hgap
    rw [hPt] at hsh
    have hPL : ∑ j ∈ J.filter (· ≤ L - 1), j * 2 ^ (L - 1 - j) = 2 ^ (L - 2) := by
      rw [hsh, ← pow_succ']
      congr 1
      omega
    have hb2 := tuz_tail_bound 1 M (L - 1) J hJ (by omega) (by omega) hG
    have eA : 2 ^ (L - 1 - 1 + 1) = 2 ^ (L - 1) := by
      congr 1
      omega
    rw [hPL, eA] at htight
    rw [hPL, eA] at hb2
    exact tuz_small_t_arith k L hk (by omega) htight (by omega)
  · have htL : t = L - 1 := by omega
    rw [← htL, hP] at htight
    have e : 2 ^ (t - n + 1) = 2 * 2 ^ (t - 1 - n + 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e] at htight
    exact tuz_eq_adjacent_arith k L (by omega) (by rw [← hML]; exact h5)

/-- The bound. Let `L = J.max'`. If `L + 2 ≤ M`: `tuz_last_bound` and `tuz_arith_far`.
Otherwise `L = M - 1` and `tuz_near_strict` applies. -/
lemma core_bound (k n M : ℕ) (J : Finset ℕ) (hk : 4 ≤ k) (hn : 0 < n)
    (hJ : J ⊆ Finset.Icc (n + 1) (M - 1)) (hcardJ : n + k + J.card = M) (hJne : J.Nonempty)
    (hid : M * (1 + ∑ j ∈ J, 2 ^ (M - j)) + 2
      = 2 ^ (M - n + 1) + ∑ j ∈ J, (M - j) * 2 ^ (M - j)) :
    5 * M ≤ 2 ^ (k + 2) + 6 := by
  have hG := tuz_gap_form n M J hJ hid
  have hL : J.max' hJne ∈ J := J.max'_mem hJne
  have hmax : ∀ j ∈ J, j ≤ J.max' hJne := fun j hj => J.le_max' j hj
  have hLr := Finset.mem_Icc.mp (hJ hL)
  by_cases hp : J.max' hJne + 2 ≤ M
  · have hb := tuz_last_bound n M k (J.max' hJne) J hn hJ hcardJ hG hL hmax
    exact (tuz_arith_far k (J.max' hJne) M (by omega) hp hb).1
  · have hM1 : M - 1 ∈ J := by
      have he : J.max' hJne = M - 1 := by omega
      rw [← he]
      exact hL
    have := tuz_near_strict n M k J hk hn hJ hcardJ hG hM1
    omega

/-- The equality case. The case `L = M - 1` is excluded by `tuz_near_strict`, so `L + 2 ≤ M`;
`tuz_arith_far` gives `M = L + 2`, `tuz_four_dvd` gives `4 ∣ k`, and `tuz_eq_no_earlier` gives
`J = {L} = {M - 2}`. -/
lemma core_eq (k n M : ℕ) (J : Finset ℕ) (hk : 4 ≤ k) (hn : 0 < n)
    (hJ : J ⊆ Finset.Icc (n + 1) (M - 1)) (hcardJ : n + k + J.card = M) (hJne : J.Nonempty)
    (hid : M * (1 + ∑ j ∈ J, 2 ^ (M - j)) + 2
      = 2 ^ (M - n + 1) + ∑ j ∈ J, (M - j) * 2 ^ (M - j))
    (h5 : 5 * M = 2 ^ (k + 2) + 6) :
    4 ∣ k ∧ J = {M - 2} := by
  have hG := tuz_gap_form n M J hJ hid
  have hL : J.max' hJne ∈ J := J.max'_mem hJne
  have hmax : ∀ j ∈ J, j ≤ J.max' hJne := fun j hj => J.le_max' j hj
  have hLr := Finset.mem_Icc.mp (hJ hL)
  have hp : J.max' hJne + 2 ≤ M := by
    by_contra hp
    have hM1 : M - 1 ∈ J := by
      have he : J.max' hJne = M - 1 := by omega
      rw [← he]
      exact hL
    have := tuz_near_strict n M k J hk hn hJ hcardJ hG hM1
    omega
  have hb := tuz_last_bound n M k (J.max' hJne) J hn hJ hcardJ hG hL hmax
  have hML : M = J.max' hJne + 2 := (tuz_arith_far k (J.max' hJne) M (by omega) hp hb).2 h5
  refine ⟨tuz_four_dvd k M h5, ?_⟩
  have hsingle := tuz_eq_no_earlier n M k (J.max' hJne) J hk hn hJ hcardJ hG hL hmax hML h5
  ext j
  rw [Finset.mem_singleton]
  constructor
  · intro hj
    have := hsingle j hj
    omega
  · intro hj
    have he : j = J.max' hJne := by omega
    rw [he]
    exact hL

lemma special_sum (n k : ℕ) (hk : 2 ≤ k) (h : 5 * (n + k + 1) = 2 ^ (k + 2) + 6) :
    (n : ℚ) / 2 ^ n
      = ∑ a ∈ (Finset.Icc (n + 1) (n + k + 1)).erase (n + k - 1), (a : ℚ) / 2 ^ a := by
  have tele : ∀ m : ℕ, ∑ a ∈ Finset.Icc (n+1) (n+m), (a:ℚ)/2^a
      = ((n:ℚ)+2)/2^n - ((n:ℚ)+m+2)/2^(n+m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show n + (m+1) = (n+m)+1 by ring, Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      rw [pow_succ (2:ℚ) (n+m)]
      have : (2:ℚ)^(n+m) ≠ 0 := by positivity
      field_simp
      ring
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h' : 5 * ((n:ℚ) + (j+2) + 1) = 2 ^ (j + 2 + 2) + 6 := by exact_mod_cast h
  have h16 : (2:ℚ) ^ (j + 2 + 2) = 2^j * 16 := by ring
  rw [h16] at h'
  have hmem : n + (j+2) - 1 ∈ Finset.Icc (n + 1) (n + (j+2) + 1) := by
    rw [Finset.mem_Icc]; omega
  rw [Finset.sum_erase_eq_sub hmem, show n + (j+2) + 1 = n + (j+2+1) by ring, tele,
    show n + (j+2) - 1 = n + j + 1 by omega]
  have p1 : (2:ℚ)^(n + (j+2+1)) = 2^n * 2^j * 8 := by ring
  have p2 : (2:ℚ)^(n + j + 1) = 2^n * 2^j * 2 := by ring
  rw [p1, p2]
  push_cast
  have hP : (2:ℚ)^n ≠ 0 := by positivity
  have hQ : (2:ℚ)^j ≠ 0 := by positivity
  have e : ((n:ℚ) + (j+2+1) + 2) / (2^n * 2^j * 8) + ((n:ℚ) + j + 1) / (2^n * 2^j * 2)
      = 2 / 2^n := by
    have hX : (n:ℚ) + (j+2+1) + 2 = 16 * 2^j - 4 * ((n:ℚ) + j + 1) := by linarith
    rw [hX]
    field_simp
    ring
  rw [add_div (n:ℚ) 2]
  linarith

lemma special_card (n k : ℕ) (hk : 2 ≤ k) :
    ((Finset.Icc (n + 1) (n + k + 1)).erase (n + k - 1)).card = k := by
  have hmem : n + k - 1 ∈ Finset.Icc (n + 1) (n + k + 1) := by
    rw [Finset.mem_Icc]
    omega
  rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]
  omega

lemma exists_n (k : ℕ) (hk : 4 ≤ k) (h4 : 4 ∣ k) :
    ∃ n : ℕ, 0 < n ∧ 5 * (n + k + 1) = 2 ^ (k + 2) + 6 := by
  have hb : ∀ j : ℕ, 4 ≤ j → 4 * j ≤ 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ i hi ih =>
      rw [pow_succ]
      omega
  have hk' := hb k hk
  obtain ⟨m, rfl⟩ := h4
  have h16 : 16 ^ m % 5 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have e : 2 ^ (4 * m + 2) = 4 * 16 ^ m := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  have e2 : 2 ^ (4 * m + 2) = 2 ^ (4 * m) * 4 := by
    rw [pow_add]
    norm_num
  refine ⟨(2 ^ (4 * m + 2) + 6) / 5 - (4 * m + 1), ?_, ?_⟩
  · omega
  · omega

theorem tuz_nonconsecutive (k : ℕ) (hk : 4 ≤ k) :
    (∀ (n : ℕ) (A : Finset ℕ), 0 < n → A.card = k → (∀ a ∈ A, 0 < a) →
        (n : ℚ) / 2 ^ n = ∑ a ∈ A, (a : ℚ) / 2 ^ a → A ≠ Finset.Icc (n + 1) (n + k) →
        (∀ a ∈ A, 5 * a ≤ 2 ^ (k + 2) + 6) ∧
          ((∃ a ∈ A, 5 * a = 2 ^ (k + 2) + 6) →
            4 ∣ k ∧ A = (Finset.Icc (n + 1) (n + k + 1)).erase (n + k - 1))) ∧
    (4 ∣ k → ∃ (n : ℕ) (A : Finset ℕ), 0 < n ∧ A.card = k ∧ (∀ a ∈ A, 0 < a) ∧
        (n : ℚ) / 2 ^ n = ∑ a ∈ A, (a : ℚ) / 2 ^ a ∧ A ≠ Finset.Icc (n + 1) (n + k) ∧
        ∃ a ∈ A, 5 * a = 2 ^ (k + 2) + 6) := by
  refine ⟨fun n A hn hcard hpos heq hne => ?_, fun h4 => ?_⟩
  · have hAne : A.Nonempty := by
      rw [← Finset.card_pos, hcard]; omega
    obtain ⟨M, hMA, hle⟩ : ∃ M ∈ A, ∀ a ∈ A, a ≤ M :=
      ⟨A.max' hAne, Finset.max'_mem A hAne, fun a ha => Finset.le_max' A a ha⟩
    have hgt : ∀ a ∈ A, n < a := mem_gt k n A hk hn hcard hpos heq
    have hsub : A ⊆ Finset.Icc (n + 1) M := by
      intro a ha
      rw [Finset.mem_Icc]
      have h1 := hgt a ha
      have h2 := hle a ha
      omega
    have hnM : n ≤ M := le_of_lt (hgt M hMA)
    obtain ⟨J, hJdef⟩ : ∃ J : Finset ℕ, J = Finset.Icc (n + 1) M \ A := ⟨_, rfl⟩
    have hcardJ : n + k + J.card = M := by
      have := card_missing k n M A hnM hsub hcard
      rw [← hJdef] at this
      exact this
    have hid : M * (1 + ∑ j ∈ J, 2 ^ (M - j)) + 2
        = 2 ^ (M - n + 1) + ∑ j ∈ J, (M - j) * 2 ^ (M - j) := by
      have := missing_identity n M A hsub hMA heq
      rw [← hJdef] at this
      exact this
    have hAJ : A = Finset.Icc (n + 1) M \ J := by
      rw [hJdef, Finset.sdiff_sdiff_eq_self hsub]
    have hJsub : J ⊆ Finset.Icc (n + 1) (M - 1) := by
      intro j hj
      rw [hJdef, Finset.mem_sdiff, Finset.mem_Icc] at hj
      rw [Finset.mem_Icc]
      have hjM : j ≠ M := by
        intro h
        apply hj.2
        rw [h]
        exact hMA
      omega
    have hJne : J.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hJe
      have hc : M = n + k := by
        rw [hJe, Finset.card_empty] at hcardJ; omega
      apply hne
      rw [hAJ, hJe, Finset.sdiff_empty, hc]
    have hbound : 5 * M ≤ 2 ^ (k + 2) + 6 := core_bound k n M J hk hn hJsub hcardJ hJne hid
    refine ⟨fun a ha => ?_, fun ⟨a, ha, ha5⟩ => ?_⟩
    · have := hle a ha
      omega
    · have h5 : 5 * M = 2 ^ (k + 2) + 6 := by
        have := hle a ha
        omega
      obtain ⟨hk4, hJM⟩ := core_eq k n M J hk hn hJsub hcardJ hJne hid h5
      refine ⟨hk4, ?_⟩
      have hc : M = n + k + 1 := by
        rw [hJM, Finset.card_singleton] at hcardJ; omega
      have h2 : M - 2 = n + k - 1 := by omega
      rw [hAJ, hJM, Finset.sdiff_singleton_eq_erase, h2, hc]
  · obtain ⟨n, hn, hn5⟩ := exists_n k hk h4
    have hmem : n + k + 1 ∈ (Finset.Icc (n + 1) (n + k + 1)).erase (n + k - 1) := by
      rw [Finset.mem_erase, Finset.mem_Icc]
      omega
    have hcardS := special_card n k (by omega)
    have hsumS := special_sum n k (by omega) hn5
    have hposS : ∀ a ∈ (Finset.Icc (n + 1) (n + k + 1)).erase (n + k - 1), 0 < a := by
      intro a ha
      rw [Finset.mem_erase, Finset.mem_Icc] at ha
      omega
    have hneS : (Finset.Icc (n + 1) (n + k + 1)).erase (n + k - 1)
        ≠ Finset.Icc (n + 1) (n + k) := by
      intro hA
      rw [hA, Finset.mem_Icc] at hmem
      omega
    exact ⟨n, _, hn, hcardS, hposS, hsumS, hneS, n + k + 1, hmem, hn5⟩

end SolvedConjectures.TuzNonconsecutive
