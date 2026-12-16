import Mathlib

namespace SolvedConjectures.TuzLastIndex

/-- Tengely–Ulas–Zygadło, the largest index in a solution of the Erdős–Graham equation.

Source: Cinna Davis, solved-conjectures, `results/tengely-ulas-zygadlo/PROOF.md`, Section 3,
first sentence of the theorem (commit ed71428). No Lean proof there.

The equation is n / 2^n = Σ_{a ∈ A} a / 2^a, where n is a positive integer and A is a set of k ≥ 2
positive integers (the a₁ < ⋯ < a_k of the source). The claim: the largest index M = a_k is at most
2^(k+1) − 2, only the consecutive solution A = {n + 1, …, n + k} reaches it, and it is reached
(by that solution with n = 2^(k+1) − k − 2).

The first part is stated for every solution: every member of A is at most 2^(k+1) − 2, and if
2^(k+1) − 2 itself is in A, then A is the consecutive block after n. -/
lemma sum_Icc_div_pow (n k : ℕ) :
    ∑ a ∈ Finset.Icc (n + 1) (n + k), (a : ℚ) / 2 ^ a
      = ((n : ℚ) + 2) / 2 ^ n - ((n : ℚ) + k + 2) / 2 ^ (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by ring,
      Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring
lemma consec_solution (k : ℕ) (hk : 2 ≤ k) :
    0 < 2 ^ (k + 1) - k - 2 ∧
      ((2 ^ (k + 1) - k - 2 : ℕ) : ℚ) / 2 ^ (2 ^ (k + 1) - k - 2)
        = ∑ a ∈ Finset.Icc (2 ^ (k + 1) - k - 2 + 1) (2 ^ (k + 1) - k - 2 + k),
            (a : ℚ) / 2 ^ a := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ (k + 1) - k - 2 := ⟨_, rfl⟩
  rw [← hn]
  have hnk : n + k + 2 = 2 ^ (k + 1) := by omega
  refine ⟨by omega, ?_⟩
  rw [sum_Icc_div_pow]
  have h4 : ((n : ℚ) + k + 2) = 2 * 2 ^ k := by
    have h5 : ((n + k + 2 : ℕ) : ℚ) = ((2 ^ (k + 1) : ℕ) : ℚ) := by rw [hnk]
    push_cast at h5
    rw [h5]
    ring
  rw [h4, pow_add]
  field_simp
  ring
lemma mem_gt (n : ℕ) (A : Finset ℕ) (hn : 0 < n) (hcard : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a)
    (heq : (n : ℚ) / 2 ^ n = ∑ a ∈ A, (a : ℚ) / 2 ^ a) :
    ∀ a ∈ A, n < a := by
  intro a ha
  by_contra h
  have han : a ≤ n := not_lt.mp h
  have key : ∀ m, a ≤ m → (m : ℚ) / 2 ^ m ≤ (a : ℚ) / 2 ^ a := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_refl _
    | succ m hm ih =>
      have hm1 : (1 : ℚ) ≤ m := by
        exact_mod_cast le_trans (hpos a ha) hm
      refine le_trans ?_ ih
      push_cast
      rw [pow_succ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hm1) (pow_pos (two_pos : (0:ℚ) < 2) m).le]
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a
  have hsub : ({a, b} : Finset ℕ) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hle : ∑ x ∈ ({a, b} : Finset ℕ), (x : ℚ) / 2 ^ x ≤ ∑ x ∈ A, (x : ℚ) / 2 ^ x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
  rw [Finset.sum_pair (Ne.symm hba)] at hle
  have hbpos : (0 : ℚ) < (b : ℚ) / 2 ^ b := by
    have : (0 : ℚ) < b := by exact_mod_cast hpos b hb
    positivity
  have := key n han
  linarith
lemma tail_bound (k m t : ℕ) (A : Finset ℕ) (ht : 1 ≤ t) (hcard : A.card = k)
    (hgt : ∀ a ∈ A, m < a)
    (heq : (t : ℚ) / 2 ^ m = ∑ a ∈ A, (a : ℚ) / 2 ^ a) :
    ∀ a ∈ A, (a : ℤ) + 2 ≤ 2 ^ k * ((m : ℤ) + 2 - t) := by
  have hp : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have aux : ∀ k : ℕ, ∀ (m : ℕ) (t : ℤ) (A : Finset ℕ), A.card = k →
      (∀ a ∈ A, m < a) → ((t : ℚ) / 2 ^ m = ∑ a ∈ A, (a : ℚ) / 2 ^ a) →
      (∀ a ∈ A, (a : ℤ) + 2 ≤ 2 ^ k * ((m : ℤ) + 2 - t)) ∧
        ((m : ℤ) + 2 ≤ 2 ^ k * ((m : ℤ) + 2 - t)) := by
    intro k
    induction k with
    | zero =>
      intro m t A hA hgt heq
      have hA0 : A = ∅ := Finset.card_eq_zero.mp hA
      subst hA0
      have h2 : (t : ℚ) = 0 := by
        have := heq
        simp at this
        exact_mod_cast this
      have h3 : t = 0 := by exact_mod_cast h2
      subst h3
      constructor
      · simp
      · simp
    | succ k ih =>
      intro m t A hA hgt heq
      have hne : A.Nonempty := by rw [← Finset.card_pos]; omega
      obtain ⟨a1, ha1, hmin⟩ : ∃ a1 ∈ A, ∀ a ∈ A, a1 ≤ a :=
        ⟨A.min' hne, Finset.min'_mem _ _, fun a ha => Finset.min'_le _ _ ha⟩
      obtain ⟨e, he⟩ : ∃ e, a1 = m + e + 1 := Nat.exists_eq_add_of_lt (hgt a1 ha1)
      subst he
      have hcard' : (A.erase (m + e + 1)).card = k := by
        rw [Finset.card_erase_of_mem ha1]; omega
      have hsum : ∑ a ∈ A.erase (m + e + 1), (a : ℚ) / 2 ^ a
          = (t : ℚ) / 2 ^ m - ((m + e + 1 : ℕ) : ℚ) / 2 ^ (m + e + 1) := by
        have : ((m + e + 1 : ℕ) : ℚ) / 2 ^ (m + e + 1)
            + ∑ a ∈ A.erase (m + e + 1), (a : ℚ) / 2 ^ a
            = ∑ a ∈ A, (a : ℚ) / 2 ^ a := Finset.add_sum_erase A (fun a => (a : ℚ) / 2 ^ a) ha1
        linarith
      have h2pow : (2 : ℚ) ^ (m + e + 1) = 2 ^ m * 2 ^ (e + 1) := by ring
      have heq' : (((t * 2 ^ (e + 1) - ((m + e + 1 : ℕ) : ℤ) : ℤ) : ℚ)) / 2 ^ (m + e + 1)
          = ∑ a ∈ A.erase (m + e + 1), (a : ℚ) / 2 ^ a := by
        rw [hsum]; push_cast; rw [h2pow]; field_simp <;> ring
      have hpos : (0 : ℚ) < ∑ a ∈ A, (a : ℚ) / 2 ^ a :=
        Finset.sum_pos (fun i hi => div_pos
          (by exact_mod_cast (by have := hmin i hi; omega : 0 < i)) (by positivity)) hne
      have htq : (0 : ℚ) < t := by
        by_contra h
        push_neg at h
        have : (t : ℚ) / 2 ^ m ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by positivity)
        linarith
      have ht1 : 1 ≤ t := by
        have : 0 < t := by exact_mod_cast htq
        omega
      obtain ⟨h1, h2⟩ := ih (m + e + 1) (t * 2 ^ (e + 1) - ((m + e + 1 : ℕ) : ℤ))
        (A.erase (m + e + 1)) hcard'
        (fun a ha => by
          obtain ⟨hne', haA⟩ := Finset.mem_erase.mp ha
          have := hmin a haA
          omega) heq'
      have hX : (e : ℤ) + 1 ≤ 2 ^ e := by exact_mod_cast hp e
      have hpow2 : (2 : ℤ) ^ (e + 1) = 2 * 2 ^ e := by ring
      have hP : (0 : ℤ) ≤ (t - 1) * (2 ^ (e + 1) - 2) :=
        mul_nonneg (by omega) (by rw [hpow2]; linarith)
      have he0 : (0 : ℤ) ≤ e := by positivity
      have hs : ((m + e + 1 : ℕ) : ℤ) + 2 - (t * 2 ^ (e + 1) - ((m + e + 1 : ℕ) : ℤ))
          ≤ 2 * ((m : ℤ) + 2 - t) := by
        push_cast
        nlinarith [hP, hX, hpow2]
      have hmul := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℤ) ≤ 2 ^ k)
      push_cast at h2 hmul
      constructor
      · intro a ha
        by_cases hb : a = m + e + 1
        · subst hb
          rw [pow_succ]
          push_cast at h2 ⊢
          nlinarith [hmul, h2]
        · have := h1 a (Finset.mem_erase.mpr ⟨hb, ha⟩)
          push_cast at this
          rw [pow_succ]
          nlinarith [hmul, this]
      · rw [pow_succ]
        push_cast at h2 ⊢
        nlinarith [hmul, h2, he0]
  have := (aux k m (t : ℤ) A hcard hgt (by rw [Int.cast_natCast]; exact heq)).1
  exact this
lemma tail_eq (k m t : ℕ) (A : Finset ℕ) (ht : 1 ≤ t) (hmt : 2 ≤ t ∨ 3 ≤ m)
    (hcard : A.card = k) (hgt : ∀ a ∈ A, m < a)
    (heq : (t : ℚ) / 2 ^ m = ∑ a ∈ A, (a : ℚ) / 2 ^ a)
    (a : ℕ) (ha : a ∈ A) (hext : (a : ℤ) + 2 = 2 ^ k * ((m : ℤ) + 2 - t)) :
    A = Finset.Icc (m + 1) (m + k) := by
  have pow2 : ∀ d : ℕ, 1 ≤ d → 2 * d ≤ 2 ^ d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have pow3 : ∀ d : ℕ, 3 ≤ d → 2 * d + 2 ≤ 2 ^ d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have aux : ∀ (t m d : ℕ), 1 ≤ t → 1 ≤ d → (2 ≤ t ∨ 3 ≤ m) →
      (t : ℤ) * (2 ^ d - 2) = 2 * d - 2 → (d = 2 → m ≤ 2) → d = 1 := by
    intro t m d ht hd hmt h h2
    by_contra hne
    rcases Nat.lt_or_ge d 3 with h3 | h3
    · have hd2 : d = 2 := by omega
      have hm2 := h2 hd2
      have h4 : (2:ℤ) ^ d = 4 := by rw [hd2]; norm_num
      rw [h4] at h
      omega
    · have h5 := pow3 d h3
      have h' : (2 * d + 2 : ℤ) ≤ 2 ^ d := by exact_mod_cast h5
      have ht' : (1:ℤ) ≤ t := by exact_mod_cast ht
      have hd0 : (0:ℤ) ≤ d := by positivity
      nlinarith [mul_nonneg (sub_nonneg.2 ht') (by linarith : (0:ℤ) ≤ 2 ^ d - 2)]
  induction k generalizing m t A a with
  | zero =>
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    simp at ha
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard
      have hax : a = x := by rw [hx] at ha; simpa using ha
      have hxm : m < x := hgt x (by rw [hx]; simp)
      rw [hx, Finset.sum_singleton] at heq
      rw [hax] at hext
      rw [hx]
      obtain ⟨d, hd⟩ : ∃ d, x = m + d := ⟨x - m, by omega⟩
      have hd1 : 1 ≤ d := by omega
      have h1 : (t:ℚ) * 2 ^ d = m + d := by
        have e : (t:ℚ) / 2 ^ m * (2 ^ m * 2 ^ d) = (x:ℚ) / 2 ^ x * (2 ^ m * 2 ^ d) := by
          rw [heq]
        have l : (t:ℚ) / 2 ^ m * (2 ^ m * 2 ^ d) = t * 2 ^ d := by field_simp
        have r : (x:ℚ) / 2 ^ x * (2 ^ m * 2 ^ d) = m + d := by
          rw [hd, ← pow_add]; push_cast; field_simp
        exact l.symm.trans (e.trans r)
      have h1z : (t:ℤ) * 2 ^ d = m + d := by exact_mod_cast h1
      have hxz : (x:ℤ) = m + d := by exact_mod_cast hd
      have hext2 : (x:ℤ) + 2 = 2 * ((m:ℤ) + 2 - t) := by
        have h := hext
        norm_num at h
        linarith
      have h3 : (t:ℤ) * (2 ^ d - 2) = 2 * d - 2 := by nlinarith [h1z, hext2, hxz]
      have hd1' : d = 1 := by
        refine aux t m d ht hd1 hmt h3 ?_
        intro hd2
        have h4 : (2:ℤ) ^ d = 4 := by rw [hd2]; norm_num
        rw [h4] at h3
        omega
      ext y
      simp only [Finset.mem_singleton, Finset.mem_Icc]
      omega
    · have hne : A.Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨a1, ha1A, hmin⟩ : ∃ a1 ∈ A, ∀ b ∈ A, a1 ≤ b :=
        ⟨A.min' hne, Finset.min'_mem A hne, fun b hb => Finset.min'_le A b hb⟩
      have hma1 : m < a1 := hgt a1 ha1A
      have hcard' : (A.erase a1).card = k := by
        simp [Finset.card_erase_of_mem ha1A, hcard]
      have hgt' : ∀ b ∈ A.erase a1, a1 < b := by
        intro b hb
        rw [Finset.mem_erase] at hb
        exact lt_of_le_of_ne (hmin b hb.2) (Ne.symm hb.1)
      have hne' : (A.erase a1).Nonempty := by
        rw [← Finset.card_pos, hcard']; exact hk
      obtain ⟨d, hd⟩ : ∃ d, a1 = m + d := ⟨a1 - m, by omega⟩
      have hd1 : 1 ≤ d := by omega
      have hd1z : (1:ℤ) ≤ d := by exact_mod_cast hd1
      have hdz : (a1:ℤ) = m + d := by exact_mod_cast hd
      have hsum : (a1:ℚ) / 2 ^ a1 + ∑ b ∈ A.erase a1, (b:ℚ) / 2 ^ b
          = ∑ b ∈ A, (b:ℚ) / 2 ^ b :=
        Finset.add_sum_erase A (fun b => (b:ℚ) / 2 ^ b) ha1A
      have hSpos : 0 < ∑ b ∈ A.erase a1, (b:ℚ) / 2 ^ b := by
        refine Finset.sum_pos (fun b hb => ?_) hne'
        have hb0 : 0 < b := by have := hgt' b hb; omega
        exact div_pos (by exact_mod_cast hb0) (by positivity)
      generalize hS : ∑ b ∈ A.erase a1, (b:ℚ) / 2 ^ b = S at hsum hSpos
      have hpow : (2:ℚ) ^ a1 = 2 ^ m * 2 ^ d := by rw [hd, pow_add]
      have e : (t:ℚ) / 2 ^ m = a1 / 2 ^ a1 + S := heq.trans hsum.symm
      have p1 : (t:ℚ) / 2 ^ m * 2 ^ a1 = t * 2 ^ d := by rw [hpow]; field_simp
      have p2 : ((a1:ℚ) / 2 ^ a1 + S) * 2 ^ a1 = a1 + S * 2 ^ a1 := by field_simp
      have h1 : (t:ℚ) * 2 ^ d = a1 + S * 2 ^ a1 := by rw [← p1, e, p2]
      have hTpos : (0:ℚ) < t * 2 ^ d - a1 := by
        have := mul_pos hSpos (by positivity : (0:ℚ) < 2 ^ a1)
        linarith
      have hlt : a1 < t * 2 ^ d := by
        have : (a1:ℚ) < (t:ℚ) * 2 ^ d := by linarith
        exact_mod_cast this
      obtain ⟨t', ht'⟩ : ∃ t', t' = t * 2 ^ d - a1 := ⟨_, rfl⟩
      have ht'1 : 1 ≤ t' := by omega
      have ht'z : (t':ℤ) = t * 2 ^ d - a1 := by
        rw [ht']; push_cast [Nat.cast_sub hlt.le]; try ring
      have ht'q : (t':ℚ) = S * 2 ^ a1 := by
        rw [ht']; push_cast [Nat.cast_sub hlt.le]; linarith
      have heq' : (t':ℚ) / 2 ^ a1 = ∑ b ∈ A.erase a1, (b:ℚ) / 2 ^ b := by
        rw [hS, ht'q]; field_simp
      have htb := tail_bound k a1 t' (A.erase a1) ht'1 hcard' hgt' heq'
      have ht1z : (1:ℤ) ≤ t := by exact_mod_cast ht
      have hP : (2 * d : ℤ) ≤ 2 ^ d := by exact_mod_cast pow2 d hd1
      have hP2 : (2:ℤ) ≤ 2 ^ d := by linarith
      have H : (a1:ℤ) + 2 - t' ≤ 2 * ((m:ℤ) + 2 - t) := by
        nlinarith [mul_nonneg (sub_nonneg.2 ht1z) (sub_nonneg.2 hP2)]
      obtain ⟨b, hb⟩ := hne'
      have hb1 := htb b hb
      have hbgt := hgt' b hb
      have hXH : (2:ℤ) ^ k * ((a1:ℤ) + 2 - t') ≤ 2 ^ k * (2 * ((m:ℤ) + 2 - t)) :=
        mul_le_mul_of_nonneg_left H (by positivity)
      have hext1 : (a:ℤ) + 2 = 2 ^ k * (2 * ((m:ℤ) + 2 - t)) := by
        rw [hext]; ring
      have ha_ne : a ≠ a1 := by
        intro h
        have h2 : (b:ℤ) ≤ a := by linarith
        omega
      have haA' : a ∈ A.erase a1 := Finset.mem_erase.2 ⟨ha_ne, ha⟩
      have ha1b := htb a haA'
      have hEq : (2:ℤ) ^ k * ((a1:ℤ) + 2 - t') = 2 ^ k * (2 * ((m:ℤ) + 2 - t)) :=
        le_antisymm hXH (by linarith)
      have hq : (a1:ℤ) + 2 - t' = 2 * ((m:ℤ) + 2 - t) :=
        mul_left_cancel₀ (by positivity) hEq
      have h3 : (t:ℤ) * (2 ^ d - 2) = 2 * d - 2 := by nlinarith [hq, ht'z, hdz]
      have hd1' : d = 1 := by
        refine aux t m d ht hd1 hmt h3 ?_
        intro hd2
        have h4 : (2:ℤ) ^ d = 4 := by rw [hd2]; norm_num
        rw [h4] at h3 ht'z
        omega
      have h2d : (2:ℤ) ^ d = 2 := by rw [hd1']; norm_num
      have hmt' : 2 ≤ t' ∨ 3 ≤ a1 := by
        rw [h2d] at ht'z
        omega
      have hext' : (a:ℤ) + 2 = 2 ^ k * ((a1:ℤ) + 2 - t') := hext1.trans hEq.symm
      have hres := ih a1 t' (A.erase a1) ht'1 hmt' hcard' hgt' heq' a haA' hext'
      have hA : A = insert a1 (A.erase a1) := (Finset.insert_erase ha1A).symm
      rw [hA, hres]
      ext y
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
lemma n_one_case (k n : ℕ) (A : Finset ℕ) (hk : 2 ≤ k) (hn : n = 1) (hcard : A.card = k)
    (hgt : ∀ a ∈ A, n < a)
    (heq : (n : ℚ) / 2 ^ n = ∑ a ∈ A, (a : ℚ) / 2 ^ a) :
    2 ^ (k + 1) - 2 ∉ A := by
  subst hn
  have h2 : 2 ∉ A := by
    intro h2
    have hsum := Finset.add_sum_erase A (fun a => (a:ℚ)/2^a) h2
    have hne : (A.erase 2).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem h2]; omega
    have hpos : 0 < ∑ a ∈ A.erase 2, (a:ℚ)/2^a := by
      apply Finset.sum_pos _ hne
      intro a ha
      have h1 : 1 < a := hgt a (Finset.mem_of_mem_erase ha)
      have : (0:ℚ) < a := by exact_mod_cast (by omega : 0 < a)
      positivity
    have e1 : ((2:ℕ):ℚ)/2^2 = 1/2 := by norm_num
    have e2 : ((1:ℕ):ℚ)/2^1 = 1/2 := by norm_num
    linarith
  have hgt2 : ∀ a ∈ A, 2 < a := by
    intro a ha
    have h1 := hgt a ha
    have : a ≠ 2 := by
      intro h
      subst h
      exact h2 ha
    omega
  have heq' : ((2:ℕ):ℚ)/2^2 = ∑ a ∈ A, (a : ℚ) / 2 ^ a := by
    rw [← heq]; norm_num
  have hp : 2 ≤ 2^(k+1) := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^(k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : ∀ j, 2 ≤ j → j+4 < 2^(j+1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih => rw [pow_succ]; linarith
  intro hmem
  have hext : ((2^(k+1)-2 : ℕ) : ℤ) + 2 = 2^k * (((2:ℕ):ℤ) + 2 - ((2:ℕ):ℤ)) := by
    have : ((2^(k+1)-2 : ℕ):ℤ) = 2^(k+1) - 2 := by
      rw [Nat.cast_sub hp]; push_cast; ring
    rw [this]; push_cast; ring
  have hb := tail_eq k 2 2 A (by norm_num) (Or.inl le_rfl) hcard hgt2 heq' _ hmem hext
  rw [hb, sum_Icc_div_pow] at heq'
  have h4 : (2:ℚ)^(2+k) = 4*2^k := by rw [pow_add]; norm_num
  rw [h4] at heq'
  push_cast at heq'
  have hx : (0:ℚ) < 2^k := by positivity
  have h5 : ((k:ℚ)+4) < 2*2^k := by
    have h6 := hlt k hk
    have h7 : ((k+4:ℕ):ℚ) < ((2^(k+1):ℕ):ℚ) := by exact_mod_cast h6
    push_cast at h7
    rw [pow_succ] at h7
    linarith
  have h8 : (2 + (k:ℚ) + 2)/(4*2^k) = 1/2 := by linarith
  rw [div_eq_iff (by positivity)] at h8
  linarith

theorem tuz_last_index (k : ℕ) (hk : 2 ≤ k) :
    (∀ (n : ℕ) (A : Finset ℕ), 0 < n → A.card = k → (∀ a ∈ A, 0 < a) →
        (n : ℚ) / 2 ^ n = ∑ a ∈ A, (a : ℚ) / 2 ^ a →
        (∀ a ∈ A, a ≤ 2 ^ (k + 1) - 2) ∧
          (2 ^ (k + 1) - 2 ∈ A → A = Finset.Icc (n + 1) (n + k))) ∧
    ∃ (n : ℕ) (A : Finset ℕ), 0 < n ∧ A.card = k ∧ (∀ a ∈ A, 0 < a) ∧
      (n : ℚ) / 2 ^ n = ∑ a ∈ A, (a : ℚ) / 2 ^ a ∧ 2 ^ (k + 1) - 2 ∈ A := by
  refine ⟨?_, ?_⟩
  · intro n A hn hcard hpos heq
    have hgt : ∀ a ∈ A, n < a := mem_gt n A hn (by omega) hpos heq
    have hb := tail_bound k n n A (by omega) hcard hgt heq
    have hp : (2 : ℤ) ^ k * ((n : ℤ) + 2 - (n : ℤ)) = 2 ^ (k + 1) := by ring
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨fun a ha => ?_, fun hM => ?_⟩
    · have h1 := hb a ha
      rw [hp] at h1
      have hb' : (a : ℤ) + 2 ≤ ((2 ^ (k + 1) : ℕ) : ℤ) := by push_cast; exact h1
      generalize 2 ^ (k + 1) = N at hb' h2 ⊢
      omega
    · rcases Nat.lt_or_ge n 2 with h | h
      · exact absurd hM (n_one_case k n A hk (by omega) hcard hgt heq)
      · exact tail_eq k n n A (by omega) (Or.inl h) hcard hgt heq _ hM
          (by rw [hp, Nat.cast_sub h2]; push_cast; ring)
  · obtain ⟨hn, hsum⟩ := consec_solution k hk
    refine ⟨2 ^ (k + 1) - k - 2,
      Finset.Icc (2 ^ (k + 1) - k - 2 + 1) (2 ^ (k + 1) - k - 2 + k),
      hn, ?_, ?_, hsum, ?_⟩
    · rw [Nat.card_Icc]
      generalize 2 ^ (k + 1) = N
      omega
    · intro a ha
      rw [Finset.mem_Icc] at ha
      omega
    · rw [Finset.mem_Icc]
      generalize 2 ^ (k + 1) = N at hn ⊢
      omega

end SolvedConjectures.TuzLastIndex
