import Mathlib

namespace SolvedConjectures.EventualComplements

/-! # `block_split` (eventual additive complements), split into small lemmas

Source: Cinna Davis, solved-conjectures, `results/eventual-additive-complements/PROOF.md`
(commit ed71428), Sections 1–4. The statement of `ec_block_split` (= `block_split`) is unchanged.

Setting: A, B infinite sets of naturals, every n ≥ m has exactly one representation a + b with
a ∈ A, b ∈ B. Notation in the docstrings: A(n) = (A ∩ Iic n).ncard, B(n) likewise.
"x < y consecutive in B" means x, y ∈ B, x < y and no element of B lies strictly between them.
"y has a gap of more than G below it" means y ∈ B and every z ∈ B with z < y has z + G < y
(this holds vacuously when y is the least element of B).

Plan (source section in brackets):
* counting: A(u)·B(v) ≤ u + v + 1 + E, hence B(v) = o(v), A(u) = o(u)            [§1, (1)]
* repeated cross sums only among elements < m (Zhang)                             [§1]
* "bad pairs" (s, b): b ∈ B below y and a + b = s + c with c ∈ B, c ≥ y;
  at most m of them for each s, and only for s within m of some element of B;
  so at most 2m²·B(hi + m) of them with m ≤ s ≤ hi                                [§1, (2)]
* many neighbours above every y with a big gap below it                           [§2, (3)]
* every element of B has P elements of B within a fixed distance h                [§2, (4)]
* no representation inside the gap                                               [§3, (5)]
* a "record" gap exists beyond every N; at its right end y, take n = y - 1          [§4]
* reduction to 0 ∈ B by translating B                                            [§1]
-/

/-- (1) of the source. Every pair (a, b) with a ≤ u, b ≤ v has a + b ≤ u + v. Pairs with
a + b ≥ m are determined by their sum (uniqueness), so there are at most u + v + 1 of them;
pairs with a + b < m lie in `range m ×ˢ range m`. Take E = m * m. -/
lemma ec_sum_count (A B : Set ℕ) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    ∃ E : ℕ, ∀ u v : ℕ,
      (A ∩ Set.Iic u).ncard * (B ∩ Set.Iic v).ncard ≤ u + v + 1 + E := by
  refine ⟨m * m, fun u v => ?_⟩
  have hPfin : ((A ∩ Set.Iic u) ×ˢ (B ∩ Set.Iic v)).Finite :=
    ((Set.finite_Iic u).subset Set.inter_subset_right).prod
      ((Set.finite_Iic v).subset Set.inter_subset_right)
  rw [← Set.ncard_prod]
  have hUfin : {p : ℕ × ℕ | p ∈ (A ∩ Set.Iic u) ×ˢ (B ∩ Set.Iic v) ∧ m ≤ p.1 + p.2}.Finite := hPfin.subset (fun p hp => hp.1)
  have hsub : (A ∩ Set.Iic u) ×ˢ (B ∩ Set.Iic v) ⊆
      (↑(Finset.range m ×ˢ Finset.range m) : Set (ℕ × ℕ)) ∪ {p : ℕ × ℕ | p ∈ (A ∩ Set.Iic u) ×ˢ (B ∩ Set.Iic v) ∧ m ≤ p.1 + p.2} := by
    intro p hp
    by_cases hm : m ≤ p.1 + p.2
    · exact Or.inr ⟨hp, hm⟩
    · left
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      omega
  have hU : {p : ℕ × ℕ | p ∈ (A ∩ Set.Iic u) ×ˢ (B ∩ Set.Iic v) ∧ m ≤ p.1 + p.2}.ncard ≤ u + v + 1 := by
    have := Set.ncard_le_ncard_of_injOn (s := {p : ℕ × ℕ | p ∈ (A ∩ Set.Iic u) ×ˢ (B ∩ Set.Iic v) ∧ m ≤ p.1 + p.2})
      (t := (↑(Finset.range (u + v + 1)) : Set ℕ)) (fun p => p.1 + p.2) ?_ ?_
      (Finset.finite_toSet _)
    · rw [Set.ncard_coe_finset, Finset.card_range] at this
      exact this
    · rintro p ⟨hp, _⟩
      simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_Iic] at hp
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · rintro p ⟨hp, hm⟩ q ⟨hq, _⟩ hpq
      simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_Iic] at hp hq
      have hpq' : p.1 + p.2 = q.1 + q.2 := hpq
      obtain ⟨r, _, hr⟩ := huniq (p.1 + p.2) hm
      have h1 := hr p ⟨hp.1.1, hp.2.1, rfl⟩
      have h2 := hr q ⟨hq.1.1, hq.2.1, hpq'.symm⟩
      rw [h1, h2]
  have hT : (↑(Finset.range m ×ˢ Finset.range m) : Set (ℕ × ℕ)).ncard = m * m := by
    rw [Set.ncard_coe_finset]
    simp
  calc _ ≤ ((↑(Finset.range m ×ˢ Finset.range m) : Set (ℕ × ℕ)) ∪ {p : ℕ × ℕ | p ∈ (A ∩ Set.Iic u) ×ˢ (B ∩ Set.Iic v) ∧ m ≤ p.1 + p.2}).ncard :=
        Set.ncard_le_ncard hsub ((Finset.finite_toSet _).union hUfin)
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ u + v + 1 + m * m := by omega

/-- An infinite set of naturals has at least k elements up to some u: take a finite subset of
size k (`Set.Infinite.exists_subset_ncard_eq`) and let u be a bound for it. -/
lemma ec_ncard_unbounded (S : Set ℕ) (hS : S.Infinite) (k : ℕ) :
    ∃ u : ℕ, k ≤ (S ∩ Set.Iic u).ncard := by
  obtain ⟨t, hts, htc⟩ := hS.exists_subset_card_eq k
  refine ⟨t.sup id, ?_⟩
  have hsub : (↑t : Set ℕ) ⊆ S ∩ Set.Iic (t.sup id) := fun x hx =>
    ⟨hts hx, Set.mem_Iic.mpr (Finset.le_sup (f := id) hx)⟩
  calc k = (↑t : Set ℕ).ncard := by rw [Set.ncard_coe_finset, htc]
    _ ≤ _ := Set.ncard_le_ncard hsub ((Set.finite_Iic _).subset Set.inter_subset_right)

/-- B(v) = o(v). Take E from `ec_sum_count` and u with 2k ≤ A(u) (`ec_ncard_unbounded`);
for v ≥ u + 1 + E: 2k·B(v) ≤ A(u)·B(v) ≤ u + v + 1 + E ≤ 2v. -/
lemma ec_density_B (A B : Set ℕ) (hA : A.Infinite) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    ∀ k : ℕ, ∃ V : ℕ, ∀ v ≥ V, k * (B ∩ Set.Iic v).ncard ≤ v := by
  intro k
  obtain ⟨E, hE⟩ := ec_sum_count A B m huniq
  obtain ⟨u, hu⟩ := ec_ncard_unbounded A hA (2 * k)
  refine ⟨u + 1 + E, fun v hv => ?_⟩
  have h1 := hE u v
  have h2 : 2 * k * (B ∩ Set.Iic v).ncard
      ≤ (A ∩ Set.Iic u).ncard * (B ∩ Set.Iic v).ncard := Nat.mul_le_mul hu le_rfl
  have h3 : 2 * k * (B ∩ Set.Iic v).ncard = 2 * (k * (B ∩ Set.Iic v).ncard) := by ring
  omega

/-- A(u) = o(u). Same as `ec_density_B` with the roles of A and B exchanged: take v with
2k ≤ B(v); for u ≥ v + 1 + E: 2k·A(u) ≤ A(u)·B(v) ≤ u + v + 1 + E ≤ 2u. -/
lemma ec_density_A (A B : Set ℕ) (hB : B.Infinite) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    ∀ k : ℕ, ∃ U : ℕ, ∀ u ≥ U, k * (A ∩ Set.Iic u).ncard ≤ u := by
  intro k
  obtain ⟨E, hE⟩ := ec_sum_count A B m huniq
  obtain ⟨v, hv⟩ := ec_ncard_unbounded B hB (2 * k)
  refine ⟨v + 1 + E, fun u hu => ?_⟩
  have h1 := hE u v
  have h2 : (A ∩ Set.Iic u).ncard * (2 * k)
      ≤ (A ∩ Set.Iic u).ncard * (B ∩ Set.Iic v).ncard := Nat.mul_le_mul le_rfl hv
  have h3 : (A ∩ Set.Iic u).ncard * (2 * k) = 2 * (k * (A ∩ Set.Iic u).ncard) := by ring
  omega

/-- Zhang's observation. If a₁ + b₂ = a₂ + b₁ ≥ m, uniqueness gives (a₁, b₂) = (a₂, b₁), so
a₁ = a₂. Hence a₁ ≠ a₂ forces a₁ + b₂ < m. -/
lemma ec_zhang (A B : Set ℕ) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n)
    (a₁ a₂ b₁ b₂ : ℕ) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (h : a₁ + b₂ = a₂ + b₁) (hne : a₁ ≠ a₂) : a₁ + b₂ < m := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨p, -, huq⟩ := huniq (a₁ + b₂) hlt
  have e1 := huq (a₁, b₂) ⟨ha₁, hb₂, rfl⟩
  have e2 := huq (a₂, b₁) ⟨ha₂, hb₁, h.symm⟩
  exact hne (congrArg Prod.fst (e1.trans e2.symm))

/-- Two "hits" of the same b from different c's. From a₁ + b = s + c₁ and a₂ + b = s + c₂ we get
a₁ + c₂ = a₂ + c₁, and a₁ ≠ a₂ (else c₁ = c₂). `ec_zhang` twice gives a₁ + c₂ < m and
a₂ + c₁ < m, so c₁, c₂, a₁ < m. Then b ≤ a₁ + b = s + c₁ < s + m and
s ≤ s + c₁ = a₁ + b < m + b. -/
lemma ec_collision_small (A B : Set ℕ) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n)
    (s b c₁ c₂ a₁ a₂ : ℕ) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb : b ∈ B) (hc₁ : c₁ ∈ B)
    (hc₂ : c₂ ∈ B) (h₁ : a₁ + b = s + c₁) (h₂ : a₂ + b = s + c₂) (hne : c₁ ≠ c₂) :
    c₁ < m ∧ c₂ < m ∧ s < b + m ∧ b < s + m := by
  have hne' : a₁ ≠ a₂ := fun e => hne (by omega)
  have z1 := ec_zhang A B m huniq a₁ a₂ c₁ c₂ ha₁ ha₂ hc₁ hc₂ (by omega) hne'
  have z2 := ec_zhang A B m huniq a₂ a₁ c₂ c₁ ha₂ ha₁ hc₂ hc₁ (by omega) (Ne.symm hne')
  omega

/-- Representations of s + c for an "old" c (c ∈ B, c < y) use an old element of B, when y has a
gap of more than G below it and m ≤ s ≤ G: s + c ≤ G + c < y, s + c ≥ m has a representation
a + b, and b ≤ s + c < y. -/
lemma ec_rep_old (A B : Set ℕ) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n)
    (y G : ℕ) (hgap : ∀ z ∈ B, z < y → z + G < y)
    (s c : ℕ) (hms : m ≤ s) (hsG : s ≤ G) (hc : c ∈ B) (hcy : c < y) :
    ∃ a ∈ A, ∃ b ∈ B, b < y ∧ a + b = s + c := by
  obtain ⟨p, ⟨hpa, hpb, hps⟩, -⟩ := huniq (s + c) (by omega)
  have := hgap c hc hcy
  exact ⟨p.1, hpa, p.2, hpb, by omega, hps⟩

/-- A bad b is never hit from an old c'. Suppose a + b = s + c with c ≥ y and a' + b = s + c'
with c' < y. Then a' + c = a + c' and c ≠ c', so a' ≠ a; `ec_zhang` gives a' + c < m, hence
c < m ≤ y ≤ c, a contradiction. -/
lemma ec_bad_not_hit (A B : Set ℕ) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n)
    (y s a b c a' c' : ℕ) (hmy : m ≤ y) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ B) (hyc : y ≤ c)
    (h : a + b = s + c) (ha' : a' ∈ A) (hc' : c' ∈ B) (hc'y : c' < y)
    (h' : a' + b = s + c') : False := by
  have hcc : c ≠ c' := by omega
  have hne : a' ≠ a := fun e => hcc (by omega)
  have := ec_zhang A B m huniq a' a c' c ha' ha hc' hc (by omega) hne
  omega

/-- Pigeonhole, version 1. If every c ∈ S is related to some b ∈ S and no b ∈ S is related to two
different c's, then every b ∈ S is related to some c ∈ S. (Choose f c with R c (f c); f is an
injective map S → S of a finite set, hence surjective, e.g. `Finset.surj_on_of_inj_on_of_card_le`.) -/
lemma ec_pigeon_all (S : Finset ℕ) (R : ℕ → ℕ → Prop)
    (h₁ : ∀ c ∈ S, ∃ b ∈ S, R c b)
    (h₂ : ∀ c₁ ∈ S, ∀ c₂ ∈ S, ∀ b ∈ S, R c₁ b → R c₂ b → c₁ = c₂) :
    ∀ b ∈ S, ∃ c ∈ S, R c b := by
  classical
  choose f hf hR using h₁
  intro b hb
  obtain ⟨c, hc, rfl⟩ := Finset.surj_on_of_inj_on_of_card_le f hf
    (fun c₁ c₂ hc₁ hc₂ he => h₂ c₁ hc₁ c₂ hc₂ _ (hf c₂ hc₂) (he ▸ hR c₁ hc₁) (hR c₂ hc₂))
    le_rfl b hb
  exact ⟨c, hc, hR c hc⟩

/-- Pigeonhole, version 2. If every c ∈ S is related to some b ∈ S, and two different c's related
to the same b are both < m, then at most m elements of S are related to no c ∈ S.
(Choose f c with R c (f c). f is injective on S ∩ {c ≥ m}, so the image has at least
|S ∩ {c ≥ m}| elements; the unrelated b's lie outside the image, so there are at most
|S| − |S ∩ {c ≥ m}| = |S ∩ {c < m}| ≤ m of them.) -/
lemma ec_pigeon_few (S : Finset ℕ) (m : ℕ) (R : ℕ → ℕ → Prop)
    (h₁ : ∀ c ∈ S, ∃ b ∈ S, R c b)
    (h₂ : ∀ c₁ ∈ S, ∀ c₂ ∈ S, ∀ b ∈ S, R c₁ b → R c₂ b → c₁ = c₂ ∨ (c₁ < m ∧ c₂ < m)) :
    {b : ℕ | b ∈ S ∧ ∀ c ∈ S, ¬ R c b}.ncard ≤ m := by
  classical
  set F : ℕ → ℕ := fun c => if h : c ∈ S then Classical.choose (h₁ c h) else 0 with hF
  have hFS : ∀ c ∈ S, F c ∈ S ∧ R c (F c) := fun c hc => by
    have := Classical.choose_spec (h₁ c hc)
    simp only [hF, dif_pos hc]
    exact this
  have h1 : (S.filter (fun c => m ≤ c)).card ≤ (S.filter (fun b => ∃ c ∈ S, R c b)).card := by
    apply Finset.card_le_card_of_injOn F
    · intro c hc
      simp only [Finset.mem_coe, Finset.mem_filter] at hc ⊢
      exact ⟨(hFS c hc.1).1, c, hc.1, (hFS c hc.1).2⟩
    · intro c₁ hc₁ c₂ hc₂ he
      simp only [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
      rcases h₂ c₁ hc₁.1 c₂ hc₂.1 (F c₁) (hFS c₁ hc₁.1).1 (hFS c₁ hc₁.1).2
        (he ▸ (hFS c₂ hc₂.1).2) with h | h
      · exact h
      · omega
  have h2 : (S.filter (fun c => c < m)).card ≤ m := by
    calc _ ≤ (Finset.range m).card := Finset.card_le_card (fun c hc => by
          simp only [Finset.mem_filter] at hc
          exact Finset.mem_range.mpr hc.2)
      _ = m := Finset.card_range m
  have h3 := Finset.card_filter_add_card_filter_not (s := S) (fun c => c < m)
  have h3' : S.filter (fun c => ¬ c < m) = S.filter (fun c => m ≤ c) := by
    ext c
    simp
  rw [h3'] at h3
  have h4 : {b : ℕ | b ∈ S ∧ ∀ c ∈ S, ¬ R c b} = ↑(S.filter (fun b => ¬ ∃ c ∈ S, R c b)) := by
    ext b
    simp
  have h5 := Finset.card_filter_add_card_filter_not (s := S) (fun b => ∃ c ∈ S, R c b)
  rw [h4, Set.ncard_coe_finset]
  omega

/-- A bad pair only occurs near an element of B. Suppose no b' ∈ B lies within m of s. Let S be
the old elements (B ∩ Iio y, finite) and R c b := ∃ a ∈ A, a + b = s + c. `ec_rep_old` gives h₁;
two different c's hitting the same b would put b within m of s (`ec_collision_small`), so h₂
holds; `ec_pigeon_all` makes b hit from some old c', contradicting `ec_bad_not_hit`. -/
lemma ec_bad_near (A B : Set ℕ) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n)
    (y G : ℕ) (hgap : ∀ z ∈ B, z < y → z + G < y) (hmy : m ≤ y)
    (s : ℕ) (hms : m ≤ s) (hsG : s ≤ G)
    (a b c : ℕ) (ha : a ∈ A) (hb : b ∈ B) (hby : b < y) (hc : c ∈ B) (hyc : y ≤ c)
    (h : a + b = s + c) :
    ∃ b' ∈ B, s < b' + m ∧ b' < s + m := by
  classical
  by_contra hnear
  push_neg at hnear
  have hfin : (B ∩ Set.Iio y).Finite := (Set.finite_Iio y).subset Set.inter_subset_right
  have hmemS : ∀ u, u ∈ hfin.toFinset ↔ u ∈ B ∧ u < y := fun u => by simp
  have key := ec_pigeon_all hfin.toFinset (fun c b => ∃ a ∈ A, a + b = s + c)
    (fun c hc => by
      obtain ⟨hcB, hcy⟩ := (hmemS c).1 hc
      obtain ⟨a', ha', b', hb', hb'y, he⟩ := ec_rep_old A B m huniq y G hgap s c hms hsG hcB hcy
      exact ⟨b', (hmemS b').2 ⟨hb', hb'y⟩, a', ha', he⟩)
    (fun c₁ hc₁ c₂ hc₂ b' hb' ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩ => by
      by_contra hne
      obtain ⟨-, -, h3, h4⟩ := ec_collision_small A B m huniq s b' c₁ c₂ a₁ a₂ ha₁ ha₂
        ((hmemS b').1 hb').1 ((hmemS c₁).1 hc₁).1 ((hmemS c₂).1 hc₂).1 h₁ h₂ hne
      have := hnear b' ((hmemS b').1 hb').1 h3
      omega)
  obtain ⟨c', hc', a', ha', h'⟩ := key b ((hmemS b).2 ⟨hb, hby⟩)
  exact ec_bad_not_hit A B m huniq y s a b c a' c' hmy ha hb hc hyc h ha'
    ((hmemS c').1 hc').1 ((hmemS c').1 hc').2 h'

/-- For a fixed shift s there are at most m bad b's. With S = B ∩ Iio y and
R c b := ∃ a ∈ A, a + b = s + c: h₁ is `ec_rep_old`, h₂ is `ec_collision_small`, and every bad b
is unrelated to every c ∈ S by `ec_bad_not_hit`. Apply `ec_pigeon_few`. -/
lemma ec_bad_fiber (A B : Set ℕ) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n)
    (y G : ℕ) (hgap : ∀ z ∈ B, z < y → z + G < y) (hmy : m ≤ y)
    (s : ℕ) (hms : m ≤ s) (hsG : s ≤ G) :
    {b : ℕ | b ∈ B ∧ b < y ∧ ∃ a ∈ A, ∃ c ∈ B, y ≤ c ∧ a + b = s + c}.ncard ≤ m := by
  classical
  have hfin : (B ∩ Set.Iio y).Finite := (Set.finite_Iio y).subset Set.inter_subset_right
  have hmemS : ∀ u, u ∈ hfin.toFinset ↔ u ∈ B ∧ u < y := fun u => by simp
  have hfew := ec_pigeon_few hfin.toFinset m (fun c b => ∃ a ∈ A, a + b = s + c)
    (fun c hc => by
      obtain ⟨hcB, hcy⟩ := (hmemS c).1 hc
      obtain ⟨a', ha', b', hb', hb'y, he⟩ := ec_rep_old A B m huniq y G hgap s c hms hsG hcB hcy
      exact ⟨b', (hmemS b').2 ⟨hb', hb'y⟩, a', ha', he⟩)
    (fun c₁ hc₁ c₂ hc₂ b' hb' ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩ => by
      by_cases hne : c₁ = c₂
      · exact Or.inl hne
      · obtain ⟨h3, h4, -, -⟩ := ec_collision_small A B m huniq s b' c₁ c₂ a₁ a₂ ha₁ ha₂
          ((hmemS b').1 hb').1 ((hmemS c₁).1 hc₁).1 ((hmemS c₂).1 hc₂).1 h₁ h₂ hne
        exact Or.inr ⟨h3, h4⟩)
  refine le_trans (Set.ncard_le_ncard ?_ ?_) hfew
  swap
  · exact (Finset.finite_toSet _).subset (fun b hb => hb.1)
  rintro b ⟨hb, hby, a, ha, c, hc, hyc, h⟩
  refine ⟨(hmemS b).2 ⟨hb, hby⟩, fun c' hc' ⟨a', ha', h'⟩ => ?_⟩
  exact ec_bad_not_hit A B m huniq y s a b c a' c' hmy ha hb hc hyc h ha'
    ((hmemS c').1 hc').1 ((hmemS c').1 hc').2 h'

/-- Shifts within m of an element of B. Each such s ≤ hi lies in `Set.Ico (b + 1 - m) (b + m)`
for some b ∈ B with b ≤ hi + m; each of these intervals has at most 2m elements. -/
lemma ec_near_count (B : Set ℕ) (m hi : ℕ) :
    {s : ℕ | s ≤ hi ∧ ∃ b ∈ B, s < b + m ∧ b < s + m}.ncard
      ≤ 2 * m * (B ∩ Set.Iic (hi + m)).ncard := by
  classical
  have hfB : (B ∩ Set.Iic (hi + m)).Finite := (Set.finite_Iic _).subset Set.inter_subset_right
  have hsub : {s : ℕ | s ≤ hi ∧ ∃ b ∈ B, s < b + m ∧ b < s + m} ⊆
      ↑(hfB.toFinset.biUnion (fun b => Finset.Ico (b + 1 - m) (b + m))) := by
    rintro s ⟨hs, b, hb, h1, h2⟩
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.coe_Ico, Set.mem_Ico]
    exact ⟨b, hfB.mem_toFinset.mpr ⟨hb, Set.mem_Iic.mpr (by omega)⟩, by omega, by omega⟩
  calc _ ≤ (↑(hfB.toFinset.biUnion (fun b => Finset.Ico (b + 1 - m) (b + m))) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (hfB.toFinset.biUnion (fun b => Finset.Ico (b + 1 - m) (b + m))).card :=
        Set.ncard_coe_finset _
    _ ≤ ∑ b ∈ hfB.toFinset, (Finset.Ico (b + 1 - m) (b + m)).card := Finset.card_biUnion_le
    _ ≤ ∑ b ∈ hfB.toFinset, 2 * m := Finset.sum_le_sum (fun b _ => by
        rw [Nat.card_Ico]
        omega)
    _ = 2 * m * (B ∩ Set.Iic (hi + m)).ncard := by
        rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hfB, mul_comm]

/-- Counting a set of pairs by its first coordinates: if every first coordinate lies in the
finite set T and every fibre has at most k elements, then X has at most k·|T| elements. -/
lemma ec_fiber_sum (X : Set (ℕ × ℕ)) (T : Set ℕ) (hT : T.Finite) (k : ℕ)
    (hX : ∀ p ∈ X, p.1 ∈ T) (hfin : ∀ s, {b : ℕ | (s, b) ∈ X}.Finite)
    (hfib : ∀ s, {b : ℕ | (s, b) ∈ X}.ncard ≤ k) :
    X.ncard ≤ k * T.ncard := by
  classical
  have hsub : X ⊆ ↑(hT.toFinset.biUnion (fun s => (hfin s).toFinset.image (fun b => (s, b)))) := by
    rintro ⟨s, b⟩ hp
    simp only [Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image,
      Set.Finite.coe_toFinset, Set.Finite.mem_toFinset, Prod.mk.injEq]
    exact ⟨s, hX _ hp, b, hp, rfl, rfl⟩
  calc X.ncard
      ≤ (↑(hT.toFinset.biUnion (fun s => (hfin s).toFinset.image (fun b => (s, b))))
          : Set (ℕ × ℕ)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (hT.toFinset.biUnion (fun s => (hfin s).toFinset.image (fun b => (s, b)))).card :=
        Set.ncard_coe_finset _
    _ ≤ ∑ s ∈ hT.toFinset, ((hfin s).toFinset.image (fun b => (s, b))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ s ∈ hT.toFinset, k := Finset.sum_le_sum (fun s _ => le_trans Finset.card_image_le
        (by rw [← Set.ncard_eq_toFinset_card _ (hfin s)]; exact hfib s))
    _ = k * T.ncard := by
        rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hT, mul_comm]

/-- (2) of the source, in the form used later. The set of bad pairs (s, b) with lo ≤ s ≤ hi has at
most 2m²·B(hi + m) elements. Apply `ec_fiber_sum` with k = m and
T = {s ≤ hi near B}: first coordinates are in T by `ec_bad_near`, fibres are bounded by
`ec_bad_fiber` (finite: ⊆ Iio y), and |T| ≤ 2m·B(hi + m) by `ec_near_count`. -/
lemma ec_bad_total (A B : Set ℕ) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n)
    (y G : ℕ) (hgap : ∀ z ∈ B, z < y → z + G < y) (hmy : m ≤ y)
    (lo hi : ℕ) (hlo : m ≤ lo) (hhi : hi ≤ G) :
    {p : ℕ × ℕ | lo ≤ p.1 ∧ p.1 ≤ hi ∧ p.2 ∈ B ∧ p.2 < y ∧
        ∃ a ∈ A, ∃ c ∈ B, y ≤ c ∧ a + p.2 = p.1 + c}.ncard
      ≤ 2 * m * m * (B ∩ Set.Iic (hi + m)).ncard := by
  have hT : {s : ℕ | s ≤ hi ∧ ∃ b ∈ B, s < b + m ∧ b < s + m}.Finite :=
    (Set.finite_Iic hi).subset (fun s hs => hs.1)
  have h1 := ec_fiber_sum {p : ℕ × ℕ | lo ≤ p.1 ∧ p.1 ≤ hi ∧ p.2 ∈ B ∧ p.2 < y ∧
        ∃ a ∈ A, ∃ c ∈ B, y ≤ c ∧ a + p.2 = p.1 + c}
    {s : ℕ | s ≤ hi ∧ ∃ b ∈ B, s < b + m ∧ b < s + m} hT m
    (fun p hp => by
      obtain ⟨hlo', hhi', hb, hby, a, ha, c, hc, hyc, h⟩ := hp
      exact ⟨hhi', ec_bad_near A B m huniq y G hgap hmy p.1 (by omega) (by omega) a p.2 c
        ha hb hby hc hyc h⟩)
    (fun s => (Set.finite_Iio y).subset (fun b hb => hb.2.2.2.1))
    (fun s => by
      by_cases hs : lo ≤ s ∧ s ≤ hi
      · refine le_trans (Set.ncard_le_ncard ?_ ((Set.finite_Iio y).subset ?_))
          (ec_bad_fiber A B m huniq y G hgap hmy s (by omega) (by omega))
        · rintro b ⟨-, -, hb, hby, a, ha, c, hc, hyc, h⟩
          exact ⟨hb, hby, a, ha, c, hc, hyc, h⟩
        · exact fun b hb => hb.2.1
      · have hempty : {b : ℕ | (s, b) ∈ {p : ℕ × ℕ | lo ≤ p.1 ∧ p.1 ≤ hi ∧ p.2 ∈ B ∧ p.2 < y ∧
            ∃ a ∈ A, ∃ c ∈ B, y ≤ c ∧ a + p.2 = p.1 + c}} = ∅ := by
          ext b
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          exact hs ⟨h.1, h.2.1⟩
        rw [hempty]
        simp)
  have h2 := ec_near_count B m hi
  calc _ ≤ m * {s : ℕ | s ≤ hi ∧ ∃ b ∈ B, s < b + m ∧ b < s + m}.ncard := h1
    _ ≤ m * (2 * m * (B ∩ Set.Iic (hi + m)).ncard) := Nat.mul_le_mul le_rfl h2
    _ = 2 * m * m * (B ∩ Set.Iic (hi + m)).ncard := by ring

/-- Shifts s ∈ [m, L] whose sum y + s uses an old element of B. If such an s exists then y > L ≥ m
(the old b has b + L < y); otherwise the set is empty. Each such s is the first coordinate of a
bad pair (s, b) (take c = y), so the set lies in the image under `Prod.fst` of the bad-pair set
with lo = m, hi = L; use `Set.ncard_image_le` and `ec_bad_total` with G = L. -/
lemma ec_old_part (A B : Set ℕ) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n)
    (y L : ℕ) (hy : y ∈ B) (hgap : ∀ z ∈ B, z < y → z + L < y) (hmL : m ≤ L) :
    {s : ℕ | m ≤ s ∧ s ≤ L ∧ ∃ a ∈ A, ∃ b ∈ B, b < y ∧ a + b = y + s}.ncard
      ≤ 2 * m * m * (B ∩ Set.Iic (L + m)).ncard := by
  by_cases hmy : m ≤ y
  · have hfinBad : {p : ℕ × ℕ | m ≤ p.1 ∧ p.1 ≤ L ∧ p.2 ∈ B ∧ p.2 < y ∧
        ∃ a ∈ A, ∃ c ∈ B, y ≤ c ∧ a + p.2 = p.1 + c}.Finite :=
      ((Set.finite_Iic L).prod (Set.finite_Iio y)).subset (fun p hp => ⟨hp.2.1, hp.2.2.2.1⟩)
    refine le_trans (Set.ncard_le_ncard ?_ (hfinBad.image Prod.fst))
      (le_trans (Set.ncard_image_le hfinBad)
        (ec_bad_total A B m huniq y L hgap hmy m L le_rfl le_rfl))
    rintro s ⟨hms, hsL, a, ha, b, hb, hby, h⟩
    exact ⟨(s, b), ⟨hms, hsL, hb, hby, a, ha, y, hy, le_rfl, by omega⟩, rfl⟩
  · have hempty : {s : ℕ | m ≤ s ∧ s ≤ L ∧ ∃ a ∈ A, ∃ b ∈ B, b < y ∧ a + b = y + s} = ∅ := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hms, hsL, a, ha, b, hb, hby, h⟩
      have := hgap b hb hby
      omega
    rw [hempty]
    simp

/-- Shifts s ≤ L whose sum y + s uses b ≥ y: then a ≤ s ≤ L and y ≤ b ≤ y + L, and
s = a + b - y. So the set lies in the image of `(A ∩ Iic L) ×ˢ (B ∩ Icc y (y + L))` under
(a, b) ↦ a + b - y; use `Set.ncard_image_le` and `Set.ncard_prod`. -/
lemma ec_new_part (A B : Set ℕ) (m y L : ℕ) :
    {s : ℕ | m ≤ s ∧ s ≤ L ∧ ∃ a ∈ A, ∃ b ∈ B, y ≤ b ∧ a + b = y + s}.ncard
      ≤ (A ∩ Set.Iic L).ncard * (B ∩ Set.Icc y (y + L)).ncard := by
  have hsub : {s : ℕ | m ≤ s ∧ s ≤ L ∧ ∃ a ∈ A, ∃ b ∈ B, y ≤ b ∧ a + b = y + s} ⊆
      (fun p : ℕ × ℕ => p.1 + p.2 - y) '' ((A ∩ Set.Iic L) ×ˢ (B ∩ Set.Icc y (y + L))) := by
    rintro s ⟨hms, hsL, a, ha, b, hb, hyb, h⟩
    exact ⟨(a, b), ⟨⟨ha, Set.mem_Iic.mpr (by omega)⟩, hb, Set.mem_Icc.mpr ⟨hyb, by omega⟩⟩,
      by simp only; omega⟩
  have hfin : ((A ∩ Set.Iic L) ×ˢ (B ∩ Set.Icc y (y + L))).Finite :=
    ((Set.finite_Iic L).subset Set.inter_subset_right).prod
      ((Set.finite_Icc _ _).subset Set.inter_subset_right)
  calc _ ≤ _ := Set.ncard_le_ncard hsub (hfin.image _)
    _ ≤ _ := Set.ncard_image_le hfin
    _ = _ := Set.ncard_prod

/-- Every s ∈ [m, L] has y + s = a + b with b < y or b ≥ y, so `Set.Icc m L` (L + 1 - m elements)
is covered by the two sets of `ec_old_part` and `ec_new_part`. -/
lemma ec_neighbors_aux (A B : Set ℕ) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n)
    (y L : ℕ) (hy : y ∈ B) (hgap : ∀ z ∈ B, z < y → z + L < y) (hmL : m ≤ L) :
    L + 1 ≤ m + 2 * m * m * (B ∩ Set.Iic (L + m)).ncard
      + (A ∩ Set.Iic L).ncard * (B ∩ Set.Icc y (y + L)).ncard := by
  have hcov : Set.Icc m L ⊆
      {s : ℕ | m ≤ s ∧ s ≤ L ∧ ∃ a ∈ A, ∃ b ∈ B, b < y ∧ a + b = y + s} ∪
      {s : ℕ | m ≤ s ∧ s ≤ L ∧ ∃ a ∈ A, ∃ b ∈ B, y ≤ b ∧ a + b = y + s} := by
    rintro s ⟨hms, hsL⟩
    obtain ⟨p, ⟨hpa, hpb, hps⟩, -⟩ := huniq (y + s) (by omega)
    by_cases hpy : p.2 < y
    · exact Or.inl ⟨hms, hsL, p.1, hpa, p.2, hpb, hpy, hps⟩
    · exact Or.inr ⟨hms, hsL, p.1, hpa, p.2, hpb, by omega, hps⟩
  have hf1 : {s : ℕ | m ≤ s ∧ s ≤ L ∧ ∃ a ∈ A, ∃ b ∈ B, b < y ∧ a + b = y + s}.Finite :=
    (Set.finite_Iic L).subset (fun s hs => hs.2.1)
  have hf2 : {s : ℕ | m ≤ s ∧ s ≤ L ∧ ∃ a ∈ A, ∃ b ∈ B, y ≤ b ∧ a + b = y + s}.Finite :=
    (Set.finite_Iic L).subset (fun s hs => hs.2.1)
  have h1 := Set.ncard_le_ncard hcov (hf1.union hf2)
  have h2 := Set.ncard_union_le
    {s : ℕ | m ≤ s ∧ s ≤ L ∧ ∃ a ∈ A, ∃ b ∈ B, b < y ∧ a + b = y + s}
    {s : ℕ | m ≤ s ∧ s ≤ L ∧ ∃ a ∈ A, ∃ b ∈ B, y ≤ b ∧ a + b = y + s}
  have h3 : (Set.Icc m L).ncard = L + 1 - m := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  have h4 := ec_old_part A B m huniq y L hy hgap hmL
  have h5 := ec_new_part A B m y L
  omega

/-- (3) of the source: |B ∩ [y, y + L]| ≥ L / (2·A(L)) for large L, when y has a gap of more than
L below it. Take V from `ec_density_B` with k = 8·m·m and L0 = V + 6·m + 1. For L ≥ L0,
8m²·B(L + m) ≤ L + m, and `ec_neighbors_aux` gives L + 1 ≤ m + 2m²·B(L+m) + A(L)·N; so
4(L + 1) ≤ 4m + (L + m) + 4·A(L)·N and, since L ≥ 5m, L ≤ 2·A(L)·N. -/
lemma ec_neighbors (A B : Set ℕ) (hA : A.Infinite) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    ∃ L0 : ℕ, ∀ L ≥ L0, ∀ y : ℕ, y ∈ B → (∀ z ∈ B, z < y → z + L < y) →
      L ≤ 2 * (A ∩ Set.Iic L).ncard * (B ∩ Set.Icc y (y + L)).ncard := by
  obtain ⟨V, hV⟩ := ec_density_B A B hA m huniq (8 * m * m)
  refine ⟨V + 6 * m + 1, fun L hL y hy hgap => ?_⟩
  have h1 := ec_neighbors_aux A B m huniq y L hy hgap (by omega)
  have h2 := hV (L + m) (by omega)
  have e1 : 8 * m * m * (B ∩ Set.Iic (L + m)).ncard
      = 4 * (2 * m * m * (B ∩ Set.Iic (L + m)).ncard) := by ring
  have e2 : 2 * (A ∩ Set.Iic L).ncard * (B ∩ Set.Icc y (y + L)).ncard
      = 2 * ((A ∩ Set.Iic L).ncard * (B ∩ Set.Icc y (y + L)).ncard) := by ring
  rw [e2]
  omega

/-- Walking down from b in steps of at most L: either P elements of B lie in [b − P·L, b], or some
y ∈ B in that interval has a gap of more than L below it. Induction on P, for all b. Step P + 1:
if some z ∈ B has b − L ≤ z < b, apply the hypothesis at z (P elements in [z − PL, z] plus b
itself, or the gap point found below z); otherwise y = b itself has a gap of more than L below. -/
lemma ec_window_or_gap (B : Set ℕ) (L P b : ℕ) (hb : b ∈ B) :
    P ≤ (B ∩ Set.Icc (b - P * L) b).ncard ∨
      ∃ y ∈ B, (∀ z ∈ B, z < y → z + L < y) ∧ b - P * L ≤ y ∧ y ≤ b := by
  induction P generalizing b with
  | zero => left; simp
  | succ P ih =>
    have hPL : (P + 1) * L = P * L + L := by ring
    by_cases hz : ∃ z ∈ B, b - L ≤ z ∧ z < b
    · obtain ⟨z, hzB, hz1, hz2⟩ := hz
      rcases ih z hzB with h | ⟨y, hy, hgap, hy1, hy2⟩
      · left
        have hsub : B ∩ Set.Icc (z - P * L) z ⊆ B ∩ Set.Icc (b - (P + 1) * L) b := by
          rintro u ⟨huB, hu1, hu2⟩
          exact ⟨huB, by omega, by omega⟩
        have hbt : b ∈ B ∩ Set.Icc (b - (P + 1) * L) b := ⟨hb, by omega, le_rfl⟩
        have hnot : b ∉ B ∩ Set.Icc (z - P * L) z := fun h => by
          have := h.2.2
          omega
        have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_not_subset (fun h => hnot (h hbt)))
          ((Set.finite_Icc _ _).subset Set.inter_subset_right)
        omega
      · right
        exact ⟨y, hy, hgap, by omega, by omega⟩
    · right
      refine ⟨b, hb, fun z hzB hzb => ?_, Nat.sub_le _ _, le_rfl⟩
      by_contra hc
      push_neg at hc
      exact hz ⟨z, hzB, by omega, hzb⟩

/-- (4) of the source. Take L0 from `ec_neighbors`, U from `ec_density_A` with k = 2P, and
L = L0 + U + 1, h = P·L + L. For b ∈ B use `ec_window_or_gap`: in the first case
[b − PL, b] ⊆ [b − h, b + h]; in the second, L ≤ 2·A(L)·N and 2P·A(L) ≤ L give P ≤ N
(A(L) > 0 since L ≥ 1), and [y, y + L] ⊆ [b − h, b + h]. Use `Set.ncard_le_ncard`. -/
lemma ec_window (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    ∀ P : ℕ, ∃ h : ℕ, ∀ b ∈ B, P ≤ (B ∩ Set.Icc (b - h) (b + h)).ncard := by
  intro P
  obtain ⟨L0, hL0⟩ := ec_neighbors A B hA m huniq
  obtain ⟨U, hU⟩ := ec_density_A A B hB m huniq (2 * P)
  refine ⟨P * (L0 + U + 1) + (L0 + U + 1), fun b hb => ?_⟩
  have hfin : ∀ lo hi : ℕ, (B ∩ Set.Icc lo hi).Finite :=
    fun lo hi => (Set.finite_Icc lo hi).subset Set.inter_subset_right
  rcases ec_window_or_gap B (L0 + U + 1) P b hb with h | ⟨y, hy, hgap, hy1, hy2⟩
  · exact le_trans h (Set.ncard_le_ncard
      (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc (by omega) (by omega))) (hfin _ _))
  · have hN := hL0 (L0 + U + 1) (by omega) y hy hgap
    have hA' := hU (L0 + U + 1) (by omega)
    have hsub : (B ∩ Set.Icc y (y + (L0 + U + 1))).ncard
        ≤ (B ∩ Set.Icc (b - (P * (L0 + U + 1) + (L0 + U + 1)))
            (b + (P * (L0 + U + 1) + (L0 + U + 1)))).ncard :=
      Set.ncard_le_ncard
        (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc (by omega) (by omega))) (hfin _ _)
    have hPN : P ≤ (B ∩ Set.Icc y (y + (L0 + U + 1))).ncard := by
      by_contra hc
      push_neg at hc
      rcases Nat.eq_zero_or_pos (A ∩ Set.Iic (L0 + U + 1)).ncard with h0 | hpos
      · rw [h0] at hN
        simp at hN
      · have : 2 * (A ∩ Set.Iic (L0 + U + 1)).ncard * (B ∩ Set.Icc y (y + (L0 + U + 1))).ncard
            < 2 * P * (A ∩ Set.Iic (L0 + U + 1)).ncard := by nlinarith
        omega
    omega

/-- The triple count of §3. Let a + b = y + t with b < y old. For b₁ ∈ B ∩ [b − h, b + h] and
c ∈ B ∩ [y, y + L] put s = a + b₁ − c. Then b₁ ≤ b + h < y (gap), c ≤ a + b₁, and
m ≤ t − h − L ≤ s ≤ t + h ≤ G, so (s, b₁) is a bad pair with lo = m, hi = t + h. The map
(b₁, c) ↦ (s, b₁) is injective (c = a + b₁ − s). Use `Set.ncard_prod`,
`Set.ncard_le_ncard_of_injOn` and `ec_bad_total`. -/
lemma ec_interior_count (A B : Set ℕ) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n)
    (y G : ℕ) (hgap : ∀ z ∈ B, z < y → z + G < y) (hmy : m ≤ y)
    (a b t h L : ℕ) (ha : a ∈ A) (hb : b ∈ B) (hby : b < y) (hab : a + b = y + t)
    (hhG : h + t ≤ G) (hmt : m + h + L ≤ t) :
    (B ∩ Set.Icc (b - h) (b + h)).ncard * (B ∩ Set.Icc y (y + L)).ncard
      ≤ 2 * m * m * (B ∩ Set.Iic (t + h + m)).ncard := by
  rw [← Set.ncard_prod]
  have hBad := ec_bad_total A B m huniq y G hgap hmy m (t + h) le_rfl (by omega)
  have hfinBad : {p : ℕ × ℕ | m ≤ p.1 ∧ p.1 ≤ t + h ∧ p.2 ∈ B ∧ p.2 < y ∧
      ∃ a ∈ A, ∃ c ∈ B, y ≤ c ∧ a + p.2 = p.1 + c}.Finite :=
    ((Set.finite_Iic (t + h)).prod (Set.finite_Iio y)).subset (fun p hp => ⟨hp.2.1, hp.2.2.2.1⟩)
  have hbG := hgap b hb hby
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun p : ℕ × ℕ => (a + p.1 - p.2, p.1)) ?_ ?_
    hfinBad) hBad
  · rintro ⟨b₁, c⟩ ⟨⟨hb₁, hb₁1, hb₁2⟩, hc, hc1, hc2⟩
    refine ⟨?_, ?_, hb₁, by omega, a, ha, c, hc, hc1, ?_⟩ <;> simp only <;> omega
  · rintro ⟨b₁, c⟩ ⟨⟨hb₁, hb₁1, hb₁2⟩, hc, hc1, hc2⟩ ⟨b₂, c₂⟩ ⟨⟨hb₂, hb₂1, hb₂2⟩, hc', hc'1, hc'2⟩ he
    simp only [Prod.mk.injEq] at he ⊢
    omega

/-- The arithmetic contradiction of §3: P·L ≤ W·L ≤ 2α·(W·N) ≤ 2α·c·β ≤ 4ct, while
P·t ≤ 4·P·L. So P·t ≤ 16ct < P·t. (`nlinarith` with these products.) -/
lemma ec_interior_arith (P W N α β L t c : ℕ) (hW : P ≤ W) (h₁ : W * N ≤ c * β)
    (h₂ : L ≤ 2 * α * N) (h₃ : α * β ≤ 2 * t) (hL : t ≤ 4 * L) (ht : 1 ≤ t)
    (hP : 16 * c < P) : False := by
  have e1 : P * L ≤ W * L := Nat.mul_le_mul hW le_rfl
  have e2 : W * L ≤ W * (2 * α * N) := Nat.mul_le_mul le_rfl h₂
  have e4 : 2 * α * (W * N) ≤ 2 * α * (c * β) := Nat.mul_le_mul le_rfl h₁
  have e6 : 2 * c * (α * β) ≤ 2 * c * (2 * t) := Nat.mul_le_mul le_rfl h₃
  have e7 : P * t ≤ P * (4 * L) := Nat.mul_le_mul le_rfl hL
  nlinarith

/-- A consecutive pair x < y gives y a gap of more than y − x − 1 below it: z ∈ B, z < y forces
z ≤ x. -/
lemma ec_consec_gap (B : Set ℕ) (x y : ℕ) (hx : x ∈ B) (hxy : x < y)
    (hcons : ∀ u ∈ B, x < u → y ≤ u) :
    ∀ z ∈ B, z < y → z + (y - x - 1) < y := by
  intro z hz hzy
  by_cases hzx : x < z
  · have := hcons z hz hzx
    omega
  · omega

/-- (5) of the source: no representation a + b = y + t with b old and t inside the gap,
K ≤ t and x + t + K < y. Constants: c = 2m², P = 16c + 1, h from `ec_window` (for P), L0 from
`ec_neighbors`, E from `ec_sum_count`, K = 3·(L0 + h + m + E + 3) + 9. Given such a, b, t, put
L = t / 3 and G = y − x − 1 (`ec_consec_gap`; then h + t ≤ G, L ≤ G, m ≤ y). With
W = |B ∩ [b − h, b + h]| ≥ P, N = |B ∩ [y, y + L]|, α = A(L), β = B(t + h + m):
`ec_interior_count` gives W·N ≤ c·β, `ec_neighbors` gives L ≤ 2αN, `ec_sum_count` gives
αβ ≤ L + t + h + m + 1 + E ≤ 2t, and t ≤ 4L. `ec_interior_arith` gives the contradiction. -/
lemma ec_no_interior (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    ∃ K : ℕ, ∀ x y : ℕ, x ∈ B → y ∈ B → x < y → (∀ u ∈ B, x < u → y ≤ u) →
      ∀ a ∈ A, ∀ b ∈ B, b ≤ x → ∀ t : ℕ, K ≤ t → x + t + K < y → a + b ≠ y + t := by
  obtain ⟨E, hE⟩ := ec_sum_count A B m huniq
  obtain ⟨h, hh⟩ := ec_window A B hA hB m huniq (16 * (2 * m * m) + 1)
  obtain ⟨L0, hL0⟩ := ec_neighbors A B hA m huniq
  refine ⟨3 * (L0 + h + m + E + 3) + 9, ?_⟩
  intro x y hx hy hxy hcons a ha b hb hbx t hKt hty hab
  have hgap := ec_consec_gap B x y hx hxy hcons
  have hby : b < y := by omega
  have hmy : m ≤ y := by omega
  have hW := hh b hb
  have hc := ec_interior_count A B m huniq y (y - x - 1) hgap hmy a b t h (t / 3) ha hb hby hab
    (by omega) (by omega)
  have hN := hL0 (t / 3) (by omega) y hy (fun z hz hzy => by have := hgap z hz hzy; omega)
  have hS := hE (t / 3) (t + h + m)
  exact ec_interior_arith (16 * (2 * m * m) + 1) _ _ _ _ (t / 3) t (2 * m * m) hW hc hN
    (le_trans hS (by omega)) (by omega) (by omega) (by omega)

/-- The case b = x of (5): A has no element a with g + K ≤ a and a + K < 2g, where g = y − x is
a gap length of B. Take t = a + x − y. -/
lemma ec_forbidden (A B : Set ℕ) (K : ℕ)
    (hK : ∀ x y : ℕ, x ∈ B → y ∈ B → x < y → (∀ u ∈ B, x < u → y ≤ u) →
      ∀ a ∈ A, ∀ b ∈ B, b ≤ x → ∀ t : ℕ, K ≤ t → x + t + K < y → a + b ≠ y + t)
    (x y : ℕ) (hx : x ∈ B) (hy : y ∈ B) (hxy : x < y) (hcons : ∀ u ∈ B, x < u → y ≤ u)
    (a : ℕ) (ha : a ∈ A) (h₁ : y + K ≤ a + x) (h₂ : a + 2 * x + K < 2 * y) : False := by
  exact hK x y hx hy hxy hcons a ha x hx le_rfl (a + x - y) (by omega) (by omega) (by omega)

/-- Every element of an infinite set of naturals has a next element: the least u ∈ B with
x < u (`Nat.find`). -/
lemma ec_next_elem (B : Set ℕ) (hB : B.Infinite) (x : ℕ) (hx : x ∈ B) :
    ∃ y ∈ B, x < y ∧ ∀ u ∈ B, x < u → y ≤ u := by
  classical
  obtain ⟨u, hu, hxu⟩ := hB.exists_gt x
  have hex : ∃ u, u ∈ B ∧ x < u := ⟨u, hu, hxu⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, h1, h2, fun v hv hxv => Nat.find_min' hex ⟨hv, hxv⟩⟩

/-- Every positive element z of B has a previous element when 0 ∈ B: the largest element of the
finite nonempty set B ∩ Iio z. -/
lemma ec_pred_elem (B : Set ℕ) (h0 : 0 ∈ B) (z : ℕ) (hz : z ∈ B) (hz0 : 0 < z) :
    ∃ w ∈ B, w < z ∧ ∀ u ∈ B, w < u → z ≤ u := by
  classical
  set S := (Finset.range z).filter (· ∈ B) with hSdef
  have hS : S.Nonempty := ⟨0, by simp [S, h0, hz0]⟩
  have hmem := S.max'_mem hS
  simp only [S, Finset.mem_filter, Finset.mem_range] at hmem
  refine ⟨S.max' hS, hmem.2, hmem.1, ?_⟩
  intro u hu hwu
  by_contra hc
  push_neg at hc
  have hu' : u ∈ S := by simp [S, hc, hu]
  have := S.le_max' u hu'
  omega

/-- If 0 ∈ B and every element of B has another element of B less than v above it, then for every
n there is b ∈ B with b ≤ n·v and at least n + 1 elements of B up to b. Induction on n; for the
step go from b to the next element u < b + v, and use B ∩ Iic u ⊇ insert u (B ∩ Iic b). -/
lemma ec_chain_count (B : Set ℕ) (h0 : 0 ∈ B) (v : ℕ)
    (hstep : ∀ x ∈ B, ∃ u ∈ B, x < u ∧ u < x + v) :
    ∀ n : ℕ, ∃ b ∈ B, b ≤ n * v ∧ n + 1 ≤ (B ∩ Set.Iic b).ncard := by
  intro n
  induction n with
  | zero =>
    refine ⟨0, h0, by simp, ?_⟩
    have := (Set.ncard_pos ((Set.finite_Iic 0).subset Set.inter_subset_right)).2
      ⟨0, h0, le_rfl⟩
    omega
  | succ n ih =>
    obtain ⟨b, hb, hbn, hc⟩ := ih
    obtain ⟨u, hu, hbu, hub⟩ := hstep b hb
    have hnv : (n + 1) * v = n * v + v := by ring
    refine ⟨u, hu, by omega, ?_⟩
    have hsub : B ∩ Set.Iic b ⊆ B ∩ Set.Iic u := fun w hw => ⟨hw.1, le_trans hw.2 hbu.le⟩
    have hut : u ∈ B ∩ Set.Iic u := ⟨hu, Set.mem_Iic.mpr le_rfl⟩
    have hnot : u ∉ B ∩ Set.Iic b := fun h => by
      have : u ≤ b := h.2
      omega
    have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_not_subset (fun h => hnot (h hut)))
      ((Set.finite_Iic u).subset Set.inter_subset_right)
    omega

/-- B has arbitrarily long gaps. Otherwise every consecutive gap is < v; with `ec_next_elem` every
x ∈ B has a next element below x + v (and v ≥ 1), so `ec_chain_count` gives B(n·v) ≥ n + 1 for
all n. `ec_density_B` with k = 2v gives 2v·B(N) ≤ N for N ≥ V; take N = (V + 1)·v. -/
lemma ec_gaps_unbounded (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) (h0 : 0 ∈ B) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    ∀ v : ℕ, ∃ x y : ℕ, x ∈ B ∧ y ∈ B ∧ x < y ∧ (∀ u ∈ B, x < u → y ≤ u) ∧ x + v ≤ y := by
  intro v
  by_contra hcon
  push_neg at hcon
  have hstep : ∀ x ∈ B, ∃ u ∈ B, x < u ∧ u < x + v := by
    intro x hx
    obtain ⟨y, hy, hxy, hcons⟩ := ec_next_elem B hB x hx
    exact ⟨y, hy, hxy, hcon x y hx hy hxy hcons⟩
  have hv : 1 ≤ v := by
    obtain ⟨u, -, h1, h2⟩ := hstep 0 h0
    omega
  obtain ⟨V, hV⟩ := ec_density_B A B hA m huniq (2 * v)
  obtain ⟨b, hb, hbn, hcard⟩ := ec_chain_count B h0 v hstep (V + 1)
  have hmono : (B ∩ Set.Iic b).ncard ≤ (B ∩ Set.Iic ((V + 1) * v)).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.mpr hbn))
      ((Set.finite_Iic _).subset Set.inter_subset_right)
  have h1 := hV ((V + 1) * v) (by nlinarith)
  nlinarith

/-- If beyond N every gap is at most D longer than some earlier gap, then gap lengths are dense:
every v ≥ V is within D of a gap length. Proof: pick e ∈ B with e > N, V = e + 1. For v ≥ V take
the least x starting a consecutive pair (x, y) with x + v ≤ y (`Nat.find`). Then x ≥ N (a pair
with x < N ends at y ≤ e < v + x). The hypothesis gives an earlier pair (w, z), z ≤ x, with
y + w ≤ z + x + D; by minimality z < w + v, so y ≤ x + v + D. -/
lemma ec_dense_gaps (B : Set ℕ) (hB : B.Infinite) (D N : ℕ)
    (hnot : ∀ x y : ℕ, N ≤ x → x ∈ B → y ∈ B → x < y → (∀ u ∈ B, x < u → y ≤ u) →
      ∃ w z : ℕ, w ∈ B ∧ z ∈ B ∧ w < z ∧ (∀ u ∈ B, w < u → z ≤ u) ∧ z ≤ x ∧
        y + w ≤ z + x + D)
    (hunb : ∀ v : ℕ, ∃ x y : ℕ, x ∈ B ∧ y ∈ B ∧ x < y ∧ (∀ u ∈ B, x < u → y ≤ u) ∧
      x + v ≤ y) :
    ∃ V : ℕ, ∀ v ≥ V, ∃ x y : ℕ, x ∈ B ∧ y ∈ B ∧ x < y ∧ (∀ u ∈ B, x < u → y ≤ u) ∧
      x + v ≤ y ∧ y ≤ x + v + D := by
  classical
  obtain ⟨e, he, hNe⟩ := hB.exists_gt N
  refine ⟨e + 1, fun v hv => ?_⟩
  have hex : ∃ x, ∃ y, x ∈ B ∧ y ∈ B ∧ x < y ∧ (∀ u ∈ B, x < u → y ≤ u) ∧ x + v ≤ y :=
    hunb v
  obtain ⟨y, hx, hy, hxy, hcons, hxv⟩ := Nat.find_spec hex
  have hNx : N ≤ Nat.find hex := by
    by_contra hc
    push_neg at hc
    have := hcons e he (by omega)
    omega
  obtain ⟨w, z, hw, hz, hwz, hcons', hzx, hle⟩ := hnot _ y hNx hx hy hxy hcons
  have hzw : z < w + v := by
    by_contra hc
    push_neg at hc
    exact Nat.find_min hex (show w < Nat.find hex by omega) ⟨z, hw, hz, hwz, hcons', hc⟩
  exact ⟨_, y, hx, hy, hxy, hcons, hxv, by omega⟩

/-- §4: a record gap beyond every N. A consecutive pair (x, y) with N ≤ x whose length y − x
exceeds every earlier gap length z − w (z ≤ x) by more than 2K. By contradiction: otherwise
`ec_dense_gaps` (D = 2K, with `ec_gaps_unbounded`) gives V. For a ∈ A with a ≥ 2V + 8K + 4 take
v = (a + K) / 2 + 1 and the pair (x, y) with v ≤ y − x ≤ v + 2K; then y + K ≤ a + x and
a + 2x + K < 2y, contradicting `ec_forbidden`. So A would be bounded, but A is infinite. -/
lemma ec_good_gap (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) (h0 : 0 ∈ B) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) (K : ℕ)
    (hK : ∀ x y : ℕ, x ∈ B → y ∈ B → x < y → (∀ u ∈ B, x < u → y ≤ u) →
      ∀ a ∈ A, ∀ b ∈ B, b ≤ x → ∀ t : ℕ, K ≤ t → x + t + K < y → a + b ≠ y + t) :
    ∀ N : ℕ, ∃ x y : ℕ, N ≤ x ∧ x ∈ B ∧ y ∈ B ∧ x < y ∧ (∀ u ∈ B, x < u → y ≤ u) ∧
      ∀ w z : ℕ, w ∈ B → z ∈ B → w < z → (∀ u ∈ B, w < u → z ≤ u) → z ≤ x →
        z + x + 2 * K < y + w := by
  intro N
  by_contra hcon
  push_neg at hcon
  obtain ⟨V, hV⟩ := ec_dense_gaps B hB (2 * K) N hcon (ec_gaps_unbounded A B hA hB h0 m huniq)
  apply hA
  refine (Set.finite_Iio (2 * V + 8 * K + 4)).subset ?_
  intro a ha
  by_contra hlt
  simp only [Set.mem_Iio, not_lt] at hlt
  obtain ⟨x, y, hx, hy, hxy, hcons, h1, h2⟩ := hV ((a + K) / 2 + 1) (by omega)
  exact ec_forbidden A B K hK x y hx hy hxy hcons a ha (by omega) (by omega)

/-- The first b ∈ B with a + b ≥ T (`Nat.find`; x is a witness, so b ≤ x; b ≠ 0 since a < T).
Its previous element w (given by `hD`) has a + w < T by minimality, so
a + b + E ≤ a + w + F < T + F. -/
lemma ec_crossing (A B : Set ℕ) (h0 : 0 ∈ B) (a x T E F : ℕ) (hx : x ∈ B)
    (hT : T ≤ a + x) (haT : a < T)
    (hD : ∀ z ∈ B, 0 < z → z ≤ x → ∃ w ∈ B, w < z ∧ z + E ≤ w + F) :
    ∃ b ∈ B, b ≤ x ∧ T ≤ a + b ∧ a + b + E < T + F := by
  classical
  have hex : ∃ b, b ∈ B ∧ T ≤ a + b := ⟨x, hx, hT⟩
  obtain ⟨hbB, hbT⟩ := Nat.find_spec hex
  have hbx : Nat.find hex ≤ x := Nat.find_min' hex ⟨hx, hT⟩
  have hb0 : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h] at hbT
      omega
    · exact h
  obtain ⟨w, hw, hwb, hwE⟩ := hD _ hbB hb0 hbx
  have hwT : a + w < T := by
    by_contra hc
    push_neg at hc
    exact Nat.find_min hex hwb ⟨hw, hc⟩
  exact ⟨Nat.find hex, hbB, hbx, hbT, by omega⟩

/-- `block_split` when 0 ∈ B. K from `ec_no_interior`; for N take (x, y) from `ec_good_gap` and
n = y − 1, p = (y − x) + K, q = x, C = K + 1. Elements of B up to n are ≤ x (consecutive).
If a ∈ A, a ≤ n had a > p, apply `ec_crossing` with T = y + K, E = x + 2K + 1, F = y (`hD` from
`ec_pred_elem` and the record property) to get b ≤ x with K ≤ t := a + b − y and x + t + K < y,
contradicting `ec_no_interior`. Finally p + q = y + K = n + C. -/
lemma ec_block_split_zero (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) (h0 : 0 ∈ B)
    (m : ℕ) (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ p q : ℕ, p + q ≤ n + C ∧
      (∀ a ∈ A, a ≤ n → a ≤ p) ∧ (∀ b ∈ B, b ≤ n → b ≤ q) := by
  obtain ⟨K, hK⟩ := ec_no_interior A B hA hB m huniq
  refine ⟨K + 1, fun N => ?_⟩
  obtain ⟨x, y, hNx, hx, hy, hxy, hcons, hrec⟩ := ec_good_gap A B hA hB h0 m huniq K hK N
  refine ⟨y - 1, by omega, (y - x) + K, x, by omega, ?_, ?_⟩
  · intro a ha han
    by_contra hcon
    push_neg at hcon
    obtain ⟨b, hb, hbx, h1, h2⟩ := ec_crossing A B h0 a x (y + K) (x + 2 * K + 1) y hx
      (by omega) (by omega) (fun z hz hz0 hzx => by
        obtain ⟨w, hw, hwz, hwc⟩ := ec_pred_elem B h0 z hz hz0
        exact ⟨w, hw, hwz, by have := hrec w z hw hz hwz hwc hzx; omega⟩)
    exact hK x y hx hy hxy hcons a ha b hb hbx (a + b - y) (by omega) (by omega) (by omega)
  · intro b hb hbn
    by_contra hcon
    push_neg at hcon
    have := hcons b hb hcon
    omega

/-- Translating B down by b₀ keeps it infinite: u ↦ u + b₀ maps {u | u + b₀ ∈ B} onto
B ∩ Ici b₀, which is infinite (B minus finitely many elements). -/
lemma ec_shift_infinite (B : Set ℕ) (hB : B.Infinite) (b₀ : ℕ) :
    {u : ℕ | u + b₀ ∈ B}.Infinite := by
  intro hfin
  apply hB
  have hsub : B ⊆ (fun u => u + b₀) '' {u : ℕ | u + b₀ ∈ B} ∪ Set.Iio b₀ := by
    intro b hb
    by_cases h : b < b₀
    · exact Or.inr h
    · refine Or.inl ⟨b - b₀, ?_, ?_⟩
      · show b - b₀ + b₀ ∈ B
        rwa [Nat.sub_add_cancel (by omega)]
      · show b - b₀ + b₀ = b
        omega
  exact ((hfin.image _).union (Set.finite_Iio b₀)).subset hsub

/-- Translating B down by its least element b₀ keeps uniqueness for n ≥ m: the unique
representation of n + b₀ ≥ m is (a, u + b₀) with u + b₀ ∈ B, and (a, u) represents n; any
representation (a', u') of n gives one (a', u' + b₀) of n + b₀. -/
lemma ec_shift_uniq (A B : Set ℕ) (m b₀ : ℕ) (hmin : ∀ b ∈ B, b₀ ≤ b)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ {u : ℕ | u + b₀ ∈ B} ∧ p.1 + p.2 = n := by
  intro n hn
  obtain ⟨p, ⟨hpa, hpb, hps⟩, huq⟩ := huniq (n + b₀) (by omega)
  have hle := hmin _ hpb
  refine ⟨(p.1, p.2 - b₀), ⟨hpa, ?_, ?_⟩, ?_⟩
  · show p.2 - b₀ + b₀ ∈ B
    rwa [Nat.sub_add_cancel hle]
  · show p.1 + (p.2 - b₀) = n
    omega
  · rintro ⟨a', u'⟩ ⟨ha', hu', hs'⟩
    simp only [Set.mem_setOf_eq] at ha' hu' hs'
    have := huq (a', u' + b₀) ⟨ha', hu', by simp only; omega⟩
    rw [Prod.ext_iff] at this ⊢
    simp only at this ⊢
    omega

/-- `block_split`, statement unchanged. Translate B by its least element b₀ and apply
`ec_block_split_zero`; then q + b₀ bounds the elements of B up to n and C + b₀ works. -/
theorem ec_block_split (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ p q : ℕ, p + q ≤ n + C ∧
      (∀ a ∈ A, a ≤ n → a ≤ p) ∧ (∀ b ∈ B, b ≤ n → b ≤ q) := by
  classical
  have hne : B.Nonempty := hB.nonempty
  set b₀ := sInf B with hb₀
  have hb₀B : b₀ ∈ B := Nat.sInf_mem hne
  have hmin : ∀ b ∈ B, b₀ ≤ b := fun b hb => Nat.sInf_le hb
  obtain ⟨C, hC⟩ := ec_block_split_zero A {u : ℕ | u + b₀ ∈ B} hA
    (ec_shift_infinite B hB b₀) (by simpa using hb₀B) m (ec_shift_uniq A B m b₀ hmin huniq)
  refine ⟨C + b₀, fun N => ?_⟩
  obtain ⟨n, hn, p, q, hpq, hA', hB'⟩ := hC N
  refine ⟨n, hn, p, q + b₀, by omega, hA', fun b hb hbn => ?_⟩
  have h1 : b - b₀ ∈ {u : ℕ | u + b₀ ∈ B} := by
    show b - b₀ + b₀ ∈ B
    rw [Nat.sub_add_cancel (hmin b hb)]
    exact hb
  have h2 := hB' (b - b₀) h1 (by omega)
  omega

/-- Van Doorn–Liu–Tang, Question 5.1: eventual uniqueness forces almost perfect additive
complements.

Source: Cinna Davis, solved-conjectures, `results/eventual-additive-complements/PROOF.md`
(commit ed71428). No Lean proof there; the proof is written and elementary.

Let A and B be infinite sets of nonnegative integers such that every sufficiently large integer has
exactly one representation a + b with a ∈ A and b ∈ B. Write A(n) and B(n) for the number of
members up to n inclusive. Then −∞ < liminf (A(n)B(n) − n) < ∞.

Here A(n) is `(A ∩ Set.Iic n).ncard`. The finite liminf is written as two parts: A(n)B(n) − n is
bounded below for all n, and A(n)B(n) − n ≤ C for infinitely many n. -/
lemma card_lower (A B : Set ℕ) (m : ℕ)
    (hrep : ∀ n ≥ m, ∃ p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) (n : ℕ) :
    n + 1 ≤ m + (A ∩ Set.Iic n).ncard * (B ∩ Set.Iic n).ncard := by
  have key : ∀ X : Set ℕ, ∃ s : Finset ℕ, (↑s : Set ℕ) = X ∩ Set.Iic n := by
    intro X
    have hf : (X ∩ Set.Iic n).Finite := (Set.finite_Iic n).subset Set.inter_subset_right
    exact ⟨hf.toFinset, hf.coe_toFinset⟩
  obtain ⟨s, hs⟩ := key A
  obtain ⟨t, ht⟩ := key B
  rw [← hs, ← ht, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have memS : ∀ x, x ∈ A → x ≤ n → x ∈ s := by
    intro x hx hxn
    have : x ∈ (↑s : Set ℕ) := by
      rw [hs]
      exact ⟨hx, Set.mem_Iic.mpr hxn⟩
    exact Finset.mem_coe.mp this
  have memT : ∀ x, x ∈ B → x ≤ n → x ∈ t := by
    intro x hx hxn
    have : x ∈ (↑t : Set ℕ) := by
      rw [ht]
      exact ⟨hx, Set.mem_Iic.mpr hxn⟩
    exact Finset.mem_coe.mp this
  have hsub : Finset.Icc m n ⊆
      (s ×ˢ t).image (fun p : ℕ × ℕ => p.1 + p.2) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    obtain ⟨p, hp1, hp2, hp3⟩ := hrep k hk'.1
    have hle : p.1 + p.2 ≤ n := by
      rw [hp3]
      exact hk'.2
    exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
      ⟨memS _ hp1 (le_trans (Nat.le_add_right _ _) hle),
       memT _ hp2 (le_trans (Nat.le_add_left _ _) hle)⟩, hp3⟩
  have h1 : (Finset.Icc m n).card ≤
      ((s ×ˢ t).image (fun p : ℕ × ℕ => p.1 + p.2)).card := Finset.card_le_card hsub
  have h2 : ((s ×ˢ t).image (fun p : ℕ × ℕ => p.1 + p.2)).card ≤ (s ×ˢ t).card :=
    Finset.card_image_le
  have h3 : (s ×ˢ t).card = s.card * t.card := Finset.card_product s t
  have h4 : (Finset.Icc m n).card = n + 1 - m := Nat.card_Icc m n
  have h5 : n + 1 - m ≤ s.card * t.card := h4 ▸ h3 ▸ h1.trans h2
  exact tsub_le_iff_left.mp h5

lemma pairs_card_le (A B : Set ℕ) (m T : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) (a b : ℕ)
    (hsum : ∀ x ∈ A, ∀ y ∈ B, x ≤ a → y ≤ b → x + y ≤ T) :
    (A ∩ Set.Iic a).ncard * (B ∩ Set.Iic b).ncard ≤ T + 1 + m * m := by
  classical
  have hA : (A ∩ Set.Iic a).ncard = ((Finset.range (a+1)).filter (· ∈ A)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  have hB : (B ∩ Set.Iic b).ncard = ((Finset.range (b+1)).filter (· ∈ B)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  rw [hA, hB, ← Finset.card_product]
  have key : ∀ (S : Finset (ℕ × ℕ)),
      S.card ≤ (S.filter (fun p : ℕ × ℕ => p.1 + p.2 < m)).card
        + (S.filter (fun p : ℕ × ℕ => ¬ p.1 + p.2 < m)).card := by
    intro S
    calc S.card ≤ (S.filter (fun p : ℕ × ℕ => p.1 + p.2 < m) ∪
          S.filter (fun p : ℕ × ℕ => ¬ p.1 + p.2 < m)).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases h : p.1 + p.2 < m
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
      _ ≤ _ := Finset.card_union_le _ _
  have h1 : (((Finset.range (a+1)).filter (· ∈ A) ×ˢ (Finset.range (b+1)).filter (· ∈ B)).filter
      (fun p : ℕ × ℕ => p.1 + p.2 < m)).card ≤ m*m := by
    calc _ ≤ (Finset.range m ×ˢ Finset.range m).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
          omega
      _ = m*m := by simp
  have h2 : (((Finset.range (a+1)).filter (· ∈ A) ×ˢ (Finset.range (b+1)).filter (· ∈ B)).filter
      (fun p : ℕ × ℕ => ¬ p.1 + p.2 < m)).card ≤ T+1 := by
    calc _ ≤ (Finset.range (T+1)).card := by
          apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2)
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
              Finset.mem_range] at hp ⊢
            obtain ⟨⟨⟨hpa1, hpa⟩, hpb1, hpb⟩, hpm⟩ := hp
            have := hsum p.1 hpa p.2 hpb (by omega) (by omega)
            omega
          · intro p hp q hq hpq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
              Finset.mem_range] at hp hq
            obtain ⟨⟨⟨_, hpa⟩, _, hpb⟩, hpm⟩ := hp
            obtain ⟨⟨⟨_, hqa⟩, _, hqb⟩, hqm⟩ := hq
            have hpq' : q.1 + q.2 = p.1 + p.2 := hpq.symm
            exact (huniq (p.1+p.2) (by omega)).unique ⟨hpa, hpb, rfl⟩ ⟨hqa, hqb, hpq'⟩
      _ = T+1 := by simp
  calc _ ≤ _ := key _
    _ ≤ m*m + (T+1) := add_le_add h1 h2
    _ = T + 1 + m * m := by ring

lemma block_split (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) (m : ℕ)
    (huniq : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ p q : ℕ, p + q ≤ n + C ∧
      (∀ a ∈ A, a ≤ n → a ≤ p) ∧ (∀ b ∈ B, b ≤ n → b ≤ q) :=
  ec_block_split A B hA hB m huniq

theorem eventual_complements (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (huniq : ∃ m : ℕ, ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    (∃ C : ℤ, ∀ n : ℕ,
        (n : ℤ) - C ≤ ((A ∩ Set.Iic n).ncard : ℤ) * ((B ∩ Set.Iic n).ncard : ℤ)) ∧
    ∃ C : ℤ, ∀ N : ℕ, ∃ n ≥ N,
        ((A ∩ Set.Iic n).ncard : ℤ) * ((B ∩ Set.Iic n).ncard : ℤ) ≤ (n : ℤ) + C := by
  obtain ⟨m, hm⟩ := huniq
  constructor
  · refine ⟨(m : ℤ), fun n => ?_⟩
    have h := card_lower A B m (fun k hk => (hm k hk).exists) n
    have h' : ((n + 1 : ℕ) : ℤ)
        ≤ ((m + (A ∩ Set.Iic n).ncard * (B ∩ Set.Iic n).ncard : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  · obtain ⟨C, hC⟩ := block_split A B hA hB m hm
    refine ⟨((C + 1 + m * m : ℕ) : ℤ), fun N => ?_⟩
    obtain ⟨n, hnN, p, q, hpq, hpA, hqB⟩ := hC N
    refine ⟨n, hnN, ?_⟩
    have hsum : ∀ x ∈ A, ∀ y ∈ B, x ≤ n → y ≤ n → x + y ≤ n + C := by
      intro x hx y hy hxn hyn
      have h1 := hpA x hx hxn
      have h2 := hqB y hy hyn
      omega
    have h := pairs_card_le A B m (n + C) hm n n hsum
    have h' : (((A ∩ Set.Iic n).ncard * (B ∩ Set.Iic n).ncard : ℕ) : ℤ)
        ≤ ((n + C + 1 + m * m : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at h' ⊢
    linarith

end SolvedConjectures.EventualComplements
