import Target
import Mathlib.Tactic

/-!
The block colorings of Jungić, Licht, Mahdian, Nešetřil and Radoičić. Around a center, blocks of two
equal halves with lengths `1, 2, 3, …` are placed on both sides, and the two halves of a block carry
the same colors. A progression that is long enough passes the middle of a block whose half length is a
multiple of its difference, and then it meets two matching positions. A prefix of the interval gives
colorings with fewer colors, after the positions without a partner are paired. The existence of the
threshold follows from a count of progressions.
-/

/-- Progressions with `K + 1` terms below `N`, recorded by last term and difference. -/
def progs (K N : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range N).sigma fun b => Finset.Icc 1 (b / K)

theorem progs_card (K N : ℕ) (hK : 0 < K) :
    2 * K * (progs K N).card + N * K = N ^ 2 + (N % K) * (K - N % K) := by
  induction N with
  | zero => simp [progs]
  | succ N ih =>
    have h1 : (progs K (N + 1)).card = (progs K N).card + N / K := by
      simp only [progs, Finset.card_sigma, Finset.sum_range_succ, Nat.card_Icc,
        Nat.add_sub_cancel]
    rw [h1]
    have h2 := Nat.div_add_mod N K
    have h3 := Nat.mod_lt N hK
    set q := N / K
    set r := N % K
    obtain ⟨u, hu⟩ : ∃ u, K = r + 1 + u := ⟨K - (r + 1), by omega⟩
    have h4 : K - r = u + 1 := by omega
    rw [h4] at ih
    have h5 : (N + 1) % K * (K - (N + 1) % K) = (r + 1) * u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · have h6 : N + 1 = K * (q + 1) := by rw [Nat.mul_add]; omega
        have h7 : (N + 1) % K = 0 := by rw [h6]; exact Nat.mul_mod_right _ _
        rw [h7, h0]
        simp
      · have h6 : N + 1 = r + 1 + K * q := by omega
        have h7 : (N + 1) % K = r + 1 := by
          rw [h6, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h7]
        congr 1
        omega
    rw [h5]
    have h8 : N = (r + 1 + u) * q + r := by rw [← hu]; exact h2.symm
    rw [hu] at ih ⊢
    nlinarith [ih, h8]

theorem progs_lower (K N : ℕ) (hK : 0 < K) :
    N ^ 2 ≤ 2 * K * (progs K N).card + N * K := by
  have := progs_card K N hK
  omega

/-- Ordered pairs of positions below `N` with one color. -/
def equalPairs {t : ℕ} (N : ℕ) (c : ℕ → Fin t) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter fun p => p.1 < p.2 ∧ c p.1 = c p.2

theorem equalPairs_card {t n : ℕ} (c : ℕ → Fin t)
    (hc : ∀ a : Fin t, ((Finset.range (t * n)).filter fun x => c x = a).card = n) :
    2 * (equalPairs (t * n) c).card + t * n ≤ t * n * n := by
  set N := t * n with hN
  let E := (Finset.range N ×ˢ Finset.range N).filter fun p : ℕ × ℕ => c p.1 = c p.2
  have hE : E.card = N * n := by
    have h1 : E.card = ∑ x ∈ Finset.range N, ((Finset.range N).filter fun y => c x = c y).card := by
      simp only [E, Finset.card_filter, Finset.sum_product]
    rw [h1, Finset.sum_congr rfl (g := fun _ => n)]
    · simp
    · intro x _
      rw [← hc (c x)]
      congr 1
      ext y
      simp [eq_comm]
  let D := (Finset.range N).image fun x => (x, x)
  let S := (equalPairs N c).image Prod.swap
  have hD : D.card = N := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
  have hS : S.card = (equalPairs N c).card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have d1 : Disjoint (equalPairs N c) S := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨q, hq1, hq2⟩ := Finset.mem_image.mp hq
    have h1 := (Finset.mem_filter.mp hp).2.1
    have h2 := (Finset.mem_filter.mp hq1).2.1
    rw [← hq2] at h1
    simp only [Prod.fst_swap, Prod.snd_swap] at h1
    omega
  have d2 : Disjoint (equalPairs N c ∪ S) D := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hq
    rcases Finset.mem_union.mp hp with h | h
    · have h1 := (Finset.mem_filter.mp h).2.1
      rw [← hx] at h1
      exact lt_irrefl _ h1
    · obtain ⟨q, hq1, hq2⟩ := Finset.mem_image.mp h
      have h2 := (Finset.mem_filter.mp hq1).2.1
      have h3 : q.2 = x := by rw [← hx] at hq2; exact congrArg Prod.fst hq2
      have h4 : q.1 = x := by rw [← hx] at hq2; exact congrArg Prod.snd hq2
      omega
  have hsub : equalPairs N c ∪ S ∪ D ⊆ E := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · have h := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨h.1, h.2.2⟩
      · obtain ⟨q, hq1, hq2⟩ := Finset.mem_image.mp hp
        have h := Finset.mem_filter.mp hq1
        have h1 := Finset.mem_product.mp h.1
        rw [← hq2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.2, h1.1⟩, h.2.2.symm⟩
    · obtain ⟨x, hx, hx2⟩ := Finset.mem_image.mp hp
      rw [← hx2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, hS, hD, hE] at h
  omega

/-- Pairs of positions in a progression of `k` terms. -/
def slots (k : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.range k).sigma fun j => Finset.range j

theorem slots_card (k : ℕ) : (slots k).card * 2 = k * (k - 1) := by
  simp only [slots, Finset.card_sigma, Finset.card_range]
  exact Finset.sum_range_id_mul_two k

theorem few_bad {t : ℕ} (K N : ℕ) (c : ℕ → Fin t)
    (h : ∀ a d, 0 < d → a + K * d < N → ∃ i j, i < j ∧ j < K + 1 ∧ c (a + i * d) = c (a + j * d)) :
    (progs K N).card ≤ (slots (K + 1)).card * (equalPairs N c).card := by
  let T : (Σ _ : ℕ, ℕ) → Finset (Σ _ : ℕ, ℕ) := fun s => (progs K N).filter fun p =>
    c (p.1 - K * p.2 + s.2 * p.2) = c (p.1 - K * p.2 + s.1 * p.2)
  have hmem : ∀ p ∈ progs K N, 0 < p.2 ∧ K * p.2 ≤ p.1 ∧ p.1 < N := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Icc] at h2
    refine ⟨h2.1, ?_, h1⟩
    calc K * p.2 ≤ K * (p.1 / K) := Nat.mul_le_mul_left _ h2.2
      _ ≤ p.1 := Nat.mul_div_le _ _
  have hcover : progs K N ⊆ (slots (K + 1)).biUnion T := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hmem p hp
    obtain ⟨i, j, hij, hj, hcij⟩ := h (p.1 - K * p.2) p.2 h1 (by omega)
    rw [Finset.mem_biUnion]
    refine ⟨⟨j, i⟩, ?_, Finset.mem_filter.mpr ⟨hp, hcij⟩⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hij⟩
  refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
  rintro ⟨j, i⟩ hs
  obtain ⟨hj, hij⟩ := Finset.mem_sigma.mp hs
  rw [Finset.mem_range] at hj hij
  simp only at hj hij
  apply Finset.card_le_card_of_injOn
    (fun p : (Σ _ : ℕ, ℕ) => (p.1 - K * p.2 + i * p.2, p.1 - K * p.2 + j * p.2))
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨h1, h2, h3⟩ := hmem p hp1
    have h4 : i * p.2 < j * p.2 := Nat.mul_lt_mul_of_pos_right hij h1
    have h5 : j * p.2 ≤ K * p.2 := Nat.mul_le_mul_right _ (by omega)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_, hp2⟩)
    · exact Finset.mem_range.mpr (by simp only; omega)
    · exact Finset.mem_range.mpr (by simp only; omega)
    · simp only
      omega
  · rintro ⟨b, d⟩ hp ⟨b', d'⟩ hp' heq
    obtain ⟨h1, h2, h3⟩ := hmem _ (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
    obtain ⟨h1', h2', h3'⟩ := hmem _ (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).1
    simp only [Prod.mk.injEq] at heq h1 h2 h3 h1' h2' h3'
    obtain ⟨e1, e2⟩ := heq
    obtain ⟨g, rfl⟩ : ∃ g, j = i + g := ⟨j - i, by omega⟩
    have hg : 0 < g := by omega
    rw [Nat.add_mul, Nat.add_mul] at e2
    have e3 : g * d = g * d' := by omega
    have e4 : d = d' := Nat.eq_of_mul_eq_mul_left hg e3
    subst e4
    have e5 : b = b' := by omega
    subst e5
    rfl

theorem forces_large (k t : ℕ) (hk : 3 ≤ k) (ht : 2 * t = k * (k - 1) ^ 2) :
    RainbowForces k t := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at ht
  have hK : 2 ≤ K := by omega
  have ht0 : K < t := by nlinarith
  refine ⟨by omega, ?_⟩
  intro n hn c hc
  by_contra hcon
  have hbad : ∀ a d, 0 < d → a + K * d < t * n →
      ∃ i j, i < j ∧ j < K + 1 ∧ c (a + i * d) = c (a + j * d) := by
    intro a d hd hlt
    by_contra h1
    apply hcon
    refine ⟨a, d, hd, by simpa using hlt, ?_⟩
    intro i j hij hj heq
    exact h1 ⟨i, j, hij, hj, heq⟩
  have h1 := few_bad K (t * n) c hbad
  have h2 := slots_card (K + 1)
  have h3 := equalPairs_card c hc
  have h4 := progs_lower K (t * n) (by omega)
  rw [Nat.add_sub_cancel] at h2
  set S := (progs K (t * n)).card
  set E := (equalPairs (t * n) c).card
  set P := (slots (K + 1)).card
  have hN : 0 < t * n := Nat.mul_pos (by omega) hn
  have k1 : 4 * K * S ≤ (K + 1) * K ^ 2 * (2 * E) := by
    calc 4 * K * S ≤ 4 * K * (P * E) := Nat.mul_le_mul_left _ h1
      _ = K * (P * 2) * (2 * E) := by ring
      _ = (K + 1) * K ^ 2 * (2 * E) := by rw [h2]; ring
  have k2 : (K + 1) * K ^ 2 * (2 * E) + 2 * t * (t * n) ≤ 2 * (t * n) ^ 2 := by
    calc (K + 1) * K ^ 2 * (2 * E) + 2 * t * (t * n) = 2 * t * (2 * E + t * n) := by rw [ht]; ring
      _ ≤ 2 * t * (t * n * n) := Nat.mul_le_mul_left _ h3
      _ = 2 * (t * n) ^ 2 := by ring
  have k3 : t * (t * n) ≤ K * (t * n) := by nlinarith
  have k4 := Nat.le_of_mul_le_mul_right k3 hN
  omega


/-- On one side of the center: a long run passes the square of a multiple of the difference. -/
theorem side_crossing (h K d w : ℕ) (hd : 0 < d) (hK : 2 * h ≤ K + 1) (hh : 0 < h)
    (hw : w + K * d < h * (h + 1)) :
    ∃ r, 0 < r ∧ r * d ≤ h ∧ w < (r * d) ^ 2 ∧ (r * d) ^ 2 ≤ w + K * d := by
  classical
  have hex : ∃ r, h < r * d ∨ w < (r * d) ^ 2 := ⟨h + 1, Or.inl (by nlinarith)⟩
  set r := Nat.find hex with hr
  have hspec := Nat.find_spec hex
  rw [← hr] at hspec
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0] at hspec
      simp at hspec
    · exact h0
  obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hmin := Nat.find_min hex (m := q) (by omega)
  rw [not_or, not_lt, not_lt] at hmin
  obtain ⟨m1, m2⟩ := hmin
  rw [hq] at hspec
  by_cases h1 : (q + 1) * d ≤ h
  · have h2 : w < ((q + 1) * d) ^ 2 := hspec.resolve_left (by omega)
    refine ⟨q + 1, by omega, h1, h2, ?_⟩
    by_contra h3
    rw [not_le] at h3
    have h4 : K * d < (2 * q + 1) * d * d := by nlinarith
    have h5 : K < (2 * q + 1) * d := Nat.lt_of_mul_lt_mul_right h4
    nlinarith
  · exfalso
    rw [not_le] at h1
    obtain ⟨x, hx⟩ : ∃ x, h = q * d + x := ⟨h - q * d, by omega⟩
    have hxd : x + 1 ≤ d := by
      rw [hx, Nat.add_mul, Nat.one_mul] at h1
      omega
    obtain ⟨y, hy⟩ : ∃ y, d = x + 1 + y := ⟨d - (x + 1), by omega⟩
    have h6 : (2 * h - 1) * d ≤ K * d := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
    have h7 : 2 * h - 1 = 2 * g + 1 := by omega
    rw [h7] at h6
    have h8 : (2 * g + 1) * (x + 1) ≤ (2 * g + 1) * d := Nat.mul_le_mul_left _ hxd
    set Q := q * d with hQ
    have h9 : h * (h + 1) = Q ^ 2 + x * (2 * Q + x) + h := by rw [hx]; ring
    have h10 : x * (2 * Q + x) + h ≤ (2 * g + 1) * (x + 1) := by
      have h11 : g + 1 = Q + x := by omega
      have h12 : (2 * g + 1) * (x + 1) + (x + 1) = 2 * (g + 1) * (x + 1) := by ring
      rw [h11] at h12
      nlinarith [Nat.zero_le (x * x), Nat.le_mul_self x]
    omega

/-- The index of the block that contains the distance `w` from the center. -/
noncomputable def blockIndex (w : ℕ) : ℕ :=
  Nat.find (⟨w + 1, by nlinarith⟩ : ∃ j, w < j * (j + 1))

theorem blockIndex_eq {w j : ℕ} (h1 : j * j ≤ w + j) (h2 : w < j * j + j) :
    blockIndex w = j := by
  have h3 : w < j * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact h2
  have hex : ∃ j, w < j * (j + 1) := ⟨j, h3⟩
  have h4 : blockIndex w ≤ j := Nat.find_min' hex h3
  have h5 : w < blockIndex w * (blockIndex w + 1) := Nat.find_spec hex
  by_contra hne
  have h6 : blockIndex w + 1 ≤ j := by omega
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h7 : blockIndex w ≤ i := by omega
  have h8 : blockIndex w * (blockIndex w + 1) ≤ i * (i + 1) := Nat.mul_le_mul h7 (by omega)
  rw [hi] at h1
  nlinarith

theorem blockIndex_spec (w : ℕ) : blockIndex w * blockIndex w ≤ w + blockIndex w ∧
    w < blockIndex w * blockIndex w + blockIndex w ∧ 0 < blockIndex w := by
  have hex : ∃ j, w < j * (j + 1) := ⟨w + 1, by nlinarith⟩
  have h5 : w < blockIndex w * (blockIndex w + 1) := Nat.find_spec hex
  have h0 : 0 < blockIndex w := by
    rcases Nat.eq_zero_or_pos (blockIndex w) with h | h
    · rw [h] at h5
      omega
    · exact h
  refine ⟨?_, by rw [Nat.mul_add, Nat.mul_one] at h5; exact h5, h0⟩
  by_contra hcon
  obtain ⟨i, hi⟩ : ∃ i, blockIndex w = i + 1 := ⟨blockIndex w - 1, by omega⟩
  have h6 : ¬ w < i * (i + 1) := Nat.find_min hex (m := i) (by
    show i < blockIndex w
    omega)
  rw [hi] at hcon
  apply h6
  nlinarith

/-- The distance of a position from the center `L`. -/
def centerDist (L x : ℕ) : ℕ := if L ≤ x then x - L else L - 1 - x

/-- The representative of the color of a position: its partner in the left half of its block, or the
position itself. -/
noncomputable def rep (L x : ℕ) : ℕ :=
  if L ≤ x then
    if blockIndex (x - L) * blockIndex (x - L) ≤ x - L then x - blockIndex (x - L) else x
  else
    if L - 1 - x < blockIndex (L - 1 - x) * blockIndex (L - 1 - x) then x - blockIndex (L - 1 - x)
    else x

theorem rep_right (L : ℕ) {j u : ℕ} (hu : u < j) :
    rep L (L + j * j - j + u) = rep L (L + j * j + u) := by
  have hjj : j ≤ j * j := Nat.le_mul_self j
  have e1 : L + j * j + u - L = j * j + u := by omega
  have e2 : L + j * j - j + u - L = j * j - j + u := by omega
  have b1 : blockIndex (j * j + u) = j := blockIndex_eq (by omega) (by omega)
  have b2 : blockIndex (j * j - j + u) = j := blockIndex_eq (by omega) (by omega)
  have r1 : rep L (L + j * j - j + u) = L + j * j - j + u := by
    unfold rep
    rw [if_pos (show L ≤ L + j * j - j + u by omega), e2, b2,
      if_neg (show ¬ j * j ≤ j * j - j + u by omega)]
  have r2 : rep L (L + j * j + u) = L + j * j + u - j := by
    unfold rep
    rw [if_pos (show L ≤ L + j * j + u by omega), e1, b1,
      if_pos (show j * j ≤ j * j + u by omega)]
  rw [r1, r2]
  omega

theorem rep_left (L : ℕ) {j u : ℕ} (hu : u < j) (hj : j * j + j ≤ L) :
    rep L (L - j * j - j + u) = rep L (L - j * j + u) := by
  have hjj : j ≤ j * j := Nat.le_mul_self j
  have e1 : L - 1 - (L - j * j + u) = j * j - 1 - u := by omega
  have e2 : L - 1 - (L - j * j - j + u) = j * j + j - 1 - u := by omega
  have b1 : blockIndex (j * j - 1 - u) = j := blockIndex_eq (by omega) (by omega)
  have b2 : blockIndex (j * j + j - 1 - u) = j := blockIndex_eq (by omega) (by omega)
  have r1 : rep L (L - j * j - j + u) = L - j * j - j + u := by
    unfold rep
    rw [if_neg (show ¬ L ≤ L - j * j - j + u by omega), e2, b2,
      if_neg (show ¬ j * j + j - 1 - u < j * j by omega)]
  have r2 : rep L (L - j * j + u) = L - j * j + u - j := by
    unfold rep
    rw [if_neg (show ¬ L ≤ L - j * j + u by omega), e1, b1,
      if_pos (show j * j - 1 - u < j * j by omega)]
  rw [r1, r2]
  omega

/-- A color is used at most twice: at its representative and at one further position. -/
theorem rep_fiber {h L x : ℕ} (hL : L = h * (h + 1)) :
    x = rep L x ∨ x = rep L x + blockIndex (centerDist L (rep L x)) := by
  by_cases hx : L ≤ x
  · obtain ⟨b1, b2, b3⟩ := blockIndex_spec (x - L)
    set j := blockIndex (x - L) with hj
    by_cases h1 : j * j ≤ x - L
    · right
      have hjj : j ≤ j * j := Nat.le_mul_self j
      have e : rep L x = x - j := by rw [rep, if_pos hx, ← hj, if_pos h1]
      have e2 : centerDist L (x - j) = x - L - j := by rw [centerDist, if_pos (by omega)]; omega
      have e3 : blockIndex (x - L - j) = j := blockIndex_eq (by omega) (by omega)
      rw [e, e2, e3]
      omega
    · left
      rw [rep, if_pos hx, ← hj, if_neg h1]
  · obtain ⟨b1, b2, b3⟩ := blockIndex_spec (L - 1 - x)
    set j := blockIndex (L - 1 - x) with hj
    by_cases h1 : L - 1 - x < j * j
    · right
      have hjh : j ≤ h := by
        by_contra hcon
        have h2 : h + 1 ≤ j := by omega
        obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h3 : h * (h + 1) ≤ i * (i + 1) := Nat.mul_le_mul (by omega) (by omega)
        rw [hi] at b1
        have h4 : (i + 1) * (i + 1) = i * (i + 1) + (i + 1) := by ring
        omega
      have hjL : j * j + j ≤ L := by
        have : j * (j + 1) ≤ h * (h + 1) := Nat.mul_le_mul hjh (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      have e : rep L x = x - j := by rw [rep, if_neg hx, ← hj, if_pos h1]
      have e2 : centerDist L (x - j) = L - 1 - x + j := by
        rw [centerDist, if_neg (by omega)]
        omega
      have e3 : blockIndex (L - 1 - x + j) = j := blockIndex_eq (by omega) (by omega)
      rw [e, e2, e3]
      omega
    · left
      rw [rep, if_neg hx, ← hj, if_neg h1]

/-- A progression that passes the middle of a suitable block meets two matching positions. -/
theorem cross_pair (f : ℕ → ℕ) {a d K M r : ℕ} (hr : 0 < r) (hrK : r ≤ K)
    (hM : r * d ≤ M) (hf : ∀ u < r * d, f (M - r * d + u) = f (M + u)) (h1 : a < M)
    (h2 : M ≤ a + K * d) : ∃ i j, i < j ∧ j ≤ K ∧ f (a + i * d) = f (a + j * d) := by
  classical
  have hex : ∃ i, M ≤ a + i * d := ⟨K, h2⟩
  set i0 := Nat.find hex with hi0
  have hs : M ≤ a + i0 * d := Nat.find_spec hex
  have hle : i0 ≤ K := Nat.find_min' hex h2
  have hpos : 0 < i0 := by
    rcases Nat.eq_zero_or_pos i0 with h | h
    · rw [h] at hs
      omega
    · exact h
  obtain ⟨q, hq⟩ : ∃ q, i0 = q + 1 := ⟨i0 - 1, by omega⟩
  have hmin : ¬ M ≤ a + q * d := Nat.find_min hex (m := q) (by omega)
  rw [hq, Nat.add_mul, Nat.one_mul] at hs
  obtain ⟨u0, hu0⟩ : ∃ u0, a + (q * d + d) = M + u0 := ⟨a + (q * d + d) - M, by omega⟩
  have hu0d : u0 < d := by omega
  obtain ⟨e, he1, he2, he3⟩ : ∃ e, r ≤ q + 1 + e ∧ q + 1 + e ≤ K ∧ e + 1 ≤ r := by
    by_cases h : r ≤ q + 1
    · exact ⟨0, by omega, by omega, by omega⟩
    · exact ⟨r - (q + 1), by omega, by omega, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, q + 1 + e = i + r := ⟨q + 1 + e - r, by omega⟩
  refine ⟨i, i + r, by omega, by omega, ?_⟩
  have k1 : a + (i + r) * d = M + (u0 + e * d) := by
    rw [← hi]
    have : (q + 1 + e) * d = q * d + d + e * d := by ring
    omega
  have k2 : u0 + e * d < r * d := by
    have : (e + 1) * d ≤ r * d := Nat.mul_le_mul_right _ he3
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have k3 : a + i * d = M - r * d + (u0 + e * d) := by
    rw [Nat.add_mul] at k1
    omega
  rw [k1, k3]
  exact hf _ k2

/-- Every progression with `k` terms in the whole interval meets two matching positions. -/
theorem block_pair {m h K L a d : ℕ} (hm : 0 < m) (hL : L = h * (h + 1))
    (hcase : (h = m ∧ K = 2 * m) ∨ (h + 1 = m ∧ K + 1 = 2 * m)) (hd : 0 < d)
    (hlt : a + K * d < L + m * (m + 1)) :
    ∃ i j, i < j ∧ j ≤ K ∧ rep L (a + i * d) = rep L (a + j * d) := by
  have right : ∀ r, 0 < r → r * d ≤ m → a < L + (r * d) ^ 2 → L + (r * d) ^ 2 ≤ a + K * d →
      ∃ i j, i < j ∧ j ≤ K ∧ rep L (a + i * d) = rep L (a + j * d) := by
    intro r hr h1 h2 h3
    have h4 : r ≤ r * d := Nat.le_mul_of_pos_right r hd
    rw [pow_two] at h2 h3
    have h5 : r * d ≤ r * d * (r * d) := Nat.le_mul_self _
    refine cross_pair (rep L) hr (by omega) (by omega) ?_ h2 h3
    intro u hu
    exact rep_right L hu
  have left : ∀ r, 0 < r → r * d ≤ h → a + (r * d) ^ 2 < L → L ≤ a + K * d + (r * d) ^ 2 →
      ∃ i j, i < j ∧ j ≤ K ∧ rep L (a + i * d) = rep L (a + j * d) := by
    intro r hr h1 h2 h3
    have h4 : r ≤ r * d := Nat.le_mul_of_pos_right r hd
    rw [pow_two] at h2 h3
    have h5 : r * d * (r * d) + r * d ≤ L := by
      have : r * d * (r * d + 1) ≤ h * (h + 1) := Nat.mul_le_mul h1 (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    refine cross_pair (rep L) hr (by omega) (M := L - r * d * (r * d)) (by omega) ?_
      (by omega) (by omega)
    intro u hu
    exact rep_left L hu h5
  by_cases h1 : L ≤ a
  · obtain ⟨r, r1, r2, r3, r4⟩ := side_crossing m K d (a - L) hd (by omega) hm (by omega)
    exact right r r1 r2 (by omega) (by omega)
  · by_cases h2 : a + K * d < L
    · have hh : 0 < h := by
        rcases Nat.eq_zero_or_pos h with h0 | h0
        · rw [h0] at hL
          omega
        · exact h0
      obtain ⟨r, r1, r2, r3, r4⟩ := side_crossing h K d (L - 1 - (a + K * d)) hd (by omega) hh
        (by omega)
      exact left r r1 r2 (by omega) (by omega)
    · rw [not_le] at h1
      rw [not_lt] at h2
      by_cases h3 : d ≤ h
      · by_cases h4 : a + d ^ 2 < L
        · exact left 1 one_pos (by omega) (by rw [Nat.one_mul]; exact h4)
            (by rw [Nat.one_mul]; omega)
        · by_cases h5 : L + d ^ 2 ≤ a + K * d
          · exact right 1 one_pos (by omega) (by rw [Nat.one_mul]; omega)
              (by rw [Nat.one_mul]; exact h5)
          · exfalso
            have h6 : K * d < 2 * d * d := by
              have : d ^ 2 = d * d := pow_two d
              have h7 : 2 * d * d = d * d + d * d := by ring
              omega
            have h8 := Nat.lt_of_mul_lt_mul_right h6
            omega
      · by_cases h4 : d ≤ m
        · have h5 : d = m ∧ h + 1 = m ∧ K + 1 = 2 * m := by omega
          obtain ⟨h5, h6, h7⟩ := h5
          by_cases h8 : L + d ^ 2 ≤ a + K * d
          · exact right 1 one_pos (by omega) (by rw [Nat.one_mul]; omega)
              (by rw [Nat.one_mul]; exact h8)
          · exfalso
            have h9 : K = 2 * h + 1 := by omega
            have h10 : d = h + 1 := by omega
            have h11 : K * d = L + d ^ 2 := by rw [h9, h10, hL]; ring
            omega
        · exfalso
          have h5 : K * (m + 1) ≤ K * d := Nat.mul_le_mul_left _ (by omega)
          rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
          · have h6 : K * (m + 1) = L + m * (m + 1) := by rw [c2, hL, c1]; ring
            omega
          · have h6 : K = 2 * h + 1 := by omega
            have h7 : L + m * (m + 1) ≤ K * (m + 1) := by
              rw [hL, h6, ← c1]
              nlinarith
            omega

/-- Colors that occur at most twice can be merged so that every color occurs exactly twice. -/
theorem merge_colors (f : ℕ → ℕ) : ∀ (t : ℕ) (A : Finset ℕ), A.card = 2 * t →
    (∀ v, (A.filter fun x => f x = v).card ≤ 2) →
    ∃ c : ℕ → ℕ, (∀ x ∈ A, c x < t) ∧ (∀ b < t, (A.filter fun x => c x = b).card = 2) ∧
      ∀ x ∈ A, ∀ y ∈ A, f x = f y → c x = c y := by
  intro t
  induction t with
  | zero =>
    intro A hA _
    have h0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h0
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ t ih =>
    intro A hA hf
    obtain ⟨x, hx, y, hy, hxy, huse⟩ : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧
        ∀ u ∈ A, (f u = f x ∨ f u = f y) → u = x ∨ u = y := by
      by_cases hpair : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ f x = f y
      · obtain ⟨x, hx, y, hy, hxy, hfe⟩ := hpair
        refine ⟨x, hx, y, hy, hxy, ?_⟩
        intro u hu hfu
        have hfu' : f u = f x := by
          rcases hfu with h | h
          · exact h
          · exact h.trans hfe.symm
        by_contra hcon
        rw [not_or] at hcon
        have hsub : ({x, y, u} : Finset ℕ) ⊆ A.filter fun z => f z = f x := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hx, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hy, hfe.symm⟩
          · exact Finset.mem_filter.mpr ⟨hu, hfu'⟩
        have h1 := Finset.card_le_card hsub
        have h2 : ({x, y, u} : Finset ℕ).card = 3 :=
          Finset.card_eq_three.mpr ⟨x, y, u, hxy, fun h => hcon.1 h.symm, fun h => hcon.2 h.symm, rfl⟩
        have h3 := hf (f x)
        omega
      · have h1 : 1 < A.card := by omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
        refine ⟨x, hx, y, hy, hxy, ?_⟩
        intro u hu hfu
        rcases hfu with h | h
        · left
          by_contra hne
          exact hpair ⟨u, hu, x, hx, hne, h⟩
        · right
          by_contra hne
          exact hpair ⟨u, hu, y, hy, hne, h⟩
    have hcard : ((A.erase x).erase y).card = 2 * t := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
        Finset.card_erase_of_mem hx]
      omega
    obtain ⟨c, c1, c2, c3⟩ := ih ((A.erase x).erase y) hcard (fun v =>
      (Finset.card_le_card (Finset.filter_subset_filter _
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))).trans (hf v))
    have hmem : ∀ u ∈ A, ¬(u = x ∨ u = y) → u ∈ (A.erase x).erase y := by
      intro u hu hne
      rw [not_or] at hne
      exact Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, hu⟩⟩
    refine ⟨fun u => if u = x ∨ u = y then t else c u, ?_, ?_, ?_⟩
    · intro u hu
      by_cases h : u = x ∨ u = y
      · simp only [if_pos h]
        omega
      · simp only [if_neg h]
        have := c1 u (hmem u hu h)
        omega
    · intro b hb
      by_cases hbt : b = t
      · have : (A.filter fun u => (if u = x ∨ u = y then t else c u) = b) = {x, y} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hu, h1⟩
            by_contra h
            rw [if_neg h] at h1
            have := c1 u (hmem u hu h)
            omega
          · intro h
            refine ⟨?_, by rw [if_pos h, hbt]⟩
            rcases h with rfl | rfl
            · exact hx
            · exact hy
        rw [this, Finset.card_pair hxy]
      · rw [← c2 b (by omega)]
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hu, h1⟩
          by_cases h : u = x ∨ u = y
          · rw [if_pos h] at h1
            omega
          · rw [if_neg h] at h1
            rw [not_or] at h
            exact ⟨⟨h.2, h.1, hu⟩, h1⟩
        · rintro ⟨⟨h1, h2, hu⟩, h3⟩
          have h : ¬(u = x ∨ u = y) := not_or.mpr ⟨h2, h1⟩
          exact ⟨hu, by rw [if_neg h]; exact h3⟩
    · intro u hu v hv huv
      by_cases h : u = x ∨ u = y
      · have h' : v = x ∨ v = y := by
          apply huse v hv
          rcases h with rfl | rfl
          · exact Or.inl huv.symm
          · exact Or.inr huv.symm
        simp only [if_pos h, if_pos h']
      · have h' : ¬(v = x ∨ v = y) := by
          intro h'
          apply h
          apply huse u hu
          rcases h' with rfl | rfl
          · exact Or.inl huv
          · exact Or.inr huv
        simp only [if_neg h, if_neg h']
        exact c3 u (hmem u hu h) v (hmem v hv h') huv

theorem not_forces {k t : ℕ} (hk : 3 ≤ k) (ht : t ≤ k ^ 2 / 4) : ¬RainbowForces k t := by
  rintro ⟨ht0, hforce⟩
  obtain ⟨m, h, hm, hcase, hT⟩ : ∃ m h, 0 < m ∧
      ((h = m ∧ k - 1 = 2 * m) ∨ (h + 1 = m ∧ k - 1 + 1 = 2 * m)) ∧
      2 * (k ^ 2 / 4) = h * (h + 1) + m * (m + 1) := by
    rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
    · refine ⟨m, m - 1, by omega, Or.inr ⟨by omega, by omega⟩, ?_⟩
      obtain ⟨g, rfl⟩ : ∃ g, m = g + 1 := ⟨m - 1, by omega⟩
      have : k ^ 2 = 4 * (g + 1) ^ 2 := by rw [hm]; ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num), Nat.add_sub_cancel]
      ring
    · refine ⟨m, m, by omega, Or.inl ⟨rfl, by omega⟩, ?_⟩
      have : k ^ 2 = 1 + 4 * (m * (m + 1)) := by rw [hm]; ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
      omega
  set L := h * (h + 1) with hL
  obtain ⟨c, c1, c2, c3⟩ := merge_colors (rep L) t (Finset.range (t * 2))
    (by rw [Finset.card_range]; omega) (by
      intro v
      have hsub : ((Finset.range (t * 2)).filter fun x => rep L x = v) ⊆
          {v, v + blockIndex (centerDist L v)} := by
        intro x hx
        have h1 := (Finset.mem_filter.mp hx).2
        have h2 := rep_fiber (x := x) hL
        rw [h1] at h2
        simpa using h2
      exact (Finset.card_le_card hsub).trans Finset.card_le_two)
  let c' : ℕ → Fin t := fun x => if hx : c x < t then ⟨c x, hx⟩ else ⟨0, ht0⟩
  have hc' : ∀ x ∈ Finset.range (t * 2), (c' x).val = c x := by
    intro x hx
    simp only [c', dif_pos (c1 x hx)]
  obtain ⟨a, d, hd, hlt, hrain⟩ := hforce 2 (by norm_num) c' (by
    intro b
    refine Eq.trans (congrArg Finset.card ?_) (c2 b.val b.isLt)
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, h1⟩
      exact ⟨hx, by rw [← hc' x hx, h1]⟩
    · rintro ⟨hx, h1⟩
      exact ⟨hx, Fin.ext (by rw [hc' x hx, h1])⟩)
  obtain ⟨i, j, hij, hj, hrep⟩ := block_pair (a := a) hm hL hcase hd (by omega)
  apply hrain i j hij (by omega)
  have hj' : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right _ hj
  have hi' : i * d ≤ j * d := Nat.mul_le_mul_right _ hij.le
  have m1 : a + i * d ∈ Finset.range (t * 2) := Finset.mem_range.mpr (by omega)
  have m2 : a + j * d ∈ Finset.range (t * 2) := Finset.mem_range.mpr (by omega)
  apply Fin.ext
  rw [hc' _ m1, hc' _ m2]
  exact c3 _ m1 _ m2 hrep

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro k hk
  have heven : 2 ∣ k * (k - 1) ^ 2 := by
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_two, ← Nat.mul_assoc]
    apply Dvd.dvd.mul_right
    rw [Nat.mul_comm]
    exact (Nat.even_mul_succ_self K).two_dvd
  obtain ⟨t, ht⟩ := heven
  have hex : ∃ u, RainbowForces k u := ⟨t, forces_large k t hk ht.symm⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun u hu => Nat.find_min' hex hu⟩, ?_⟩
  by_contra hcon
  exact not_forces hk (not_lt.mp hcon) (Nat.find_spec hex)
