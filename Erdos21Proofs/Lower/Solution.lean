/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Inaccessible-Aleph.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Solution: Erdős Problem 21, Erdős–Lovász lower bound

Sorry-free Lean 4 proof of `Erdos21.erdos_21.variants.lower` (\frac{8}{3}n - 3 \le f(n)).
-/

@[expose] public section

namespace Erdos21

/-- An Erdős–Lovász family of order `n`: an intersecting family of `n`-sets such that every set
of size at most `n - 1` is disjoint from some member. -/
def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

/-- `f n` is the minimal size of an Erdős–Lovász family of order `n`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}

/--
For every `n ≥ 1`, an Erdős–Lovász family of order `n` exists (witnessed by all `n`-element
subsets of `Finset.range (2 * n - 1)`).

- **Intuition**: any two `n`-subsets of a `(2n - 1)`-element set must intersect by pigeonhole
  (`|A| + |B| = 2n > 2n - 1`), and removing any set `S` of size `≤ n - 1` leaves at least `n`
  vertices, which contain a disjoint `n`-subset.
- **Necessity of hypotheses**:
  - Without `1 ≤ n`, when `n = 0` no Erdős–Lovász family exists: every member would be `∅`,
    violating self-intersection `(∅ ∩ ∅).Nonempty`.
-/
lemma exists_isErdosLovaszFamily {n : ℕ} (hn : 1 ≤ n) :
    ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F := by
  refine ⟨(Finset.range (2 * n - 1)).powersetCard n, ?_, ?_, ?_⟩
  · intro A hA
    exact (Finset.mem_powersetCard.mp hA).2
  · intro A hA B hB
    have ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    have ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
    have hunion : (A ∪ B).card ≤ 2 * n - 1 := by
      calc
        (A ∪ B).card ≤ (Finset.range (2 * n - 1)).card :=
          Finset.card_le_card (Finset.union_subset hAsub hBsub)
        _ = 2 * n - 1 := Finset.card_range _
    have hinc := Finset.card_union_add_card_inter A B
    exact Finset.card_pos.mp (by omega)
  · intro S hS
    have hsd := Finset.card_sdiff_add_card_inter (Finset.range (2 * n - 1)) S
    have hint : ((Finset.range (2 * n - 1)) ∩ S).card ≤ S.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hr : (Finset.range (2 * n - 1)).card = 2 * n - 1 := Finset.card_range _
    have hU : n ≤ ((Finset.range (2 * n - 1)) \ S).card := by omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hU
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨hAsub.trans Finset.sdiff_subset, hAcard⟩, ?_⟩
    exact Finset.disjoint_left.mpr fun x hxS hxA =>
      (Finset.mem_sdiff.mp (hAsub hxA)).2 hxS

/--
Greedy high-degree vertex removal: for any threshold `d ≥ 1` and finite family `G`, there exists
a vertex set `X` such that removing all edges meeting `X` eliminates at least `d` edges per vertex
of `X` (`d * X.card + G'.card ≤ G.card`) and leaves every vertex with degree strictly less than `d`
in the residual family `G'`.

- **Intuition**: by strong induction on `G.card`, as long as some vertex `v` lies in at least `d`
  edges of `G`, add `v` to `X` and delete those `≥ d` edges; the residual family strictly shrinks.
- **Necessity of hypotheses**:
  - Without `1 ≤ d`, when `d = 0` no vertex can have degree `< 0`, so the conclusion fails for
    every family `G` (even `G = ∅`).
-/
lemma exists_greedy_removal (d : ℕ) (hd : 1 ≤ d) (G : Finset (Finset ℕ)) :
    ∃ X : Finset ℕ,
      d * X.card + (G.filter (fun A => Disjoint X A)).card ≤ G.card ∧
      ∀ v : ℕ, ((G.filter (fun A => Disjoint X A)).filter (fun A => v ∈ A)).card < d := by
  induction hcard : G.card using Nat.strong_induction_on generalizing G with
  | ind m ih =>
    by_cases hdeg : ∀ v : ℕ, (G.filter (fun A => v ∈ A)).card < d
    · have hG0 : G.filter (fun A => Disjoint (∅ : Finset ℕ) A) = G := by simp
      refine ⟨∅, ?_, ?_⟩
      · rw [hG0]
        simp [hcard]
      · rw [hG0]
        exact hdeg
    · push Not at hdeg
      obtain ⟨v, hv⟩ := hdeg
      let G₁ := G.filter (fun A => ¬ v ∈ A)
      have hsplit : (G.filter (fun A => v ∈ A)).card + G₁.card = G.card :=
        Finset.card_filter_add_card_filter_not (fun A => v ∈ A)
      have hlt : G₁.card < m := by omega
      obtain ⟨X₁, hX₁_card, hX₁_deg⟩ := ih G₁.card hlt G₁ rfl
      have hfilt : G.filter (fun A => Disjoint (insert v X₁) A) =
          G₁.filter (fun A => Disjoint X₁ A) := by
        ext A
        simp [G₁, Finset.disjoint_insert_left, and_assoc]
      refine ⟨insert v X₁, ?_, ?_⟩
      · rw [hfilt]
        have hins := Finset.card_insert_le v X₁
        have hmul : d * (insert v X₁).card ≤ d * X₁.card + d := by
          calc
            d * (insert v X₁).card ≤ d * (X₁.card + 1) :=
              Nat.mul_le_mul_left d hins
            _ = d * X₁.card + d := by ring
        omega
      · rw [hfilt]
        exact hX₁_deg

/--
Maximum-degree size bound for intersecting `n`-uniform families: if `G` is a nonempty pairwise
intersecting family of `n`-sets and every vertex has degree at most `d + 1` in `G`, then
`G.card ≤ d * n + 1`.

- **Intuition**: fix any edge `A ∈ G` (`|A| = n`). Every other edge `B ∈ G.erase A` intersects
  `A`, and each of the `n` vertices `v ∈ A` lies in at most `(d + 1) - 1 = d` edges of
  `G.erase A`, so `|G.erase A| ≤ d * n`, hence `|G| ≤ d * n + 1`.
- **Necessity of hypotheses**:
  - Without `G.Nonempty`, if `G = ∅` the bound still holds trivially (`0 ≤ d * n + 1`), but the
    proof picks a base edge `A ∈ G`; more importantly, without pairwise intersection, arbitrarily
    many disjoint `n`-sets have maximum degree `1` (`d = 0`) yet unbounded cardinality.
  - Without `∀ A ∈ G, A.card = n` (or `≤ n`), a single large edge `A` can intersect arbitrarily
    many degree-`2` edges (`d = 1`), violating `G.card ≤ n + 1`.
-/
lemma card_le_of_max_deg {n d : ℕ} {G : Finset (Finset ℕ)}
    (hne : G.Nonempty)
    (hcard : ∀ A ∈ G, A.card = n)
    (hinter : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hdeg : ∀ v : ℕ, (G.filter (fun A => v ∈ A)).card ≤ d + 1) :
    G.card ≤ d * n + 1 := by
  obtain ⟨A, hA⟩ := hne
  have hA_card : A.card = n := hcard A hA
  have herase : (G.erase A).card + 1 = G.card := Finset.card_erase_add_one hA
  have hsub : G.erase A ⊆ A.biUnion (fun v => (G.erase A).filter (fun B => v ∈ B)) := by
    intro B hB
    obtain ⟨v, hv⟩ := hinter A hA B (Finset.mem_of_mem_erase hB)
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_filter.mpr ⟨hB, hvB⟩⟩
  have hbi : (G.erase A).card ≤ ∑ v ∈ A, ((G.erase A).filter (fun B => v ∈ B)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hdeg' : ∀ v ∈ A, ((G.erase A).filter (fun B => v ∈ B)).card ≤ d := by
    intro v hv
    rw [Finset.filter_erase]
    have hmem : A ∈ G.filter (fun B => v ∈ B) := Finset.mem_filter.mpr ⟨hA, hv⟩
    have hc := Finset.card_erase_add_one hmem
    have hd := hdeg v
    omega
  have hsum : ∑ v ∈ A, ((G.erase A).filter (fun B => v ∈ B)).card ≤ ∑ _v ∈ A, d :=
    Finset.sum_le_sum hdeg'
  rw [Finset.sum_const_nat (fun _ _ => rfl), hA_card, mul_comm] at hsum
  omega

/--
Pairing-cover bound for intersecting families: every finite pairwise intersecting family `G` of
nonempty sets admits a hitting set `T` with `2 * T.card ≤ G.card + 1`.

- **Intuition**: by strong induction on `G.card`, repeatedly pick two distinct edges `A, B ∈ G`,
  place a common vertex `x ∈ A ∩ B` into `T`, and delete both `A` and `B`. Each vertex covers at
  least `2` edges except possibly the last leftover edge, giving `T.card ≤ ⌈G.card / 2⌉`.
- **Necessity of hypotheses**:
  - Without pairwise intersection, `G = {{0}, {1}, {2}, {3}}` requires `T.card ≥ 4`, violating
    `2 * 4 ≤ 4 + 1`.
  - Without nonemptiness, `G = {∅}` has no hitting set at all (`Disjoint T ∅` holds for every `T`).
-/
lemma exists_cover_of_intersecting (G : Finset (Finset ℕ))
    (hne : ∀ A ∈ G, A.Nonempty)
    (hinter : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) :
    ∃ T : Finset ℕ, 2 * T.card ≤ G.card + 1 ∧ ∀ A ∈ G, ¬ Disjoint T A := by
  induction hcard : G.card using Nat.strong_induction_on generalizing G with
  | ind m ih =>
    have hcases : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
    rcases hcases with hm0 | hm1 | hm2
    · have hG0 : G = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨∅, ?_, ?_⟩
      · simp
      · simp [hG0]
    · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp (by omega : G.card = 1)
      obtain ⟨x, hx⟩ := hne A (by simp)
      refine ⟨{x}, ?_, ?_⟩
      · have hc : ({x} : Finset ℕ).card = 1 := Finset.card_singleton x
        omega
      · intro C hC hd
        simp only [Finset.mem_singleton] at hC
        subst C
        exact Finset.disjoint_left.mp hd (by simp) hx
    · obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
      have heraseA : (G.erase A).card + 1 = G.card :=
        Finset.card_erase_add_one hA
      obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < (G.erase A).card)
      have hBG : B ∈ G := Finset.mem_of_mem_erase hB
      let G' := (G.erase A).erase B
      have heraseB : G'.card + 1 = (G.erase A).card :=
        Finset.card_erase_add_one hB
      have hG'_sub : ∀ C ∈ G', C ∈ G :=
        fun C hC => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC)
      obtain ⟨T', hT'_card, hT'_hit⟩ :=
        ih G'.card (by omega) G'
          (fun C hC => hne C (hG'_sub C hC))
          (fun C hC D hD => hinter C (hG'_sub C hC) D (hG'_sub D hD))
          rfl
      obtain ⟨x, hx⟩ := hinter A hA B hBG
      have ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
      refine ⟨insert x T', ?_, ?_⟩
      · have hins := Finset.card_insert_le x T'
        omega
      · intro C hC
        by_cases hCA : C = A
        · subst C
          intro hd
          exact Finset.disjoint_left.mp hd (by simp) hxA
        · by_cases hCB : C = B
          · subst C
            intro hd
            exact Finset.disjoint_left.mp hd (by simp) hxB
          · have hCG' : C ∈ G' :=
              Finset.mem_erase.mpr ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hC⟩⟩
            intro hd
            exact hT'_hit C hCG' (Finset.disjoint_insert_left.mp hd).2

/--
Natural-number form of the Erdős–Lovász [ErLo75] lower bound: every Erdős–Lovász family `F` of
order `n` satisfies `8 * n ≤ 3 * F.card + 9`.

- **Intuition**: apply `exists_greedy_removal` at `d = 4` (giving `X, F₁`) and then at `d = 3`
  (giving `Y, F₂`). If `|X| + |Y| ≥ n`, then `|F| ≥ 3n`. Otherwise `F₂` (and `F₁`) are nonempty,
  so `card_le_of_max_deg` yields `|F₁| ≤ 2n + 1` and `|F₂| ≤ n + 1`, while
  `exists_cover_of_intersecting` on `F₂` yields `2n ≤ 2|X| + 2|Y| + |F₂| + 1`. Combining these
  linear inequalities gives `12n ≤ 3|F| + 4n + 9`, i.e., `8n ≤ 3|F| + 9`.
- **Necessity of hypotheses**:
  - Without `n`-uniformity, an intersecting family of arbitrary size can have covering number `n`
    only when edges are large enough, whereas `card_le_of_max_deg` fails if edges exceed size `n`.
  - Without pairwise intersection, `n` disjoint `n`-sets have no `(n - 1)`-cover yet cardinality
    `n < (8 / 3) * n - 3` for `n ≥ 2`.
  - Without the `(n - 1)`-covering condition, a single `n`-set `{0, ..., n - 1}` is `n`-uniform
    and intersecting yet has cardinality `1 < (8 / 3) * n - 3` for `n ≥ 2`.
-/
lemma eight_mul_le_three_mul_card_add_nine {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily n F) :
    8 * n ≤ 3 * F.card + 9 := by
  by_cases hn0 : n = 0
  · subst n
    omega
  obtain ⟨X, hX_card, hX_deg⟩ := exists_greedy_removal 4 (by omega) F
  let F₁ : Finset (Finset ℕ) := F.filter (fun A => Disjoint X A)
  obtain ⟨Y, hY_card, hY_deg⟩ := exists_greedy_removal 3 (by omega) F₁
  let F₂ : Finset (Finset ℕ) := F₁.filter (fun A => Disjoint Y A)
  change 4 * X.card + F₁.card ≤ F.card at hX_card
  change 3 * Y.card + F₂.card ≤ F₁.card at hY_card
  by_cases hXY : n ≤ X.card + Y.card
  · omega
  · have hS_card : (X ∪ Y).card ≤ n - 1 :=
      (Finset.card_union_le X Y).trans (by omega)
    have hmem_F₂ : ∀ A ∈ F, Disjoint (X ∪ Y) A → A ∈ F₂ := by
      intro A hA hd
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        refine ⟨hA, ?_⟩
        rw [Finset.disjoint_left] at hd ⊢
        intro v hvX hvA
        exact hd (Finset.mem_union.mpr (Or.inl hvX)) hvA
      · rw [Finset.disjoint_left] at hd ⊢
        intro v hvY hvA
        exact hd (Finset.mem_union.mpr (Or.inr hvY)) hvA
    obtain ⟨A₀, hA₀, hA₀_disj⟩ := hF.2.2 (X ∪ Y) hS_card
    have hA₀_F₂ : A₀ ∈ F₂ := hmem_F₂ A₀ hA₀ hA₀_disj
    have hF₂_ne : F₂.Nonempty := ⟨A₀, hA₀_F₂⟩
    have hF₁_ne : F₁.Nonempty := ⟨A₀, (Finset.mem_filter.mp hA₀_F₂).1⟩
    have hF₁_le : F₁.card ≤ 2 * n + 1 :=
      card_le_of_max_deg (n := n) (d := 2) hF₁_ne
        (fun A hA => hF.1 A (Finset.mem_filter.mp hA).1)
        (fun A hA B hB =>
          hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
        (fun v => Nat.le_of_lt_succ (hX_deg v))
    have hF₂_sub : ∀ A ∈ F₂, A ∈ F :=
      fun A hA => (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
    have hF₂_le : F₂.card ≤ 1 * n + 1 :=
      card_le_of_max_deg (n := n) (d := 1) hF₂_ne
        (fun A hA => hF.1 A (hF₂_sub A hA))
        (fun A hA B hB => hF.2.1 A (hF₂_sub A hA) B (hF₂_sub B hB))
        (fun v => Nat.le_of_lt_succ (hY_deg v))
    obtain ⟨T, hT_card, hT_hit⟩ :=
      exists_cover_of_intersecting F₂
        (fun A hA => Finset.card_pos.mp (by
          have hcard := hF.1 A (hF₂_sub A hA)
          omega))
        (fun A hA B hB => hF.2.1 A (hF₂_sub A hA) B (hF₂_sub B hB))
    have hn_le : n ≤ ((X ∪ Y) ∪ T).card := by
      by_contra hlt
      obtain ⟨A, hA, hdisj⟩ := hF.2.2 ((X ∪ Y) ∪ T) (by omega)
      have hdXY : Disjoint (X ∪ Y) A := by
        rw [Finset.disjoint_left] at hdisj ⊢
        intro v hv hvA
        exact hdisj (Finset.mem_union.mpr (Or.inl hv)) hvA
      have hdT : Disjoint T A := by
        rw [Finset.disjoint_left] at hdisj ⊢
        intro v hv hvA
        exact hdisj (Finset.mem_union.mpr (Or.inr hv)) hvA
      exact hT_hit A (hmem_F₂ A hA hdXY) hdT
    have hu1 := Finset.card_union_le (X ∪ Y) T
    have hu2 := Finset.card_union_le X Y
    omega

/--
Erdős and Lovász [ErLo75] proved that $\frac{8}{3}n - 3 \le f(n)$ for all $n$.
-/
theorem erdos_21.variants.lower (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ f n := by
  by_cases hn0 : n = 0
  · subst n
    have h0 : (0 : ℝ) ≤ (f 0 : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_zero, mul_zero, zero_sub]
    linarith
  · obtain ⟨F₀, hF₀⟩ := exists_isErdosLovaszFamily (by omega : 1 ≤ n)
    have hne : {m : ℕ | ∃ F : Finset (Finset ℕ),
        IsErdosLovaszFamily n F ∧ F.card = m}.Nonempty :=
      ⟨F₀.card, F₀, hF₀, rfl⟩
    have hmem : f n ∈ {m : ℕ | ∃ F : Finset (Finset ℕ),
        IsErdosLovaszFamily n F ∧ F.card = m} := by
      unfold f
      exact csInf_mem hne
    obtain ⟨F, hF, hcard⟩ := hmem
    have hnat : 8 * n ≤ 3 * f n + 9 :=
      hcard ▸ eight_mul_le_three_mul_card_add_nine hF
    have hreal : (8 : ℝ) * (n : ℝ) ≤ 3 * (f n : ℝ) + 9 := by
      exact_mod_cast hnat
    linarith

end Erdos21
