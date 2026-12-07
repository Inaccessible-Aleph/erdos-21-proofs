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
# Solution: Erdős Problem 21, exact value `f 3 = 6`

Sorry-free Lean 4 proof of `Erdos21.erdos_21.variants.f_three` (Tripathi 2014).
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

/-- The Fano plane on `{0, 1, 2, 3, 4, 5, 6}` with the line `{0, 1, 2}` removed. -/
def fanoMinusOne : Finset (Finset ℕ) :=
  {{0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

/--
Every subset `T ⊆ Finset.range 7` of cardinality at most `2` is contained in `{x, y}` for some
`x, y ∈ Finset.range 7`.

- **Intuition**: `T` has `0`, `1`, or `2` elements, so it is covered by `{0, 0}`, `{x, x}`, or
  `{x, y}` respectively.
- **Necessity of hypotheses**:
  - Without `T.card ≤ 2`, `T = {0, 1, 2}` cannot be covered by any pair `{x, y}`.
  - Without `T ⊆ Finset.range 7`, `T = {7}` has no covering pair inside `Finset.range 7`.
-/
lemma exists_pair_cover_of_card_le_two {T : Finset ℕ} (hT : T.card ≤ 2)
    (hsub : T ⊆ Finset.range 7) :
    ∃ x ∈ Finset.range 7, ∃ y ∈ Finset.range 7, T ⊆ {x, y} := by
  have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hT0 : T = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨0, by simp, 0, by simp, ?_⟩
    simp [hT0]
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨x, hsub (by simp), x, hsub (by simp), ?_⟩
    simp
  · obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp h2
    refine ⟨x, hsub (by simp), y, hsub (by simp), ?_⟩
    exact Finset.Subset.refl _

/--
`fanoMinusOne` is an Erdős–Lovász family of order `3`.

- **Intuition**: all 6 lines have size `3` and pairwise intersect (inheriting intersection from
  the Fano plane). In `fanoMinusOne`, vertices `0, 1, 2` have degree `2` and `3, 4, 5, 6` have
  degree `3`, with every pair of degree-`3` vertices sharing a line; thus any `≤ 2` vertices hit
  at most `3 + 3 - 1 = 5 < 6` lines, leaving at least one disjoint line.
- **Necessity of conditions**: dropping any further line leaves `5` lines, which is impossible
  by `six_le_card_of_isErdosLovaszFamily_three` (some 2-vertex set would hit all 5 lines).
-/
lemma isErdosLovaszFamily_three_fanoMinusOne :
    IsErdosLovaszFamily 3 fanoMinusOne := by
  unfold IsErdosLovaszFamily
  refine ⟨by decide, by decide, ?_⟩
  intro S hS
  let T := S ∩ Finset.range 7
  have hT_sub : T ⊆ Finset.range 7 := Finset.inter_subset_right
  have hT_card : T.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans hS
  obtain ⟨x, hx, y, hy, hT_cov⟩ := exists_pair_cover_of_card_le_two hT_card hT_sub
  have hfin : ∀ x ∈ Finset.range 7, ∀ y ∈ Finset.range 7,
      ∃ A ∈ fanoMinusOne, x ∉ A ∧ y ∉ A := by decide
  have hfano_sub : ∀ A ∈ fanoMinusOne, A ⊆ Finset.range 7 := by decide
  obtain ⟨A, hA, hxA, hyA⟩ := hfin x hx y hy
  refine ⟨A, hA, Finset.disjoint_left.mpr ?_⟩
  intro z hzS hzA
  have hzT : z ∈ T := Finset.mem_inter.mpr ⟨hzS, hfano_sub A hA hzA⟩
  have hz : z ∈ ({x, y} : Finset ℕ) := hT_cov hzT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hxA hzA
  · exact hyA hzA

/--
Every pairwise intersecting family `R` of at most `2` nonempty finite sets has a single common
hitting vertex `y`.

- **Intuition**: if `R = ∅`, any `y` (e.g. `0`) vacuously hits `R`; if `R = {B}`, pick `y ∈ B`;
  if `R = {B, C}`, pick `y ∈ B ∩ C`.
- **Necessity of hypotheses**:
  - Without `R.card ≤ 2`, the triangle `R = {{0, 1}, {1, 2}, {0, 2}}` is pairwise intersecting
    with nonempty members, yet no single vertex hits all three sets.
  - Without pairwise intersection, `R = {{0}, {1}}` has cardinality `2` and nonempty members,
    yet no single vertex hits both.
  - Without nonemptiness, `R = {∅}` has cardinality `1` and vacuously no vertex lies in `∅`.
-/
lemma exists_hitting_of_card_le_two {R : Finset (Finset ℕ)} (hcard : R.card ≤ 2)
    (hne : ∀ B ∈ R, B.Nonempty) (hinter : ∀ B ∈ R, ∀ C ∈ R, (B ∩ C).Nonempty) :
    ∃ y : ℕ, ∀ B ∈ R, y ∈ B := by
  have hcases : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hR0 : R = ∅ := Finset.card_eq_zero.mp h0
    exact ⟨0, by simp [hR0]⟩
  · obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨y, hy⟩ := hne B (by simp)
    refine ⟨y, ?_⟩
    intro D hD
    simp only [Finset.mem_singleton] at hD
    subst D
    exact hy
  · obtain ⟨B, C, _, rfl⟩ := Finset.card_eq_two.mp h2
    obtain ⟨y, hy⟩ := hinter B (by simp) C (by simp)
    have ⟨hyB, hyC⟩ := Finset.mem_inter.mp hy
    refine ⟨y, ?_⟩
    intro D hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact hyB
    · exact hyC

/--
In any Erdős–Lovász family `F` of order `3`, every vertex `x` is missed by at least `3` sets
of `F`, i.e., `d(x) + 3 ≤ F.card`.

- **Intuition**: let `R = {B ∈ F | x ∉ B}`. If `|R| ≤ 2`, then by `exists_hitting_of_card_le_two`
  a single vertex `y` hits every set in `R`, so `S = {x, y}` (`|S| ≤ 2`) hits all of `F`,
  contradicting the covering condition of `IsErdosLovaszFamily 3 F`.
- **Necessity of hypotheses**:
  - Without pairwise intersection, `F = {{0, 1, 2}, {0, 3, 4}, {5, 6, 7}, {8, 9, 10}}` allows
    `|R| = 2` for `x = 0` without a single vertex hitting both `{5, 6, 7}` and `{8, 9, 10}`.
  - Without the `|S| ≤ 2` covering condition, the star `{{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}` has
    `d(0) = 3 = |F|`, violating `d(0) + 3 ≤ |F|`.
-/
lemma card_filter_mem_add_three_le {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 3 F) (x : ℕ) :
    (F.filter (fun B => x ∈ B)).card + 3 ≤ F.card := by
  have hsplit : (F.filter (fun B => x ∈ B)).card +
      (F.filter (fun B => ¬ x ∈ B)).card = F.card :=
    Finset.card_filter_add_card_filter_not (fun B => x ∈ B)
  let R := F.filter (fun B => ¬ x ∈ B)
  have hR3 : 3 ≤ R.card := by
    by_contra hlt
    have hR2 : R.card ≤ 2 := by omega
    have hne : ∀ B ∈ R, B.Nonempty := by
      intro B hB
      exact Finset.card_pos.mp (by
        rw [hF.1 B (Finset.mem_filter.mp hB).1]
        omega)
    have hinter : ∀ B ∈ R, ∀ C ∈ R, (B ∩ C).Nonempty := by
      intro B hB C hC
      exact hF.2.1 B (Finset.mem_filter.mp hB).1
        C (Finset.mem_filter.mp hC).1
    obtain ⟨y, hy⟩ := exists_hitting_of_card_le_two hR2 hne hinter
    have hS_card : ({x, y} : Finset ℕ).card ≤ 3 - 1 :=
      (Finset.card_insert_le x {y}).trans (by simp)
    obtain ⟨A, hA, hdisj⟩ := hF.2.2 {x, y} hS_card
    have hdisj' := Finset.disjoint_left.mp hdisj
    have hxA : x ∉ A := hdisj' (by simp)
    have hyA : y ∉ A := hdisj' (by simp)
    have hAR : A ∈ R := Finset.mem_filter.mpr ⟨hA, hxA⟩
    exact hyA (hy A hAR)
  dsimp [R] at hR3
  omega

/--
For any `A ∈ F` and `x ∈ A` in an order-`3` Erdős–Lovász family `F`, removing `A` lowers the
degree of `x` by `1`, yielding `d_{F \ {A}}(x) + 4 ≤ F.card`.

- **Intuition**: since `A ∈ F` and `x ∈ A`, `A` belongs to `F.filter (x ∈ ·)`, so erasing `A`
  decreases its cardinality by exactly `1`; combining with `card_filter_mem_add_three_le` adds
  `1` to the constant `3`.
- **Necessity of hypotheses**:
  - Without `x ∈ A`, erasing `A` leaves `(F.filter (x ∈ ·)).card` unchanged (for instance, in
    `fanoMinusOne` with `A = {0, 3, 4}` and `x = 5`, `d_{F \ {A}}(5) = 3` and `3 + 4 = 7 > 6`).
  - Without `A ∈ F`, `F.erase A = F`, so the degree does not drop.
-/
lemma card_erase_filter_mem_add_four_le {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 3 F) {A : Finset ℕ} (hA : A ∈ F) {x : ℕ} (hx : x ∈ A) :
    ((F.erase A).filter (fun B => x ∈ B)).card + 4 ≤ F.card := by
  rw [Finset.filter_erase]
  have hmem : A ∈ F.filter (fun B => x ∈ B) :=
    Finset.mem_filter.mpr ⟨hA, hx⟩
  have herase := Finset.card_erase_add_one hmem
  have hdeg := card_filter_mem_add_three_le hF x
  omega

/--
Every Erdős–Lovász family of order `3` has cardinality at least `6`.

- **Intuition**: pick any `A ∈ F` (`|A| = 3`). Every `B ∈ F.erase A` intersects `A`, so
  `F.erase A ⊆ ⋃_{x ∈ A} {B ∈ F.erase A | x ∈ B}`. Summing `card_erase_filter_mem_add_four_le`
  over the `3` elements `x ∈ A` gives `|F.erase A| + 12 ≤ 3 * |F|`. Together with
  `|F.erase A| + 1 = |F|`, we get `11 ≤ 2 * |F|`, hence `6 ≤ |F|`.
- **Necessity of hypotheses**:
  - Without `3`-uniformity, an order-`2` family like `{{0, 1}, {1, 2}, {0, 2}}` has size `3 < 6`.
  - Without pairwise intersection, three disjoint triples `{{0,1,2},{3,4,5},{6,7,8}}` have no
    2-vertex cover yet size `3 < 6`.
  - Without the `|S| ≤ 2` covering condition, the star of 4 triples containing `0` is `3`-uniform
    and pairwise intersecting yet has size `4 < 6`.
-/
lemma six_le_card_of_isErdosLovaszFamily_three {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 3 F) : 6 ≤ F.card := by
  obtain ⟨A, hA, _⟩ := hF.2.2 (∅ : Finset ℕ) (by simp)
  have hA_card : A.card = 3 := hF.1 A hA
  have herase : (F.erase A).card + 1 = F.card := Finset.card_erase_add_one hA
  have hsub : F.erase A ⊆ A.biUnion (fun x => (F.erase A).filter (fun B => x ∈ B)) := by
    intro B hB
    obtain ⟨x, hx⟩ := hF.2.1 A hA B (Finset.mem_of_mem_erase hB)
    have ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_biUnion.mpr ⟨x, hxA, Finset.mem_filter.mpr ⟨hB, hxB⟩⟩
  have hbi : (F.erase A).card ≤ ∑ x ∈ A, ((F.erase A).filter (fun B => x ∈ B)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum : ∑ x ∈ A, (((F.erase A).filter (fun B => x ∈ B)).card + 4) ≤ ∑ _x ∈ A, F.card :=
    Finset.sum_le_sum (fun x hx => card_erase_filter_mem_add_four_le hF hA hx)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hA_card] at hsum
  omega

/--
Tripathi [Tr14] showed that $f(3) = 6$, witnessed from above by the Fano plane minus one line
and from below by the degree double-counting bound.
-/
theorem erdos_21.variants.f_three : f 3 = 6 := by
  have h6 : (6 : ℕ) ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 3 F ∧ F.card = m} :=
    ⟨fanoMinusOne, isErdosLovaszFamily_three_fanoMinusOne, by decide⟩
  unfold f
  apply le_antisymm
  · exact csInf_le' h6
  · refine le_csInf ⟨6, h6⟩ ?_
    rintro m ⟨F, hF, rfl⟩
    exact six_le_card_of_isErdosLovaszFamily_three hF

end Erdos21
