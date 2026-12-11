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
# Solution: Erdős Problem 21, exact value `f 4 = 9`

Sorry-free Lean 4 proof of `Erdos21.erdos_21.variants.f_four` (Tripathi 2014).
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

/-! ### Reusable intersecting-family helpers (from `Lower` and `F3`) -/

/--
Every pairwise intersecting family `R` of at most `2` nonempty finite sets has a single common
hitting vertex `y`.

- **Intuition**: if `R = ∅`, pick `0`; if `R = {B}`, pick `y ∈ B`; if `R = {B, C}`, pick
  `y ∈ B ∩ C`.
- **Necessity of hypotheses**:
  - Without `R.card ≤ 2`, the triangle `{{0, 1}, {1, 2}, {0, 2}}` has no single hitting vertex.
  - Without pairwise intersection, `{{0}, {1}}` has no common vertex.
  - Without nonemptiness, `{∅}` has no hitting vertex.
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
Maximum-degree size bound for intersecting `n`-uniform families: if `G` is a nonempty pairwise
intersecting family of `n`-sets and every vertex has degree at most `d + 1` in `G`, then
`G.card ≤ d * n + 1`.

- **Intuition**: fix `A ∈ G` (`|A| = n`). Every other edge `B ∈ G.erase A` meets `A`, and each
  `v ∈ A` lies in at most `d` edges of `G.erase A`, giving `|G.erase A| ≤ d * n`.
- **Necessity of hypotheses**:
  - Without pairwise intersection, arbitrarily many disjoint `n`-sets have max degree `1` (`d = 0`).
  - Without `∀ A ∈ G, A.card = n`, a single large edge can meet arbitrarily many degree-`2` edges.
-/
lemma card_le_of_max_deg {n d : ℕ} {G : Finset (Finset ℕ)}
    (hne : G.Nonempty)
    (hcard : ∀ A ∈ G, A.card = n)
    (hinter : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hdeg : ∀ v : ℕ, (G.filter (fun A ↦ v ∈ A)).card ≤ d + 1) :
    G.card ≤ d * n + 1 := by
  obtain ⟨A, hA⟩ := hne
  have hA_card : A.card = n := hcard A hA
  have herase : (G.erase A).card + 1 = G.card := Finset.card_erase_add_one hA
  have hsub : G.erase A ⊆ A.biUnion (fun v ↦ (G.erase A).filter (fun B ↦ v ∈ B)) := by
    intro B hB
    obtain ⟨v, hv⟩ := hinter A hA B (Finset.mem_of_mem_erase hB)
    obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_filter.mpr ⟨hB, hvB⟩⟩
  have hbi : (G.erase A).card ≤ ∑ v ∈ A, ((G.erase A).filter (fun B ↦ v ∈ B)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hdeg' : ∀ v ∈ A, ((G.erase A).filter (fun B ↦ v ∈ B)).card ≤ d := by
    intro v hv
    rw [Finset.filter_erase]
    have hmem : A ∈ G.filter (fun B ↦ v ∈ B) := Finset.mem_filter.mpr ⟨hA, hv⟩
    have hc := Finset.card_erase_add_one hmem
    have hd := hdeg v
    omega
  have hsum : ∑ v ∈ A, ((G.erase A).filter (fun B ↦ v ∈ B)).card ≤ ∑ _v ∈ A, d :=
    Finset.sum_le_sum hdeg'
  rw [Finset.sum_const_nat (fun _ _ ↦ rfl), hA_card, mul_comm] at hsum
  omega

/--
Pairing-cover bound for intersecting families: every finite pairwise intersecting family `G` of
nonempty sets admits a hitting set `T` with `2 * T.card ≤ G.card + 1`.

- **Intuition**: by strong induction on `G.card`, repeatedly pair two distinct edges `A, B ∈ G`,
  add a vertex `x ∈ A ∩ B` to `T`, and remove both edges.
- **Necessity of hypotheses**:
  - Without pairwise intersection, `{{0}, {1}, {2}, {3}}` needs `|T| ≥ 4` (`2 * 4 > 4 + 1`).
  - Without nonemptiness, `{∅}` has no hitting set at all.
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
      have heraseA : (G.erase A).card + 1 = G.card := Finset.card_erase_add_one hA
      obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < (G.erase A).card)
      have hBG : B ∈ G := Finset.mem_of_mem_erase hB
      let G' := (G.erase A).erase B
      have heraseB : G'.card + 1 = (G.erase A).card := Finset.card_erase_add_one hB
      have hG'_sub : ∀ C ∈ G', C ∈ G :=
        fun C hC ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC)
      obtain ⟨T', hT'_card, hT'_hit⟩ :=
        ih G'.card (by omega) G'
          (fun C hC ↦ hne C (hG'_sub C hC))
          (fun C hC D hD ↦ hinter C (hG'_sub C hC) D (hG'_sub D hD))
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

/-! ### Upper bound: Tripathi's 9-edge 4-uniform family -/

/-- Tripathi's [Tr14, §2.1] 9-edge 4-uniform intersecting family on `{0, ..., 10}` with
transversal number `4` (shifted from 1-indexed `{1, ..., 11}`). -/
def tripathiNine : Finset (Finset ℕ) :=
  {{0, 1, 2, 3}, {0, 4, 5, 6}, {1, 4, 7, 8},
   {2, 5, 7, 9}, {3, 6, 8, 9}, {0, 7, 8, 10},
   {1, 5, 6, 10}, {2, 3, 4, 10}, {0, 1, 4, 9}}

/--
Every subset `T ⊆ Finset.range 11` of cardinality at most `3` is contained in `{x, y, z}` for
some `x ≤ y ≤ z` in `Finset.range 11`.

- **Intuition**: `T` has `0`, `1`, `2`, or `3` elements; padding by repeating elements and sorting
  gives an ordered triple `x ≤ y ≤ z` covering `T` (shrinking kernel enumeration from `11^3 = 1331`
  to `286` triples).
- **Necessity of hypotheses**:
  - Without `T.card ≤ 3`, `T = {0, 1, 2, 3}` cannot be covered by any triple `{x, y, z}`.
  - Without `T ⊆ Finset.range 11`, `T = {11}` has no covering triple inside `Finset.range 11`.
-/
lemma exists_triple_cover_of_card_le_three {T : Finset ℕ} (hT : T.card ≤ 3)
    (hsub : T ⊆ Finset.range 11) :
    ∃ x ∈ Finset.range 11, ∃ y ∈ Finset.range 11, ∃ z ∈ Finset.range 11,
      x ≤ y ∧ y ≤ z ∧ T ⊆ {x, y, z} := by
  have hcard : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
  have hsort : ∀ a b c : ℕ, a ∈ Finset.range 11 → b ∈ Finset.range 11 →
      c ∈ Finset.range 11 →
      ∃ x ∈ Finset.range 11, ∃ y ∈ Finset.range 11, ∃ z ∈ Finset.range 11,
        x ≤ y ∧ y ≤ z ∧ ({a, b, c} : Finset ℕ) ⊆ {x, y, z} := by
    intro a b c ha hb hc
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · refine ⟨a, ha, b, hb, c, hc, hab, hbc, ?_⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        tauto
      · rcases le_total a c with hac | hca
        · refine ⟨a, ha, c, hc, b, hb, hac, hcb, ?_⟩
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          tauto
        · refine ⟨c, hc, a, ha, b, hb, hca, hab, ?_⟩
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          tauto
    · rcases le_total a c with hac | hca
      · refine ⟨b, hb, a, ha, c, hc, hba, hac, ?_⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        tauto
      · rcases le_total b c with hbc | hcb
        · refine ⟨b, hb, c, hc, a, ha, hbc, hca, ?_⟩
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          tauto
        · refine ⟨c, hc, b, hb, a, ha, hcb, hba, ?_⟩
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          tauto
  rcases hcard with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero.mp h0]
    refine ⟨0, by simp, 0, by simp, 0, by simp, le_rfl, le_rfl, ?_⟩
    simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    have ha : a ∈ Finset.range 11 := hsub (by simp)
    exact hsort a a a ha ha ha |> fun ⟨x, hx, y, hy, z, hz, hxy, hyz, hcov⟩ ↦
      ⟨x, hx, y, hy, z, hz, hxy, hyz, fun u hu ↦ hcov (by simp_all)⟩
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
    have ha : a ∈ Finset.range 11 := hsub (by simp)
    have hb : b ∈ Finset.range 11 := hsub (by simp)
    exact hsort a b b ha hb hb |> fun ⟨x, hx, y, hy, z, hz, hxy, hyz, hcov⟩ ↦
      ⟨x, hx, y, hy, z, hz, hxy, hyz, fun u hu ↦ hcov (by simp_all)⟩
  · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp h3
    exact hsort a b c (hsub (by simp)) (hsub (by simp)) (hsub (by simp))

/--
`tripathiNine` is an Erdős–Lovász family of order `4`.

- **Intuition**: all 9 edges have size `4` and pairwise intersect (checked by `decide`). For any
  set `S` with `|S| ≤ 3`, its restriction `S ∩ Finset.range 11` is covered by an ordered triple
  `{x, y, z}` inside `Finset.range 11`, and kernel `decide` verifies that every such triple misses
  at least one edge of `tripathiNine`.
- **Necessity of conditions**: dropping any edge leaves `8` edges, which cannot have transversal
  number `4` by `nine_le_card_of_isErdosLovaszFamily_four`.
-/
lemma isErdosLovaszFamily_four_tripathiNine :
    IsErdosLovaszFamily 4 tripathiNine := by
  unfold IsErdosLovaszFamily
  refine ⟨by decide, by decide, ?_⟩
  intro S hS
  let T := S ∩ Finset.range 11
  have hT_sub : T ⊆ Finset.range 11 := Finset.inter_subset_right
  have hT_card : T.card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans hS
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hT_cov⟩ :=
    exists_triple_cover_of_card_le_three hT_card hT_sub
  have hfin : ∀ x ∈ Finset.range 11, ∀ y ∈ Finset.range 11, ∀ z ∈ Finset.range 11,
      x ≤ y → y ≤ z → ∃ A ∈ tripathiNine, x ∉ A ∧ y ∉ A ∧ z ∉ A := by decide
  have htri_sub : ∀ A ∈ tripathiNine, A ⊆ Finset.range 11 := by decide
  obtain ⟨A, hA, hxA, hyA, hzA⟩ := hfin x hx y hy z hz hxy hyz
  refine ⟨A, hA, Finset.disjoint_left.mpr ?_⟩
  intro w hwS hwA
  have hwT : w ∈ T := Finset.mem_inter.mpr ⟨hwS, htri_sub A hA hwA⟩
  have hw : w ∈ ({x, y, z} : Finset ℕ) := hT_cov hwT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact hxA hwA
  · exact hyA hwA
  · exact hzA hwA

/-! ### Lower bound: pure double-counting exclusion of `|F| ≤ 8` -/

/--
In any order-`4` Erdős–Lovász family `F`, every vertex `v` is missed by at least `5` edges, i.e.,
`d(v) + 5 ≤ F.card`.

- **Intuition**: let `R = {A ∈ F | v ∉ A}`. If `|R| ≤ 4`, then `exists_cover_of_intersecting`
  covers `R` by a set `T` with `2 * |T| ≤ 5`, i.e., `|T| ≤ 2`; then `insert v T` (`|S| ≤ 3`)
  covers all of `F`, contradicting the covering condition.
- **Necessity of hypotheses**:
  - Without pairwise intersection, `{{0,1,2,3}, {4,5,6,7}, {8,9,10,11}, {12,13,14,15}}` has
    `d(0) = 1` and `1 + 5 > 4`.
  - Without the `|S| ≤ 3` covering condition, any star of `5` 4-sets through `0` has `d(0) = 5`.
-/
lemma card_filter_mem_add_five_le {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 4 F) (v : ℕ) :
    (F.filter (fun A ↦ v ∈ A)).card + 5 ≤ F.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun A ↦ v ∈ A)
  let R := F.filter (fun A ↦ ¬ v ∈ A)
  have hR : 5 ≤ R.card := by
    by_contra hlt
    have hRle : R.card ≤ 4 := by omega
    have hne : ∀ A ∈ R, A.Nonempty := by
      intro A hA
      have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
      have hcard : A.card = 4 := hF.1 A hAF
      exact Finset.card_pos.mp (by omega)
    have hinter : ∀ A ∈ R, ∀ B ∈ R, (A ∩ B).Nonempty := by
      intro A hA B hB
      exact hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
    obtain ⟨T, hT_card, hT_hit⟩ := exists_cover_of_intersecting R hne hinter
    have hTle : T.card ≤ 2 := by omega
    have hS : (insert v T).card ≤ 4 - 1 := by
      have h := Finset.card_insert_le v T
      omega
    obtain ⟨A, hAF, hdisj⟩ := hF.2.2 (insert v T) hS
    have ⟨hAv, hTA⟩ := Finset.disjoint_insert_left.mp hdisj
    have hAR : A ∈ R := Finset.mem_filter.mpr ⟨hAF, hAv⟩
    exact hT_hit A hAR hTA
  change 5 ≤ (F.filter (fun A ↦ ¬ v ∈ A)).card at hR
  omega

/--
Every order-`4` Erdős–Lovász family `F` has cardinality at least `8`.

- **Intuition**: if `|F| ≤ 7`, then `card_filter_mem_add_five_le` forces every vertex to have
  degree at most `2`; `card_le_of_max_deg` (`n = 4, d = 1`) then forces `|F| ≤ 5`, and
  `exists_cover_of_intersecting` produces a cover `T` of size `≤ 3`, contradiction.
- **Necessity of hypotheses**:
  - Without `4`-uniformity, `fanoMinusOne` (order `3`) has size `6 < 8`.
  - Without pairwise intersection, `4` disjoint 4-sets have transversal number `4` yet size `4`.
-/
lemma eight_le_card_of_isErdosLovaszFamily_four {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 4 F) : 8 ≤ F.card := by
  by_contra hlt
  obtain ⟨A₀, hA₀, _⟩ := hF.2.2 (∅ : Finset ℕ) (by simp)
  have hdeg : ∀ v : ℕ, (F.filter (fun A ↦ v ∈ A)).card ≤ 1 + 1 := by
    intro v
    have h := card_filter_mem_add_five_le hF v
    omega
  have hle5 : F.card ≤ 1 * 4 + 1 :=
    card_le_of_max_deg (n := 4) (d := 1) ⟨A₀, hA₀⟩ hF.1 hF.2.1 hdeg
  have hne : ∀ A ∈ F, A.Nonempty := fun A hA ↦ Finset.card_pos.mp (by rw [hF.1 A hA]; omega)
  obtain ⟨T, hT_card, hT_hit⟩ := exists_cover_of_intersecting F hne hF.2.1
  obtain ⟨A, hA, hdisj⟩ := hF.2.2 T (by omega)
  exact hT_hit A hA hdisj

/--
In any order-`4` Erdős–Lovász family `F`, every vertex `v ∈ F.biUnion id` has degree at least `2`.

- **Intuition**: if `v` lay in a unique edge `A ∈ F`, then `A.erase v` (size `3`) would intersect
  `A` (since `|A| = 4 ≥ 2`) and every other edge `B ∈ F` (since `A ∩ B ≠ ∅` and `v ∉ B`),
  violating the covering condition.
- **Necessity of hypotheses**:
  - Without `v ∈ F.biUnion id`, any unused vertex `v` has degree `0 < 2`.
  - Without the covering condition, a single edge `{0, 1, 2, 3}` has every vertex of degree `1`.
-/
lemma two_le_deg_of_mem_biUnion {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 4 F) {v : ℕ} (hv : v ∈ F.biUnion id) :
    2 ≤ (F.filter (fun A ↦ v ∈ A)).card := by
  rcases Finset.mem_biUnion.mp hv with ⟨A, hA, hvA⟩
  dsimp only [id_eq] at hvA
  by_contra hlt
  have hcard : (F.filter (fun B ↦ v ∈ B)).card ≤ 1 := by omega
  have hB_eq : ∀ B ∈ F, v ∈ B → B = A := by
    intro B hB hvB
    exact Finset.card_le_one.mp hcard B (Finset.mem_filter.mpr ⟨hB, hvB⟩) A
      (Finset.mem_filter.mpr ⟨hA, hvA⟩)
  have hAcard : A.card = 4 := hF.1 A hA
  let S := A.erase v
  have hS_card : S.card = 3 := by
    dsimp [S]
    have h := Finset.card_erase_add_one hvA
    omega
  obtain ⟨B, hB, hdisj⟩ := hF.2.2 S (by omega)
  by_cases hBA : B = A
  · subst B
    have hS_nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hwS⟩ := hS_nonempty
    have hwA : w ∈ A := Finset.mem_of_mem_erase hwS
    exact Finset.disjoint_left.mp hdisj hwS hwA
  · have hvB : v ∉ B := by
      intro hvB
      exact hBA (hB_eq B hB hvB)
    obtain ⟨w, hw⟩ := hF.2.1 A hA B hB
    obtain ⟨hwA, hwB⟩ := Finset.mem_inter.mp hw
    have hwv : w ≠ v := by
      intro hwv
      subst w
      exact hvB hwB
    have hwS : w ∈ S := Finset.mem_erase.mpr ⟨hwv, hwA⟩
    exact Finset.disjoint_left.mp hdisj hwS hwB

/--
Handshake lemma for a `4`-uniform family `F`: the sum of vertex degrees over `F.biUnion id`
equals `4 * F.card`.

- **Intuition**: both sides count incidences `(v, A)` with `A ∈ F` and `v ∈ A`.
- **Necessity of hypotheses**:
  - Without `∀ A ∈ F, A.card = 4`, the family `{{0, 1, 2}}` has degree sum `3 ≠ 4 * 1`.
-/
lemma sum_deg_eq_four_mul_card {F : Finset (Finset ℕ)} (hcard : ∀ A ∈ F, A.card = 4) :
    ∑ v ∈ F.biUnion id, (F.filter (fun A ↦ v ∈ A)).card = 4 * F.card := by
  calc
    ∑ v ∈ F.biUnion id, (F.filter (fun A ↦ v ∈ A)).card
        = ∑ v ∈ F.biUnion id, ∑ A ∈ F, if v ∈ A then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          exact Finset.card_filter (fun A ↦ v ∈ A) F
    _ = ∑ A ∈ F, ∑ v ∈ F.biUnion id, if v ∈ A then 1 else 0 := Finset.sum_comm
    _ = ∑ A ∈ F, A.card := by
          apply Finset.sum_congr rfl
          intro A hA
          rw [← Finset.card_filter]
          apply congrArg Finset.card
          ext v
          simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
          exact ⟨fun h ↦ h.2, fun hv ↦ ⟨⟨A, hA, hv⟩, hv⟩⟩
    _ = F.card * 4 := Finset.sum_const_nat hcard
    _ = 4 * F.card := mul_comm _ _

/--
Double counting ordered pairs of distinct intersecting edges: for any finite family `F`,
`∑ p ∈ F.offDiag, (p.1 ∩ p.2).card = ∑ v ∈ F.biUnion id, d(v) * (d(v) - 1)`.

- **Intuition**: both sides count triples `(v, A, B)` with `A, B ∈ F`, `A ≠ B`, and `v ∈ A ∩ B`.
  Fixing `(A, B) ∈ F.offDiag` sums `|A ∩ B|`; fixing `v ∈ F.biUnion id` counts ordered pairs of
  distinct edges through `v`, namely `|(F_v).offDiag| = d(v) * (d(v) - 1)`.
- **Necessity of hypotheses**: none beyond finiteness; the identity holds unconditionally for any
  `F : Finset (Finset ℕ)`.
-/
lemma sum_inter_offDiag_eq_sum_deg_mul_pred (F : Finset (Finset ℕ)) :
    ∑ p ∈ F.offDiag, (p.1 ∩ p.2).card =
      ∑ v ∈ F.biUnion id,
        (F.filter (fun A ↦ v ∈ A)).card * ((F.filter (fun A ↦ v ∈ A)).card - 1) := by
  calc
    ∑ p ∈ F.offDiag, (p.1 ∩ p.2).card
        = ∑ p ∈ F.offDiag, ∑ v ∈ F.biUnion id,
            if v ∈ p.1 ∧ v ∈ p.2 then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [← Finset.card_filter]
          apply congrArg Finset.card
          ext v
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_inter, id_eq]
          have hp1 : p.1 ∈ F := (Finset.mem_offDiag.mp hp).1
          exact ⟨fun ⟨hv1, hv2⟩ ↦ ⟨⟨p.1, hp1, hv1⟩, hv1, hv2⟩, fun ⟨_, hv1, hv2⟩ ↦ ⟨hv1, hv2⟩⟩
    _ = ∑ v ∈ F.biUnion id, ∑ p ∈ F.offDiag,
          if v ∈ p.1 ∧ v ∈ p.2 then 1 else 0 := Finset.sum_comm
    _ = ∑ v ∈ F.biUnion id,
          (F.filter (fun A ↦ v ∈ A)).card * ((F.filter (fun A ↦ v ∈ A)).card - 1) := by
          apply Finset.sum_congr rfl
          intro v _
          rw [← Finset.card_filter]
          have hfilter : F.offDiag.filter (fun p ↦ v ∈ p.1 ∧ v ∈ p.2) =
              (F.filter (fun A ↦ v ∈ A)).offDiag := by
            ext ⟨A, B⟩
            simp only [Finset.mem_filter, Finset.mem_offDiag]
            tauto
          rw [hfilter, Finset.offDiag_card, Nat.mul_sub, mul_one]

/--
Co-occurrence lower bound for degree-`3` vertices in an `8`-edge order-`4` Erdős–Lovász family:
every two distinct degree-`3` vertices must share at least one edge, yielding
`|V₃| * (|V₃| - 1) ≤ ∑ A ∈ F, |A ∩ V₃| * (|A ∩ V₃| - 1)`.

- **Intuition**: if two distinct degree-`3` vertices `a, b` never appeared together in any edge,
  their incident edge sets `F_a` and `F_b` would be disjoint and cover `3 + 3 = 6` edges; the
  remaining `8 - 6 = 2` intersecting edges would be hit by a single vertex `c` via
  `exists_hitting_of_card_le_two`, yielding a `3`-cover `{a, b, c}`, contradiction. Hence
  `V₃.offDiag ⊆ ⋃_{A ∈ F} (A ∩ V₃).offDiag`.
- **Necessity of hypotheses**:
  - Without `F.card = 8`, in `tripathiNine` (`|F| = 9`) two disjoint degree-`3` vertices leave
    `9 - 6 = 3` edges, which need not have a `1`-vertex cover (for instance `{2, 6}` never co-occur
    in `tripathiNine`, yet both have degree `3`).
  - Without pairwise intersection, the remaining `2` edges need not share a vertex `c`.
-/
lemma card_V3_offDiag_le_sum_inter {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 4 F) (hcard : F.card = 8) :
    let V3 := (F.biUnion id).filter (fun v ↦ (F.filter (fun A ↦ v ∈ A)).card = 3)
    V3.card * (V3.card - 1) ≤ ∑ A ∈ F, (A ∩ V3).card * ((A ∩ V3).card - 1) := by
  intro V3
  have hco : ∀ a ∈ V3, ∀ b ∈ V3, a ≠ b → ∃ A ∈ F, a ∈ A ∧ b ∈ A := by
    intro a ha b hb _
    by_contra hno
    push Not at hno
    let Fa := F.filter (fun A ↦ a ∈ A)
    let Fb := F.filter (fun A ↦ b ∈ A)
    have hFa : Fa.card = 3 := (Finset.mem_filter.mp ha).2
    have hFb : Fb.card = 3 := (Finset.mem_filter.mp hb).2
    have hdisj_ab : Disjoint Fa Fb := by
      rw [Finset.disjoint_left]
      intro A hAa hAb
      exact hno A (Finset.mem_filter.mp hAa).1 (Finset.mem_filter.mp hAa).2
        (Finset.mem_filter.mp hAb).2
    have hunion : (Fa ∪ Fb).card = 6 := by
      rw [Finset.card_union_of_disjoint hdisj_ab, hFa, hFb]
    have hsub_u : Fa ∪ Fb ⊆ F :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    let R := F \ (Fa ∪ Fb)
    have hRcard : R.card = 2 := by
      have hs := Finset.card_sdiff_add_card_eq_card hsub_u
      change R.card + (Fa ∪ Fb).card = F.card at hs
      omega
    have hRne : ∀ B ∈ R, B.Nonempty := fun B hB ↦
      Finset.card_pos.mp (by rw [hF.1 B (Finset.mem_sdiff.mp hB).1]; omega)
    have hRinter : ∀ B ∈ R, ∀ C ∈ R, (B ∩ C).Nonempty := fun B hB C hC ↦
      hF.2.1 B (Finset.mem_sdiff.mp hB).1 C (Finset.mem_sdiff.mp hC).1
    obtain ⟨c, hc⟩ := exists_hitting_of_card_le_two (by omega : R.card ≤ 2) hRne hRinter
    have hScard : ({a, b, c} : Finset ℕ).card ≤ 4 - 1 := by
      have h1 := Finset.card_insert_le a ({b, c} : Finset ℕ)
      have h2 := Finset.card_insert_le b ({c} : Finset ℕ)
      have h3 : ({c} : Finset ℕ).card = 1 := Finset.card_singleton c
      omega
    obtain ⟨A, hAF, hSdisj⟩ := hF.2.2 {a, b, c} hScard
    have hSdisj' := Finset.disjoint_left.mp hSdisj
    have haA : a ∉ A := hSdisj' (by simp)
    have hbA : b ∉ A := hSdisj' (by simp)
    have hcA : c ∉ A := hSdisj' (by simp)
    have hAR : A ∈ R := by
      apply Finset.mem_sdiff.mpr
      refine ⟨hAF, ?_⟩
      simp only [Finset.mem_union, Finset.mem_filter, Fa, Fb]
      tauto
    exact hcA (hc A hAR)
  have hsub : V3.offDiag ⊆ F.biUnion (fun A ↦ (A ∩ V3).offDiag) := by
    intro p hp
    obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨A, hAF, haA, hbA⟩ := hco p.1 hp1 p.2 hp2 hne
    refine Finset.mem_biUnion.mpr ⟨A, hAF, Finset.mem_offDiag.mpr ?_⟩
    exact ⟨Finset.mem_inter.mpr ⟨haA, hp1⟩, Finset.mem_inter.mpr ⟨hbA, hp2⟩, hne⟩
  have hle : V3.offDiag.card ≤ ∑ A ∈ F, (A ∩ V3).offDiag.card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simp only [Finset.offDiag_card] at hle
  have hmul : ∀ n : ℕ, n * (n - 1) = n * n - n := fun n ↦ by rw [Nat.mul_sub, mul_one]
  rw [hmul]
  refine hle.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro A _
  exact (hmul _).symm

/--
In a linear (every two distinct edges intersect in exactly `1` vertex) `8`-edge order-`4`
Erdős–Lovász family, every edge contains exactly `3` vertices of degree `3`.

- **Intuition**: fix `A ∈ F`. Each of the `7` other edges `B ∈ F.erase A` intersects `A` in
  exactly `1` vertex, so `7 = ∑ B ∈ F.erase A, |A ∩ B| = ∑ v ∈ A, (d(v) - 1)`. Since every
  `v ∈ A` has degree `2` or `3`, this sum equals `2 * |A ∩ V₃| + (4 - |A ∩ V₃|) = |A ∩ V₃| + 4`,
  forcing `|A ∩ V₃| = 3`.
- **Necessity of hypotheses**:
  - Without `∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1`, edges intersecting in `2` vertices allow
    `∑ v ∈ A, (d(v) - 1) > 7`, so `|A ∩ V₃|` could be `4` (as in Case 1 where `|V₃| = 10`).
  - Without `F.card = 8`, the count `|F.erase A|` would not be `7`.
-/
lemma card_inter_V3_eq_three_of_linear {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 4 F) (hcard : F.card = 8)
    (hlin : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1) :
    let V3 := (F.biUnion id).filter (fun v ↦ (F.filter (fun A ↦ v ∈ A)).card = 3)
    ∀ A ∈ F, (A ∩ V3).card = 3 := by
  intro V3 A hA
  have hLHS : ∑ B ∈ F.erase A, (A ∩ B).card = 7 := by
    have herase : (F.erase A).card + 1 = F.card := Finset.card_erase_add_one hA
    have h1 : ∀ B ∈ F.erase A, (A ∩ B).card = 1 := by
      intro B hB
      exact hlin A hA B (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB).symm
    rw [Finset.sum_const_nat h1]
    omega
  have hswap : ∑ B ∈ F.erase A, (A ∩ B).card =
      ∑ v ∈ A, ((F.erase A).filter (fun B ↦ v ∈ B)).card := by
    calc
      ∑ B ∈ F.erase A, (A ∩ B).card
          = ∑ B ∈ F.erase A, ∑ v ∈ A, if v ∈ B then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro B _
            rw [← Finset.card_filter]
            apply congrArg Finset.card
            ext v
            simp only [Finset.mem_inter, Finset.mem_filter]
      _ = ∑ v ∈ A, ∑ B ∈ F.erase A, if v ∈ B then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ A, ((F.erase A).filter (fun B ↦ v ∈ B)).card := by
            apply Finset.sum_congr rfl
            intro v _
            exact (Finset.card_filter (fun B ↦ v ∈ B) (F.erase A)).symm
  rw [← Finset.sum_filter_add_sum_filter_not A (fun v ↦ v ∈ V3)] at hswap
  have hdeg_in : ∀ v ∈ A.filter (fun v ↦ v ∈ V3),
      ((F.erase A).filter (fun B ↦ v ∈ B)).card = 2 := by
    intro v hv
    obtain ⟨hvA, hvV3⟩ := Finset.mem_filter.mp hv
    have hdeg3 : (F.filter (fun B ↦ v ∈ B)).card = 3 := (Finset.mem_filter.mp hvV3).2
    rw [Finset.filter_erase]
    have hmem : A ∈ F.filter (fun B ↦ v ∈ B) := Finset.mem_filter.mpr ⟨hA, hvA⟩
    have hc := Finset.card_erase_add_one hmem
    omega
  have hdeg_out : ∀ v ∈ A.filter (fun v ↦ ¬ v ∈ V3),
      ((F.erase A).filter (fun B ↦ v ∈ B)).card = 1 := by
    intro v hv
    obtain ⟨hvA, hvnotV3⟩ := Finset.mem_filter.mp hv
    have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have hge2 : 2 ≤ (F.filter (fun B ↦ v ∈ B)).card := two_le_deg_of_mem_biUnion hF hvV
    have hle3 : (F.filter (fun B ↦ v ∈ B)).card + 5 ≤ F.card := card_filter_mem_add_five_le hF v
    have hne3 : (F.filter (fun B ↦ v ∈ B)).card ≠ 3 := by
      intro h3
      exact hvnotV3 (Finset.mem_filter.mpr ⟨hvV, h3⟩)
    rw [Finset.filter_erase]
    have hmem : A ∈ F.filter (fun B ↦ v ∈ B) := Finset.mem_filter.mpr ⟨hA, hvA⟩
    have hc := Finset.card_erase_add_one hmem
    omega
  rw [Finset.sum_const_nat hdeg_in, Finset.sum_const_nat hdeg_out] at hswap
  have hAcard : (A.filter (fun v ↦ v ∈ V3)).card + (A.filter (fun v ↦ ¬ v ∈ V3)).card = 4 := by
    rw [Finset.card_filter_add_card_filter_not (fun v ↦ v ∈ V3), hF.1 A hA]
  have hinter_eq : A.filter (fun v ↦ v ∈ V3) = A ∩ V3 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter]
  rw [hinter_eq] at hswap hAcard
  omega

/--
Every order-`4` Erdős–Lovász family `F` has cardinality at least `9`.

- **Intuition**: by `eight_le_card_of_isErdosLovaszFamily_four`, `|F| ≥ 8`. If `|F| = 8`, every
  vertex in `V = F.biUnion id` has degree `2` or `3`. Combining the handshake lemma
  (`2|V₂| + 3|V₃| = 32`) with ordered edge-pair double counting (`56 ≤ 2|V₂| + 6|V₃|`) leaves only
  two degree profiles:
  1. `(|V₃|, |V₂|) = (10, 1)`: the unique degree-`2` vertex lies in `2` edges (each with
     `|A ∩ V₃| ≤ 3`) and the remaining `6` edges have `|A ∩ V₃| ≤ 4`, giving
     `90 = 10 * 9 ≤ 2 * 6 + 6 * 12 = 84`, contradiction.
  2. `(|V₃|, |V₂|) = (8, 4)`: equality `2 * 4 + 6 * 8 = 56 = |F.offDiag|` forces every pair of
     distinct edges to intersect in exactly `1` vertex, so `card_inter_V3_eq_three_of_linear`
     gives `|A ∩ V₃| = 3` for all `A ∈ F`, yielding `56 = 8 * 7 ≤ 8 * 6 = 48`, contradiction.
- **Necessity of hypotheses**:
  - Without `4`-uniformity, `fanoMinusOne` (order `3`) has size `6 < 9`.
  - Without pairwise intersection, `4` disjoint 4-sets have size `4 < 9`.
  - Without the `|S| ≤ 3` covering condition, a star of `5` 4-sets has size `5 < 9`.
-/
lemma nine_le_card_of_isErdosLovaszFamily_four {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 4 F) : 9 ≤ F.card := by
  have hge8 : 8 ≤ F.card := eight_le_card_of_isErdosLovaszFamily_four hF
  by_contra hlt
  have hcard : F.card = 8 := by omega
  let V := F.biUnion id
  let deg : ℕ → ℕ := fun v ↦ (F.filter (fun A ↦ v ∈ A)).card
  let V3 := V.filter (fun v ↦ deg v = 3)
  let V2 := V.filter (fun v ↦ ¬ deg v = 3)
  have hdeg2 : ∀ v ∈ V2, deg v = 2 := by
    intro v hv
    obtain ⟨hvV, hne3⟩ := Finset.mem_filter.mp hv
    have hge2 : 2 ≤ deg v := two_le_deg_of_mem_biUnion hF hvV
    have hle3 : deg v + 5 ≤ F.card := card_filter_mem_add_five_le hF v
    omega
  have hdeg3 : ∀ v ∈ V3, deg v = 3 := fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hhand : 3 * V3.card + 2 * V2.card = 32 := by
    have h := sum_deg_eq_four_mul_card hF.1
    change ∑ v ∈ V, deg v = 4 * F.card at h
    rw [← Finset.sum_filter_add_sum_filter_not V (fun v ↦ deg v = 3)] at h
    change (∑ v ∈ V3, deg v) + (∑ v ∈ V2, deg v) = 4 * F.card at h
    rw [Finset.sum_const_nat hdeg3, Finset.sum_const_nat hdeg2] at h
    omega
  have hpair_eq : ∑ p ∈ F.offDiag, (p.1 ∩ p.2).card = 6 * V3.card + 2 * V2.card := by
    have h := sum_inter_offDiag_eq_sum_deg_mul_pred F
    change ∑ p ∈ F.offDiag, (p.1 ∩ p.2).card = ∑ v ∈ V, deg v * (deg v - 1) at h
    rw [← Finset.sum_filter_add_sum_filter_not V (fun v ↦ deg v = 3)] at h
    change ∑ p ∈ F.offDiag, (p.1 ∩ p.2).card =
      (∑ v ∈ V3, deg v * (deg v - 1)) + (∑ v ∈ V2, deg v * (deg v - 1)) at h
    have h3 : ∀ v ∈ V3, deg v * (deg v - 1) = 6 := fun v hv ↦ by rw [hdeg3 v hv]
    have h2 : ∀ v ∈ V2, deg v * (deg v - 1) = 2 := fun v hv ↦ by rw [hdeg2 v hv]
    rw [Finset.sum_const_nat h3, Finset.sum_const_nat h2] at h
    omega
  have hpair_ge : 56 ≤ ∑ p ∈ F.offDiag, (p.1 ∩ p.2).card := by
    have h1 : ∀ p ∈ F.offDiag, 1 ≤ (p.1 ∩ p.2).card := by
      intro p hp
      obtain ⟨hp1, hp2, _⟩ := Finset.mem_offDiag.mp hp
      exact Finset.card_pos.mpr (hF.2.1 p.1 hp1 p.2 hp2)
    have hsum : ∑ _p ∈ F.offDiag, 1 ≤ ∑ p ∈ F.offDiag, (p.1 ∩ p.2).card :=
      Finset.sum_le_sum h1
    rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.offDiag_card, hcard] at hsum
    omega
  have hV3_bound : V3.card * (V3.card - 1) ≤
      ∑ A ∈ F, (A ∩ V3).card * ((A ∩ V3).card - 1) :=
    card_V3_offDiag_le_sum_inter hF hcard
  have hcases : (V3.card = 10 ∧ V2.card = 1) ∨ (V3.card = 8 ∧ V2.card = 4) := by omega
  rcases hcases with ⟨hV3, hV2⟩ | ⟨hV3, hV2⟩
  · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hV2
    have huV2 : u ∈ V2 := by rw [hu_eq]; simp
    have hdu : (F.filter (fun A ↦ u ∈ A)).card = 2 := hdeg2 u huV2
    have hunotV3 : u ∉ V3 := fun huV3 ↦
      (Finset.mem_filter.mp huV2).2 (Finset.mem_filter.mp huV3).2
    have hF_split := Finset.card_filter_add_card_filter_not (s := F) (fun A ↦ u ∈ A)
    have hFnotu : (F.filter (fun A ↦ ¬ u ∈ A)).card = 6 := by omega
    have hsum_split : ∑ A ∈ F, (A ∩ V3).card * ((A ∩ V3).card - 1) =
        (∑ A ∈ F.filter (fun A ↦ u ∈ A), (A ∩ V3).card * ((A ∩ V3).card - 1)) +
        (∑ A ∈ F.filter (fun A ↦ ¬ u ∈ A), (A ∩ V3).card * ((A ∩ V3).card - 1)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    have h_in : ∑ A ∈ F.filter (fun A ↦ u ∈ A), (A ∩ V3).card * ((A ∩ V3).card - 1) ≤
        ∑ _A ∈ F.filter (fun A ↦ u ∈ A), 6 := by
      apply Finset.sum_le_sum
      intro A hA
      obtain ⟨hAF, huA⟩ := Finset.mem_filter.mp hA
      have hsub : A ∩ V3 ⊆ A.erase u := by
        intro w hw
        obtain ⟨hwA, hwV3⟩ := Finset.mem_inter.mp hw
        refine Finset.mem_erase.mpr ⟨?_, hwA⟩
        rintro rfl
        exact hunotV3 hwV3
      have herase := Finset.card_erase_add_one huA
      have hAc : A.card = 4 := hF.1 A hAF
      have hle3 : (A ∩ V3).card ≤ 3 := by
        have h1 := Finset.card_le_card hsub
        omega
      have hcasesA : (A ∩ V3).card = 0 ∨ (A ∩ V3).card = 1 ∨
          (A ∩ V3).card = 2 ∨ (A ∩ V3).card = 3 := by omega
      rcases hcasesA with h | h | h | h <;> simp [h]
    have h_out : ∑ A ∈ F.filter (fun A ↦ ¬ u ∈ A), (A ∩ V3).card * ((A ∩ V3).card - 1) ≤
        ∑ _A ∈ F.filter (fun A ↦ ¬ u ∈ A), 12 := by
      apply Finset.sum_le_sum
      intro A hA
      have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
      have hle4 : (A ∩ V3).card ≤ 4 := by
        have h1 : (A ∩ V3).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        rw [hF.1 A hAF] at h1
        exact h1
      have hcasesA : (A ∩ V3).card = 0 ∨ (A ∩ V3).card = 1 ∨
          (A ∩ V3).card = 2 ∨ (A ∩ V3).card = 3 ∨ (A ∩ V3).card = 4 := by omega
      rcases hcasesA with h | h | h | h | h <;> simp [h]
    rw [Finset.sum_const_nat (fun _ _ ↦ rfl), hdu] at h_in
    rw [Finset.sum_const_nat (fun _ _ ↦ rfl), hFnotu] at h_out
    rw [hV3] at hV3_bound
    omega
  · have hlin : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1 := by
      have h1 : ∀ p ∈ F.offDiag, 1 ≤ (p.1 ∩ p.2).card := by
        intro p hp
        obtain ⟨hp1, hp2, _⟩ := Finset.mem_offDiag.mp hp
        exact Finset.card_pos.mpr (hF.2.1 p.1 hp1 p.2 hp2)
      have heq_sum : ∑ _p ∈ F.offDiag, 1 = ∑ p ∈ F.offDiag, (p.1 ∩ p.2).card := by
        rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.offDiag_card, hcard, hpair_eq, hV3, hV2]
      have hall := (Finset.sum_eq_sum_iff_of_le h1).mp heq_sum
      intro A hA B hB hAB
      exact (hall (A, B) (Finset.mem_offDiag.mpr ⟨hA, hB, hAB⟩)).symm
    have hA3 : ∀ A ∈ F, (A ∩ V3).card = 3 := card_inter_V3_eq_three_of_linear hF hcard hlin
    have hsum6 : ∑ A ∈ F, (A ∩ V3).card * ((A ∩ V3).card - 1) = F.card * 6 :=
      Finset.sum_const_nat (fun A hA ↦ by rw [hA3 A hA])
    rw [hsum6, hV3, hcard] at hV3_bound
    omega

/--
Tripathi [Tr14] showed that $f(4) = 9$, witnessed from above by `tripathiNine` and from below by
the double-counting exclusion of `|F| ≤ 8`.
-/
theorem erdos_21.variants.f_four : f 4 = 9 := by
  have h9 : (9 : ℕ) ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 4 F ∧ F.card = m} :=
    ⟨tripathiNine, isErdosLovaszFamily_four_tripathiNine, by decide⟩
  unfold f
  apply le_antisymm
  · exact csInf_le' h9
  · refine le_csInf ⟨9, h9⟩ ?_
    rintro m ⟨F, hF, rfl⟩
    exact nine_le_card_of_isErdosLovaszFamily_four hF

end Erdos21
