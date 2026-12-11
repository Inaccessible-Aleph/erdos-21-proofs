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
# Challenge: Erdős Problem 21, exact value $f(4) = 9$

Definitions `Erdos21.IsErdosLovaszFamily` and `Erdos21.f` are copied verbatim from
`FormalConjectures/ErdosProblems/21.lean` in `google-deepmind/formal-conjectures` at commit
`e1528c85e79cbeb98f16943eeef9079c068c79e7` (The Formal Conjectures Authors, Apache-2.0).
The theorem states the exact value $f(4) = 9$ established by Tripathi [Tr14] (the fourth conjunct
of `Erdos21.erdos_21.variants.small_values`). The `sorry` marks the statement to be proved.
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

/-- Tripathi [Tr14] established that $f(4) = 9$. -/
theorem erdos_21.variants.f_four : f 4 = 9 := by
  sorry

end Erdos21
