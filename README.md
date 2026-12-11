# Formal Proofs for Erdős Problem 21 (Palomar-ready Lean 4)

Standalone, sorry-free Lean 4 (`module` system) formalizations for
[Erdős Problem 21](https://www.erdosproblems.com/21), structured as Palomar Challenge/Solution
pairs depending only on canonical Mathlib (`v4.36.0`), with definitions copied verbatim from
`FormalConjectures/ErdosProblems/21.lean` (`e1528c85e79cbeb98f16943eeef9079c068c79e7`).

## Entries

1. **Erdős–Lovász lower bound (`Erdos21.erdos_21.variants.lower`)**:
   - Challenge: `Erdos21Proofs/Lower/Challenge.lean`
   - Solution: `Erdos21Proofs/Lower/Solution.lean`
   - Comparator config: `Erdos21Proofs/Lower/comparator.json`
   - Metadata: `Erdos21Proofs/Lower/formalization.yaml`
   - Statement: `∀ (n : ℕ), (8 / 3 : ℝ) * n - 3 ≤ Erdos21.f n` (Erdős–Lovász, 1975).

2. **Exact value $f(3) = 6$ (`Erdos21.erdos_21.variants.f_three`)**:
   - Challenge: `Erdos21Proofs/F3/Challenge.lean`
   - Solution: `Erdos21Proofs/F3/Solution.lean`
   - Comparator config: `Erdos21Proofs/F3/comparator.json`
   - Metadata: `Erdos21Proofs/F3/formalization.yaml`
   - Statement: `Erdos21.f 3 = 6` (Tripathi, 2014).

3. **Exact value $f(4) = 9$ (`Erdos21.erdos_21.variants.f_four`)**:
   - Challenge: `Erdos21Proofs/F4/Challenge.lean`
   - Solution: `Erdos21Proofs/F4/Solution.lean`
   - Comparator config: `Erdos21Proofs/F4/comparator.json`
   - Metadata: `Erdos21Proofs/F4/formalization.yaml`
   - Statement: `Erdos21.f 4 = 9` (Tripathi, 2014).

## Build & Verify

```bash
lake exe cache get
lake --wfail build
```

All proved theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## License

Apache-2.0
