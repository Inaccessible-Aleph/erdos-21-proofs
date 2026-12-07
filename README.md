# Formal Proofs for Erdős Problem 21 (Lean 4)

Standalone, sorry-free Lean 4 formalizations of solved results for
[Erdős Problem 21](https://www.erdosproblems.com/21), built directly against the upstream
definitions `Erdos21.IsErdosLovaszFamily` and `Erdos21.f` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Proved Theorems

| Theorem | File | Statement | Reference |
| :--- | :--- | :--- | :--- |
| `Erdos21Proofs.erdos_21_lower` | [`Erdos21Proofs/LowerBound.lean`](Erdos21Proofs/LowerBound.lean) | `∀ n : ℕ, (8 / 3 : ℝ) * n - 3 ≤ Erdos21.f n` (matches `Erdos21.erdos_21.variants.lower`) | Erdős–Lovász (1975) |
| `Erdos21Proofs.f_three` | [`Erdos21Proofs/F3.lean`](Erdos21Proofs/F3.lean) | `Erdos21.f 3 = 6` | Tripathi (2014) |

## Build & Verify

```bash
lake exe cache get
lake --wfail build
```

Both main theorems depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`
(no `sorryAx`, no `native_decide`, no custom axioms).

## License

Apache-2.0
