# Reversible Pebbling Space-Capacity Laws and Simplicial H^1(G, F_2) Cohomological CSP and Contextuality Obstructions

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)

Zero-`Mathlib`, choice-free pure-`Init` **Lean `v4.36.0`** formalization (`0 sorry` outside `Challenge.lean` stubs, `0 Classical.choice`, `0 native_decide`, `0 Nat.sub`, `permitted_axioms = ["propext", "Quot.sound"]`), verified across all **7 independent Lean 4 kernels** (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `lean4lean --import`, `nanoda_bin`, `con-leche --verified`, `con-ron --verified`).

- **Part I (Reversible Pebbling):** Universal all-`S` Bennett-Li-Vitányi dirty (`v < 2^S`) and Bennett clean (`2*n <= 2^S`) space-capacity bounds, sharpness at `S = 1..4`, adjoint roundtrip uncomputation, and Knuth-Levine's `25 < 3^3 = 27` schedule at `S = 4, N = 8`.
- **Part II (Simplicial `H^1(G, F_2)` Obstructions):** Cohomological parity unsatisfiability for arbitrary XOR-CSPs, odd-charge Tseitin graph unsatisfiability, minimal unsatisfiable core on `K_3`, and Mermin-Peres `3 x 3` magic-square quantum contextuality vs. `6/6` proper 5-context gluing.

## Build & Multi-Kernel Verification

```bash
lake build Challenge Solution Audit
lake env leanchecker --fresh Solution
```
