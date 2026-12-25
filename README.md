# PC-363 Lean 4 Proof: `one_two_pair_energy_gap`

Machine-checked Lean 4 (v4.35.0) proof of the registered V1 Lean statement `one_two_pair_energy_gap` for Physics Commons problem **PC-363** (`PC-000363`: *Control of particle–hole truncation errors for the Fermi polaron*, <https://openrsi.foundation/openrsi-physics/#commons/p/PC-363>).

## Statement Proved

For the equal-mass ($M = m$), seven-majority-fermion periodic cubic box with cutoff $C = \{-1, 0, 1\}^3$, reference Fermi sea $S_0 = \{p \in C : |p|^2 \le 1\}$, full impurity recoil, and contact coupling $c = -3/22$, `submission/Solution.lean` proves:

- `RayleighBounds 1 (-1775 / 1000) (-1773 / 1000)`
- `RayleighBounds 2 (-1790 / 1000) (-1788 / 1000)`
- `13 / 1000 ≤ truncationEnergy 1 - truncationEnergy 2 ∧ truncationEnergy 1 - truncationEnergy 2 ≤ 17 / 1000`

This proves the entire registered V1 Lean statement (milestone `L4`, score `1`, level `A`). Note that the broader continuum truncation-error and quasiparticle-residue questions of PC-363 remain open.

## Verification

Verified with the official Physics Commons V1 Lean verifier (`check.py` / `lake comparator`, Lean v4.35.0, inside bubblewrap):

```json
{"valid": true, "level": "A", "milestone": "L4", "score": 1, "message": "accepted 1/1: ['one_two_pair_energy_gap']; time all:330s"}
```

- File: `submission/Solution.lean` (892,586 bytes, 10,787 lines)
- SHA-256: `49cba49ed99cc01e056fd282999765526789098e86bbc1449d18f7cbb70f0714`
- Axioms used: `[propext, Classical.choice, Quot.sound]` only (zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom `axiom`, zero forbidden attributes/tactics)
- Verbatim `Challenge.lean` header (lines 1–68)

## Proof Structure

1. **Exact Challenge definitions** (`Challenge.lean` lines 1–68 verbatim).
2. **One-pair sector (`n = 1`)**: Direct rational Schur-complement lower bound (`-1775/1000`) and normalized trial-vector upper-bound witness (`-1773/1000`).
3. **Two-pair sector (`n = 2`)**:
   - **Cubic symmetry ($O_h$, 48 elements) reduction**: Orbits of $R_0$ (2), $S_1$ (7), $R_1$ (16), $T_2$ (44), $S_2$ (114), and $R_0 \times R_1$ (87), verified by 33 pure-kernel `by rfl` decidable checks in `FastM` (no `native_decide`).
   - **Five-invariant Schur-complement certificate**: Exact integer/rational bucket sums over the five $O_h$-invariant quadratic forms on the 7-dimensional $R_0$ amplitude vector $\varphi$, with exact interval arithmetic bounds on the off-diagonal residue $\rho$ (error $\le 16 \times 10^{-12}$ per entry), Cauchy–Schwarz contraction bound `992/1000` on $Q_1$, and exact positive-semidefiniteness certificate `Q_final = [0.05895748482047628, -0.008651113374379606, 0.048344319127200885, -0.008972502993809436, -0.007918063499675304]` establishing the lower bound `-1790/1000`.
   - **Upper-bound witness**: Explicit $O_h$-equivariant normalized trial vector on $S_1 \cup S_2$ achieving Rayleigh quotient $\le -1788/1000$ by exact integer arithmetic.
4. **Gap assembly**: `one_two_pair_energy_gap` derives `13/1000 ≤ truncationEnergy 1 - truncationEnergy 2 ≤ 17/1000` via `le_csInf` and `csInf_le`.

Note: `set_option maxRecDepth 8192` and `set_option maxHeartbeats 400000` are set below the `Challenge.lean` definitions solely to accommodate the pure-kernel `by rfl` decidable checks and tactic elaboration; `lake comparator` independently replays the exported proof term in the Lean kernel.

## Contents

- `submission/Solution.lean` — standalone self-contained Lean 4 proof
- `check_output.txt` — exact JSON verdict line from `check_local.py` / `lake comparator`
- `log.md` — redacted, timestamped development and verification log

## Reproduction

Copy `submission/Solution.lean` into a submission directory and run the PC-000363 verifier (`python3 check.py <submission_dir>`) under Lean v4.35.0 with the task's Mathlib/PhysLean environment and bubblewrap.
