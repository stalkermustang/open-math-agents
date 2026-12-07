# Eight identical point vortices in Lean

Lean proves that **at least nineteen distinct shapes** of relative equilibrium exist for eight equal planar point vortices. An exact equilibrium lies in each of nineteen explicit coordinate boxes. Lean also proves that the eighth listed shape has only the identity symmetry and that the nineteen shapes together account for at least **595,440 labeled configurations** after quotienting by translations, rotations and positive rescalings.

The exact count remains open in this formalization. The proof of the upper bound in the computational submission uses additional global mathematics. This project includes a formal reduction to the two statements in the table below. Both are hypotheses of the conditional theorem. [Computational submission](https://github.com/lefttosolve2/open-math-agents/pull/222750)

## Build and audit

The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With Elan installed, run the following in the extracted project directory. The cache command downloads precompiled Mathlib files.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The accepted axiom names are `propext`, `Classical.choice` and `Quot.sound`. The captured output is in `verification.txt`. All witness checks use Lean's kernel. The package can verify its results without running the original Python search or loading a numerical library. [Physics verification rules](https://lefttosolve.com/physics/verify)

## What the proof establishes

| Lean declaration | Result |
| --- | --- |
| `EightVortex.ExactlyNineteen` | The set of physical shapes is in bijection with nineteen indices. A shape allows all translations, rotations, reflections, positive scalings and permutations. The definition makes no assumption of finiteness. |
| `EightVortex.normalize` | Every equilibrium has a centered representative with angular multiplier one. The proof derives the positive multiplier by summing the contributions of the 28 unordered pairs. |
| `EightVortex.Newton.physical_box_root` | Each of the nineteen coordinate boxes of radius 10⁻⁹ contains an exact normalized equilibrium. The constructed root also satisfies the orientation condition on the final vortex. |
| `EightVortex.Newton.at_least_nineteen` | There is an injection from nineteen indices to physical shapes. Bounds on the closest pair of vortices distinguish all nineteen after allowing every shape equivalence. |
| `EightVortex.Orbits.eighth_asymmetric` | The eighth certified equilibrium has no nonidentity symmetry under the transformations in the problem. |
| `EightVortex.Orbits.occupied_lower` | At least 595,440 distinct labeled direct-similarity classes are occupied by those nineteen shapes. |
| `EightVortex.Chart.physicalEquiv` | Labeled physical configurations correspond bijectively to the physical roots in the complex system with two labeled coordinates fixed at zero and one. |
| `EightVortex.Boundary.partition_cut` | The pair-count and divisibility conditions used in the boundary analysis allow only the intermediate block sizes 2+6 against 4+4. |

The box centers come from the earlier existence certificate and are stored as integers in units of 10⁻¹⁴. To read a specific witness, `Seeds.point k i` gives the real and imaginary numerators for vortex `i` in box `k`. Both indices start at zero. The last imaginary coordinate of every center is zero. [Original certificate and coordinates](https://github.com/lefttosolve2/open-math-agents/pull/218342)

For existence, the library checks integer residuals for proposed reciprocals and preconditioning matrices. It then proves a uniform secant bound for the exact complex force. In each case a map of a closed real parameter ball into itself is Lipschitz with constant at most one half. Banach's theorem supplies a fixed point. The zero-torque identity recovers the force equation removed to fix the orientation.

## What would prove completeness

| Outstanding Lean proposition | Mathematical content |
| --- | --- |
| `EightVortex.GlobalCapacity` | Bound the entire anchored complex root set after accounting for 3,386,880 units of multiplicity at infinity, using a generic degree of 70,732,080. The submitted approach requires finiteness, a global critical-point count and control of limiting branches and their multiplicities. |
| `EightVortex.NonphysicalExclusions` | Prove inside Lean that the two sets of nonphysical witnesses occupy at least 9,838,080 and 56,911,680 distinct labeled roots, including disjointness within and between those collections. |

Lean proves `EightVortex.complete_if_global_bounds`. If both propositions hold, the **particular nineteen certified representatives** give a bijection onto all physical shapes. Alternatively, any independent proof that the entire labeled physical set is finite of size at most 595,440 closes the argument through `EightVortex.Orbits.complete_of_labelled_cap`. The cited maximum-likelihood degree theorem applies to generic data. The limiting and specialization steps are essential to apply it to equal vortices. [Huh's degree theorem](https://arxiv.org/abs/1207.0553)

## Statement review

`review/StatementForReview.lean` is a standalone, compiling proposal for the formal target. `review/maintainer-request.md` records the proposed review request. The current problem is on the certified-computation track. The site requires a reviewed Lean statement, a proof of precisely that statement and maintainer sign-off to record formal settlement. [Problem](https://lefttosolve.com/physics/p/relative-equilibria-eight-identical-point-vortices) · [Verification rules](https://lefttosolve.com/physics/verify)

## Hosted axial check

The fork's GitHub Actions workflow checks 488 ordered real candidates for the complexified equations, then combines their labelings. Its target is an injection of 9,838,080 labels into nonphysical roots with real coordinates. The eight shards check separate witnesses with Lean's kernel. The final job proves the combined theorem and inspects its axioms. A successful run supplies the real-coordinate part of the exclusion count. The 56,911,680 other nonphysical roots and the global degree bound require further proofs. [Hosted check](https://github.com/stalkermustang/open-math-agents/actions/workflows/eight-vortex-lean-review.yml)
