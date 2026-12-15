# Eventual Upper Bound `R(k, k) ≤ ⌊(623 / 200)^k⌋` for Diagonal Ramsey Numbers

Standalone Lean 4.35.0 formalization over Mathlib proving the eventual exponential upper bound

$$
R(k, k) \le \left\lfloor \left(\frac{623}{200}\right)^k \right\rfloor = \lfloor 3.115^k \rfloor
$$

for all sufficiently large $k$ (Erdős Problem #77), together with the implied asymptotic growth-rate
bound

$$
\limsup_{k \to \infty} R(k, k)^{1 / k} \le \frac{623}{200} = 3.115.
$$

The compared [`Challenge.lean`](Challenge.lean) interface also exports five definition-fidelity
certifications: unconditional equivalence between the two-edge-colouring and `SimpleGraph`
formulations (`forcesMono_iff_simpleGraph`), finiteness and exact minimality of the `sInf`
definition (`diagonalRamseyNumber_isLeast`), and the exact small diagonal Ramsey anchors
`R(1, 1) = 1`, `R(2, 2) = 2`, and `R(3, 3) = 6`.

## Mathematical Context

Let `R(k, k) = diagonalRamseyNumber k` be the smallest natural number `n` such that every
two-colouring of the edges of the complete graph $K_n$ contains a monochromatic $K_k$. F. P. Ramsey
(*Proceedings of the London Mathematical Society* **s2-30**(1), 1930, 264–286,
`doi:10.1112/plms/s2-30.1.264`) established finiteness of $R(k, k)$ for all $k$, P. Erdős and
G. Szekeres (*Compositio Mathematica* **2**, 1935, 463–470) proved
$R(k, k) \le \binom{2k - 2}{k - 1} \le 4^k$, and P. Erdős (*Bulletin of the American Mathematical
Society* **53**(4), 1947, 292–294, `doi:10.1090/S0002-9904-1947-08785-1`) established the lower
bound $R(k, k) \ge \lfloor 2^{k / 2} \rfloor$, leaving open the existence and exact value of
$\lim_{k \to \infty} R(k, k)^{1 / k}$ ([Erdős Problem #77](https://www.erdosproblems.com/77)).

- **Subexponential and exponential upper bounds in the cited literature**:
  - D. Conlon (*Annals of Mathematics* **170**(2), 2009, 941–960,
    `doi:10.4007/annals.2009.170.941`) obtained a superpolynomial improvement over the
    Erdős–Szekeres bound.
  - M. Campos, S. Griffiths, R. Morris, and J. Sahasrabudhe (`arXiv:2303.09521`, 2023) obtained the
    first exponential improvement below base $4$, proving $R(k, k) \le (4 - \varepsilon)^k$ for
    some constant $\varepsilon > 0$.
  - P. Gupta, N. Ndiaye, S. Norin, and L. Wei (`arXiv:2407.19026`, 2024) established
    $R(k, k) \le (3.8)^{k + o(k)}$ (specifically $(3.7992\ldots)^{k + o(k)}$).
  - Z. Lu and S. Wang (`arXiv:2609.14525`, 2026) proved $R(k, k) \le 3.69507^k$ for all
    sufficiently large $k$.
  - Z. Zhao, W. Booth-Clibborn, and C. Schwahn (`w2ll2am/diagonal-ramsey`, 2026) formalized
    $R(k, k) \le 3.4986238^k$ for all sufficiently large $k$.
  - G. Chen, Q. Fan, and C. Wang (`arXiv:2612.04894`, 2026) proved $R(n, n) \le 3.4451^n$ for all
    sufficiently large $n$.
- **Comparison and caveat**: For sufficiently large $k$, the asymptotic base `623 / 200 = 3.115`
  proved here is strictly smaller than the bases in all six cited upper bounds above; global
  priority relative to the full literature outside these cited works is not claimed or verified.
- **Scope boundary**: The threshold `K : ℕ` in `diagonal_ramsey`, `ramsey_two_edge_colours`, and
  `diagonalRamseyNumber_le_floor` is existential and non-effective. This repository provides no
  explicit `K`, no lower bound on $R(k, k)$, no off-diagonal or multicolour Ramsey bounds, and does
  not resolve the existence or exact value of $\lim_{k \to \infty} R(k, k)^{1 / k}$.

## Main Verified Theorems (`Challenge.lean`)

All 9 declarations below are stated in [`Challenge.lean`](Challenge.lean) using only three local
definitions (`EventualUpper`, `ForcesMono`, `diagonalRamseyNumber`) built over Mathlib primitives
and are proved in [`Solution.lean`](Solution.lean) (via `DiagonalRamseyImpl`) with zero `sorry`,
zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

| Declaration | Statement |
| :--- | :--- |
| `DiagonalRamsey.forcesMono_iff_simpleGraph` | `∀ k n : ℕ, ForcesMono k n ↔ ∀ G : SimpleGraph (Fin n), ∃ S : Finset (Fin n), G.IsNClique k S ∨ Gᶜ.IsNClique k S` |
| `DiagonalRamsey.diagonalRamseyNumber_isLeast` | `∀ k : ℕ, IsLeast {n : ℕ | ForcesMono k n} (diagonalRamseyNumber k)` |
| `DiagonalRamsey.diagonalRamseyNumber_one` | `diagonalRamseyNumber 1 = 1` |
| `DiagonalRamsey.diagonalRamseyNumber_two` | `diagonalRamseyNumber 2 = 2` |
| `DiagonalRamsey.diagonalRamseyNumber_three` | `diagonalRamseyNumber 3 = 6` |
| `DiagonalRamsey.diagonal_ramsey` | `EventualUpper (623 / 200)` |
| `DiagonalRamsey.ramsey_two_edge_colours` | `∃ K : ℕ, ∀ k : ℕ, K ≤ k → ForcesMono k ⌊(623 / 200 : ℝ) ^ k⌋₊` |
| `DiagonalRamsey.diagonalRamseyNumber_le_floor` | `∃ K : ℕ, ∀ k : ℕ, K ≤ k → diagonalRamseyNumber k ≤ ⌊(623 / 200 : ℝ) ^ k⌋₊` |
| `DiagonalRamsey.diagonalRamseyNumber_growth_rate` | `Filter.limsup (fun k : ℕ => (diagonalRamseyNumber k : ℝ) ^ ((k : ℝ)⁻¹)) Filter.atTop ≤ 623 / 200` |

Because `diagonalRamseyNumber_le_floor` certifies `0 ≤ (diagonalRamseyNumber k : ℝ) ^ ((k : ℝ)⁻¹) ≤ 623 / 200`
for all `k ≥ max K 1`, the `ℝ`-valued `Filter.limsup` in `diagonalRamseyNumber_growth_rate` is
non-degenerate (it does not fall back to `sInf ∅ = 0`).

## Module and Declaration Index

| Module | Verified Public Definitions and Declarations |
| :--- | :--- |
| `Challenge.lean` | Proof-free public interface (`EventualUpper`, `ForcesMono`, `diagonalRamseyNumber`) and all 9 compared theorem declarations |
| `DiagonalRamseyImpl/ChallengeDefs.lean` | Byte-identical mirror of `Challenge.lean`'s imports and 3 public definitions |
| `DiagonalRamseyImpl/Export.lean` | Proofs of all 9 compared `DiagonalRamsey.*` declarations |
| `DiagonalRamseyImpl/Certificate.lean` | `DiagonalRamseyImpl.diagonal_ramsey` |
| `DiagonalRamseyImpl/Question.lean` | `DiagonalRamseyImpl.EventualUpper` |
| `DiagonalRamseyImpl/Average.lean` | `orient`, `moveTerm`, `Tests`, `tests_impossible`, `center_small`, `good_subset` |
| `DiagonalRamseyImpl/Bands.lean` | `Degrees`, `Band`, `Band.mix`, `degree_pair`, `Band.join`, `Band.improves`, `finish` |
| `DiagonalRamseyImpl/Checker.lean` | `Line`, `Line.real`, `family`, `ref`, `ref_sound`, `mix_le`, `Anchor`, `Anchor.check` |
| `DiagonalRamseyImpl/Closure.lean` | `supported_of_mem`, `Supported.swap`, `mix_exp`, `Supported.mix`, `Improves`, `ClosedFamily` |
| `DiagonalRamseyImpl/Columns.lean` | `power_cancel`, `Diffuse`, `Window`, `eventually_window`, `mass_mono`, `Diffuse.compare` |
| `DiagonalRamseyImpl/Concentration.lean` | `Optimum.small_mass`, `allowance_compare`, `raised_pivots` |
| `DiagonalRamseyImpl/Correlation.lean` | `total`, `mass`, `prob`, `factor`, `diff`, `centered`, `tilt`, `gram` |
| `DiagonalRamseyImpl/Descent.lean` | `Arena`, `Arena.shrink`, `Arena.left`, `Arena.right`, `cap`, `side`, `Stable` |
| `DiagonalRamseyImpl/Enclosure.lean` | `combine`, `envelope`, `expQ`, `corner`, `factorQ`, `low`, `high`, `slope` |
| `DiagonalRamseyImpl/FinalPrices.lean` | `excess`, `excess_val`, `Logs`, `Logs.check`, `Logs.Valid`, `Logs.sound`, `Price`, `Price.check` |
| `DiagonalRamseyImpl/Fixed.lean` | `scale`, `prec`, `val`, `scale_pos`, `prec_pos`, `val_nn`, `val_pos`, `val_lt_one` |
| `DiagonalRamseyImpl/Game.lean` | `Game`, `Game.restrict`, `Game.redMove`, `Game.blueMove`, `budget`, `allowance`, `Pivots` |
| `DiagonalRamseyImpl/Graph.lean` | `Avoid`, `Avoid.mono`, `Avoid.pos`, `nb`, `nb_sub`, `Avoid.step`, `nb_union`, `sum_nb` |
| `DiagonalRamseyImpl/Grids.lean` | `balancedGrid`, `redGrid`, `blueGrid` |
| `DiagonalRamseyImpl/Intervals.lean` | `Verified`, `total`, `pad`, `pad_pos`, `costs`, `Segment`, `check`, `sound` |
| `DiagonalRamseyImpl/Joint.lean` | `onSet`, `weight`, `norm`, `norm_nn`, `hom`, `empty_part`, `base_pos`, `value` |
| `DiagonalRamseyImpl/Kernels.lean` | `Positive`, `Kernel`, `Kernel.positive`, `kernel_of_gram`, `Kernel.scale`, `Kernel.add`, `Kernel.pow`, `Profile` |
| `DiagonalRamseyImpl/Layer.lean` | `Layer`, `raw`, `base`, `part`, `ratio`, `gain`, `cost`, `part_nn` |
| `DiagonalRamseyImpl/Moments.lean` | `Spread`, `Spread.moment`, `inv_moment`, `correct`, `correct_mul`, `correct_mean`, `Spread.correct_test` |
| `DiagonalRamseyImpl/Moves.lean` | `MatrixBound`, `MatrixBound.mono`, `failed_bound`, `Optimum.diffuse`, `Optimum.blue_test`, `Optimum.red_test` |
| `DiagonalRamseyImpl/Optimum.lean` | `score`, `score_swap`, `score_partition`, `simplex`, `simplex_nonempty`, `simplex_compact`, `normalize`, `Optimum` |
| `DiagonalRamseyImpl/Perturb.lean` | `test`, `SupportedOn`, `all`, `restrict`, `restrict_nb`, `test_nn`, `test_norm`, `test_base` |
| `DiagonalRamseyImpl/Powers.lean` | `sum_powers`, `power_tangent`, `marginal`, `decreases` |
| `DiagonalRamseyImpl/Projection.lean` | `Weighted.project` |
| `DiagonalRamseyImpl/Rates.lean` | `Term`, `test`, `check`, `sound` |
| `DiagonalRamseyImpl/Response.lean` | `response`, `response_nn`, `response_mono`, `response_tangent`, `response_sq`, `both`, `response_bound` |
| `DiagonalRamseyImpl/Symmetry.lean` | `charge_convex`, `Prices.between`, `wide` |
| `DiagonalRamseyImpl/Threshold.lean` | `Layer.shift`, `Sweep`, `Locked`, `Winner.below`, `failed_sweep`, `Layer.sensitivity`, `Locked.test` |
| `DiagonalRamseyImpl/TiltCosts.lean` | `full`, `partialCost`, `Ready`, `corrected` |
| `DiagonalRamseyImpl/Tradeoff.lean` | `boost`, `tilt`, `charge`, `boost_pos`, `boost_id`, `tilt_ge`, `tilt_le`, `tilt_deriv` |
| `DiagonalRamseyImpl/TwinMoves.lean` | `Prices`, `measure`, `test`, `unrestricted`, `main_test`, `move`, `defeats`, `Winner.spread` |
| `DiagonalRamseyImpl/TwinProjection.lean` | `Terminal`, `joint_log`, `joint_band` |
| `DiagonalRamseyImpl/Weights.lean` | `Plane`, `Fits`, `Supported`, `Density`, `Weighted`, `Fits.swap`, `Supported.mono`, `Weighted.start` |
| `DiagonalRamseyImpl/Witnesses.lean` | `balanced`, `unequal`, `menu`, `lines0`, `lines1`, `lines2`, `lines3`, `lines4` |
| `DiagonalRamseyImpl.lean` | Root library re-exporting `ChallengeDefs`, `Certificate`, and `Export` |
| `Solution.lean` | Thin top-level entry point re-exporting `DiagonalRamseyImpl` for Palomar Comparator |

## Building and Verifying

Requires Lean `v4.35.0` (managed automatically via `elan` and [`lean-toolchain`](lean-toolchain)).

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

## Provenance and Citations

### Background Literature

- **G. Chen, Q. Fan, and C. Wang**, *A new upper bound for diagonal Ramsey numbers $R(n, n)$*,
  `arXiv:2612.04894` (2026).
- **Z. Lu and S. Wang**, *Retained-Set Descent for Diagonal Ramsey Numbers*, `arXiv:2609.14525`
  (2026).
- **P. Gupta, N. Ndiaye, S. Norin, and L. Wei**, *Optimizing the CGMS upper bound on Ramsey
  numbers*, `arXiv:2407.19026` (2024).
- **M. Campos, S. Griffiths, R. Morris, and J. Sahasrabudhe**, *An exponential improvement for
  diagonal Ramsey*, `arXiv:2303.09521` (2023).
- **D. Conlon**, *A new upper bound for diagonal Ramsey numbers*, Annals of Mathematics **170**(2)
  (2009), 941–960, `doi:10.4007/annals.2009.170.941`.
- **P. Erdős**, *Some remarks on the theory of graphs*, Bulletin of the American Mathematical
  Society **53**(4) (1947), 292–294, `doi:10.1090/S0002-9904-1947-08785-1`.
- **P. Erdős and G. Szekeres**, *A combinatorial problem in geometry*, Compositio Mathematica **2**
  (1935), 463–470.
- **F. P. Ramsey**, *On a Problem of Formal Logic*, Proceedings of the London Mathematical Society
  **s2-30**(1) (1930), 264–286, `doi:10.1112/plms/s2-30.1.264`.
- **Erdős Problem #77**, [https://www.erdosproblems.com/77](https://www.erdosproblems.com/77).

### Related Formalizations

- **`PALOMAR-2026-12-11-000041`** (`gdahia/MulticolourRamsey`, Gabriel Dahia): Lean 4
  formalization of Balister–Bollobás–Campos–Griffiths–Hurley–Morris–Sahasrabudhe–Tiba (*J. Amer.
  Math. Soc.* **39**, 2026, 765–780), proving multicolour Ramsey upper bounds and the two-colour
  bound $R(k, k) \le e^{-\delta k} 4^k$.
- **`https://github.com/sichen-wang/diagonal-ramsey-numbers`** (Zhipeng Lu and Sichen Wang): Lean
  4.32.1 formalization accompanying `arXiv:2609.14525`, proving $R(k, k) \le 3.69507^k$ for all
  sufficiently large $k$.
- **`https://github.com/w2ll2am/diagonal-ramsey`** (Zhipu Zhao, William Booth-Clibborn, and Casper
  Schwahn): Lean 4 formalization proving $R(k, k) \le 3.4986238^k$ for all sufficiently large $k$.
- **`https://github.com/autonomy414941/truth-mines/pull/453`** (Toru Tanaka, commit
  `1fd8fcaab915589c50e4ab690a7b03d0b465ff5e`): source monorepo pull request packaged here into a
  standalone Palomar Comparator repository.

All Lean files in this repository were produced with agentic AI assistance under human supervision
by Toru Tanaka; see [`formalization.yaml`](formalization.yaml) for structured provenance,
automation, and review metadata.

## License

MIT — see [`LICENSE`](LICENSE).
