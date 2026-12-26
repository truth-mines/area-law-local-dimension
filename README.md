# The Constant in the One-Dimensional Area Law Is at Least Quadratic in the Logarithm of the Local Dimension

Standalone Lean 4.35.0 formalization over Mathlib proving that the entanglement entropy of the
unique ground state of a gapped, frustration-free, nearest-neighbour one-dimensional quantum spin
chain of uniform local dimension $d$ can scale as $\Omega((\log d)^2)$ even when every subset of
bond projections has spectral gap at least $1/4$.

## Main Results (`Challenge.lean`)

Consider a chain of $m$ sites with local dimensions $d : \operatorname{Fin} m \to \mathbb{N}$ and
computational basis `SpinWord d := (i : Fin m) → Fin (d i)`. A `ProjectionChain d γ` consists of:

- an orthogonal projection $h_b$ (`IsHermitian` and $h_b^2 = h_b$) on each nearest-neighbour bond
  $b \in \{0, \dots, m - 2\}$, strictly supported on `{b, b + 1}` in the exact tensor-factor sense
  (`SupportedOn`, acting as $B \otimes I$ under `splitSpinSites`);
- a unit vector $\Omega$ (`norm_ground`) annihilated by every bond projection ($h_b \Omega = 0$)
  that spans $\ker\bigl(\sum_b h_b\bigr)$ (`unique`);
- uniform subset spectral gap at least $\gamma$: for every subset $S$ of bonds and every nonzero
  eigenvalue $\mu$ of $\sum_{b \in S} h_b$, we have $\gamma \le \mu$ (`gap`).

The ground-state entanglement entropy `C.entropy k` (in nats) across the cut after the first $k$
sites is the von Neumann entropy $\sum_i -\lambda_i \log \lambda_i$ (`Real.negMulLog`) of the
reduced density matrix `reducedDensityMatrix (firstSites m k) C.ground`.

| Audited Lean declaration (`Challenge.lean`) | Statement |
| :--- | :--- |
| `AreaLawLocalDimension.exists_chain` | For every prime $q > 16$ and every $n > 0$, there exists a `ProjectionChain` on $2n$ sites of uniform local dimension $d = q^{4n}$, uniform subset spectral gap at least $(1 - 4/\sqrt{q})/3$, and exact middle-cut entropy $n^2 \log q$. |
| `AreaLawLocalDimension.exists_entropy_eq_sq` | Specializing to $q = 257$ gives uniform subset spectral gap at least $1/4$ and exact middle-cut entropy $(\log d)^2 / (16 \log 257)$ for $d = 257^{4n}$. |
| `AreaLawLocalDimension.no_subquadratic_area_law` | For every $\delta > 0$ and every $K \in \mathbb{R}$, there exist $m, d, k$ and a `ProjectionChain` of uniform dimension $d$ with uniform subset spectral gap at least $1/4$ such that $K (\log d)^{2 - \delta} < C.\text{entropy}\; k$. |

Because `ProjectionChain.gap` bounds every subset $S$ of bonds, each chain simultaneously
satisfies the global gap hypothesis ($S = \text{all bonds}$), the contiguous-interval local gap
hypothesis, and the all-subsets local gap hypothesis at the uniform subset gap bound $\gamma$
specified for its family—namely $\gamma = (1 - 4/\sqrt{q})/3$ in `exists_chain` for primes
$q > 16$, and $\gamma = 1/4$ in the $q = 257$ specialization (`exists_entropy_eq_sq` and
`no_subquadratic_area_law`)—with operator norm $\|h_b\| \le 1$.

## Problem Answered and Literature Context

(This section summarizes external literature context and is not formalized in Lean.)

- **Aharonov, Arad, Landau, and Vazirani (FOCS 2011, Section 1.4, DOI `10.1109/FOCS.2011.91`)**
  discussed deducing a 2D area law from an improved 1D area law of order $O(\log d)$ via column
  fusing.
- **Arad, Landau, and Vazirani (Phys. Rev. B 85, 195145, 2012, `arXiv:1111.2970`, Conclusions)**
  noted that improving the 1D frustration-free bound to linear in $\log d$ would imply area laws
  in all dimensions, whereas any $(\log d)^{2-\delta}$ bound would imply a sub-volume law in low
  dimensions.
- **`no_subquadratic_area_law`** shows that both improvements are impossible already for
  frustration-free nearest-neighbour projection chains with uniform subset gap at least $1/4$.
- Combined with the explicitly published upper bound $O(\gamma^{-5/6}\log^{7/3}(d/\gamma))$ for
  locally gapped frustration-free chains of projections (Anshu, Arad, and Gosset, *Commun. Math.
  Phys.* 393, 2022, `arXiv:1905.11337`, Theorem 1.1), the optimal exponent of $\log d$ in this
  setting lies in $[2, 7/3]$.
- Our chains act jointly on all degrees of freedom inside each site, so this result does not
  obstruct higher-dimensional proofs that exploit intra-column locality along the cut (such as
  Anshu–Arad–Gosset STOC 2022 `arXiv:2103.02492` or direct 2D proofs such as
  `AxiomMath/AreaLaw2D`).

## Proof Architecture (`AreaLawLocalDimensionImpl/`)

All 26 internal modules under `AreaLawLocalDimensionImpl/` are carried over from the exact
transitive import closure of `TruthMines.AreaLawLocalDimension.Main` (17 package modules plus 9
shared `Core` modules):

1. **Configurations and sites** (`Arrays.lean`, `Configurations.lean`, `Sites.lean`): Basis states
   are tuples $(U, V, Y, I, J)$ over $\mathbb{F}_q = \mathrm{ZMod}\; q$ ($U, V \in \mathbb{F}_q^{n \times 2n}$,
   $Y \in \mathbb{F}_q^{2n \times n}$, $I, J \in \mathbb{F}_q^{n \times n}$) with triangular
   support constraints $U_{at} = V_{at} = 0$ for $t < a$ and $Y_{tb} = 0$ for $t > n + b$, and
   conserved mismatch (defect) $E = I - J - UY \in \mathbb{F}_q^{n \times n}$. Distributing columns
   of $U, V$, rows of $Y$, rows of $I$ on $t < n$, and columns of $J$ on $t \ge n$ gives at most
   $4n$ field elements per site (`dims_dvd` shows each site dimension divides $q^{4n}$).
2. **Moves, polynomial phase, and locality** (`Configurations.lean`, `Gauge.lean`, `Locality.lean`):
   Three families of $E$-preserving moves—nearest-neighbour shears (`smv`), left boundary
   translations (`lmv` at `lft a`), and right boundary translations (`rmv` at `rgt b` carrying the
   nonlocal scalar `rres` depending on $E$)—are conjugated by the additive character
   $\psi(x) = e^{2\pi i x / q}$ (`ZMod.stdAddChar`) evaluated on the degree-4 polynomial phase
   `Arr.gauge` ($\varphi = \sum_{a,b}\sum_t V_{at} Y_{tb}(I_{ab} - \sum_{t' \le t} U_{at'} Y_{t'b})$,
   built via `cub` in `Gauge.lean`). The coboundaries `gauge_smv`, `gauge_lmv`, and `gauge_rmv`
   cancel the nonlocal defect scalar and make every active move strictly 1-site or 2-site local.
3. **Projections and uniform subset gap** (`Averages.lean`, `Projections.lean`, `Gap.lean`):
   Averaging over each move group yields orthogonal projections `P phase i` indexed by `Term n`
   (`bond`, `left`, `right`). Non-commuting pairs form finite-field Heisenberg pairs whose averaged
   projections satisfy the compression identity $P_i P_j P_i = q^{-1} P_i$ on the orthogonal
   complement of the commutator-fixed subspace (so $q^{-1}$ is the squared overlap, yielding a
   $q^{-1/2}$ estimate on the cross terms of the complementary projections $1 - P_i$). Because
   each term has at most $4$ non-commuting partners (`Term.Adj`), summing over any subset $T$ of
   terms gives the quadratic gap bound $H_T^2 \ge (1 - 4/\sqrt{q}) H_T$ (`sum_gap`).
4. **Unique ground state** (`Kernel.lean`): Commutators of shears and boundary translations
   generate all allowed translations of $U, V, Y$. After removing the gauge phase, any common fixed
   vector is forced to vanish wherever $E \ne 0$ (by comparing two translation orders of $V$ and
   $Y$) and to be constant on $E = 0$, proving uniqueness up to scalars (`exists_eq_smul_ground`)
   with ground state supported on $E = 0$ with phase $\psi(-\varphi)$.
5. **Exact middle-cut entropy** (`FlatEntropy.lean`, `MiddleCut.lean`): Across the cut after $n$
   sites, $E = A_L - A_R$ separates into left and right matrices, and on $E = 0$ the phase
   $\varphi$ splits additively across the cut. Translation invariance of $I$ and $J$ gives equal
   weight to all $q^{n^2}$ values of $A_L = A_R$, producing a flat Schmidt spectrum of rank
   $q^{n^2}$ and exact entanglement entropy $n^2 \log q$ (`entropy_ground`).
6. **Grouping, padding, and final assembly** (`Grouping.lean`, `Padding.lean`, `Transport.lean`,
   `Main.lean`): Assigning each `Term n` to one bond (`Term.bondOf`) places at most $3$ terms on
   any bond (`Term.card_bondOf_le`). Replacing each bond's terms by the single orthogonal
   projection `1 - bondProj hn b` onto the complement of their common fixed space retains at least
   a third of the subset gap (`group_gap`), giving gap $(1 - 4/\sqrt{q})/3$ (`exists_base_chain`).
   Padding each site with an auxiliary register to uniform dimension $q^{4n}$ (`ProjectionChain.pad`)
   preserves locality, uniqueness, entropy, and the subset gap bound, establishing `exists_chain`,
   `exists_entropy_eq_sq`, and `no_subquadratic_area_law`.
7. **Challenge/Solution bridge** (`Solution.lean`): `Solution.lean` repeats the exact audited
   Mathlib-only definitions from `Challenge.lean` and bridges `AreaLawLocalDimensionImpl`'s
   `DensityMatrix.vonNeumannEntropy` to `entanglementEntropy` via
   `DensityMatrix.vonNeumannEntropy_eq_sum_negMulLog`.

## Building and Verification

Requires Lean `v4.35.0` (see `lean-toolchain`):

```bash
lake build Challenge Solution
```

All three headline theorems in `Solution.lean` depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` in the verified `Solution`
development (`Challenge.lean` contains only the deliberate Comparator theorem placeholders), zero
`native_decide`, and zero `_private` constants in `Challenge.lean`.

## Provenance and License

Adapted from `tomato414941/truth-mines` (`TruthMines/AreaLawLocalDimension` at commit
`e521808c029acb4c43193cf6e4f716e8ee8f94a4`, PR `#1213`, companion manuscript at commit
`1c7326e90665a1b236118600693d87bac5e93f2f`). Released under the MIT License (`LICENSE`).
