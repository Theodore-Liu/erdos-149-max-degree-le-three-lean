# Erdős Problem 149 in Lean: sq(G) ≤ 10 when Δ(G) ≤ 3


A Lean 4 proof of `Erdos149.erdos_149.variants.max_degree_le_three` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f7c94ead8e854bbbda427bf4d1238d3a6074a66a/FormalConjectures/ErdosProblems/149.lean)
(commit `f7c94ead`), one of the statements of
[Erdős Problem 149](https://www.erdosproblems.com/149):

| formal-conjectures declaration | statement | proof here |
|---|---|---|
| `Erdos149.erdos_149.variants.max_degree_le_three` | `G.maxDegree ≤ 3 → G.strongChromaticIndex ≤ 10` | `Erdos149Proof.erdos_149_variants_max_degree_le_three` (`Erdos149MaxDegreeLeThreeLean/Basic.lean`) |

Two edges are strongly independent if no endpoint of one equals or is adjacent to an endpoint of
the other; `strongChromaticIndex G` is the least `k` such that the edges of `G` can be coloured
with `k` colours so that any two distinct edges of the same colour are strongly independent. So
the theorem says: every finite graph of maximum degree at most 3 has a strong edge colouring with
10 colours.

**Source of the mathematics.** The theorem is due independently to L. D. Andersen, *The strong
chromatic index of a cubic graph is at most 10*, Discrete Mathematics 108 (1992), 231-252, and to
P. Horák, Q. He and W. T. Trotter, *Induced matchings in cubic graphs*, Journal of Graph Theory 17
(1993), 151-160. The mathematics is not ours; this repository contributes the Lean proof. It
follows the argument of Horák, He and Trotter: induction on the number of edges; a vertex of
degree 1 or 2 is handled by their Lemma 1 (`step_lowdeg`); otherwise the graph is cubic on its
non-isolated vertices, the edges outside a shortest cycle and its pendant edges are coloured by
induction, and the cycle and pendant edges are coloured by their case analysis on the girth
(`n = 3, 4, 5, 6, ≥ 7`, `cubic_case`), with Hall's theorem for the systems of distinct
representatives. At two steps (Lemma 2 case (5b), and Subcase 4a) our proof takes a different
route from the paper; see the comment before `core_colouring` in `Basic.lean`.

The proof uses no `native_decide` and only the axioms `propext`, `Classical.choice`,
`Quot.sound`.

## Earlier Lean work

Our proof was developed independently; we found afterwards that others had already formalized
this result in Lean, in their own wording. No code is shared.

- [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) (by 2026-12-08),
  for its own statement of the strong edge colouring conjecture (Open Problem Garden), not the
  formal-conjectures declaration:
  [`opg-strong-edge-colouring-conjecture.R1.H1.lean`](https://github.com/lefttosolve2/open-math-agents/blob/2f1f804acce28d6c430e00a73952c17a2135fc7a/proofs/opg-strong-edge-colouring-conjecture.R1.H1.lean)
  proves the cases of maximum degree 2 and 3 (the reduction file proves Δ ≤ 1), citing Horák, He
  and Trotter and Lužar, Mačajová, Soták and Švecová (arXiv:2410.01049);
  [`opg-strong-edge-colouring-conjecture.R2.H2.lean`](https://github.com/lefttosolve2/open-math-agents/blob/2f1f804acce28d6c430e00a73952c17a2135fc7a/proofs/opg-strong-edge-colouring-conjecture.R2.H2.lean)
  proves the cubic case (every vertex of degree 0 or 3), following Horák, He and Trotter.

What this repository adds is narrow: a proof of `erdos_149.variants.max_degree_le_three` exactly as
stated in formal-conjectures at the pinned commit `f7c94ead`, packaged for Palomar. Neither the
result nor its Lean proof is new.

## Layout

- `Challenge.lean`: definitions copied verbatim from formal-conjectures and the statement
  (with `sorry`).
- `Solution.lean`: the same statement, proved.
- `Erdos149MaxDegreeLeThreeLean/Defs.lean`: the same definitions as `Challenge.lean`;
  `Erdos149MaxDegreeLeThreeLean/FCApi.lean`: two lemmas (`SimpleGraph.StronglyIndependent.symm`,
  `SimpleGraph.strongChromaticIndex_le_of_coloring`) copied from formal-conjectures.
- `Erdos149MaxDegreeLeThreeLean/Basic.lean`: the proof.
- `comparator.json`, `formalization.yaml`, `upstream-check.json`.

## Build and check

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`: Lean v4.36.0, Mathlib v4.36.0), Python 3, and `bwrap` for Comparator.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py     # module headers, <= 10,000 lines per file
./scripts/verify-comparator.sh            # Solution proves exactly the Challenge statement
ruby scripts/validate-formalization.rb    # formalization.yaml (needs Ruby)
```

Check against formal-conjectures (statement match and axioms):

```sh
git clone https://github.com/google-deepmind/formal-conjectures fc
git -C fc checkout f7c94ead8e854bbbda427bf4d1238d3a6074a66a
(cd fc && lake exe cache get && lake build FormalConjectures.ErdosProblems.«149»)
python3 scripts/check_upstream.py fc
python3 scripts/check_defs_text.py fc
```

`check_upstream.py` compiles the proof module inside the formal-conjectures checkout with this
repository's definitions replaced by the upstream file, and checks
`example : type_of% @Erdos149.erdos_149.variants.max_degree_le_three := @Erdos149Proof.erdos_149_variants_max_degree_le_three`
and `#print axioms`. `check_defs_text.py` checks that every definition in `Defs.lean` and
`Challenge.lean` and the statement in `Challenge.lean` occur character for character in the
upstream files.

## Verification output

See `VERIFICATION.md` (axioms: `propext`, `Classical.choice`, `Quot.sound` only).

## AI use

All Lean code in this repository was written by Claude Opus 5.5 agents in Claude Code. A
deterministic gate (compile, forbidden-token scan, `#print axioms`, statement match against
formal-conjectures) accepted each file; no model judged its own output. No human reviewed the proof
or audited the statement by hand; agreement of the statement with formal-conjectures was checked
mechanically. Jingze Liu chose to submit and is responsible for this repository. Details are in
`formalization.yaml`.

## Licence

Apache-2.0. The copied definitions, lemmas and statement are from formal-conjectures
(Apache-2.0, The Formal Conjectures Authors).

To submit to Palomar, use the [submission form](https://submit.palomar-registry.org/).
