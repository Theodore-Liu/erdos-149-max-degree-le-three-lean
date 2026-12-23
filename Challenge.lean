/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib

/-!
# Erdős Problem 149, `sq(G) ≤ 10` when `Δ(G) ≤ 3`: statement

The definitions below are verbatim copies of the formal-conjectures definitions used by
`FormalConjectures/ErdosProblems/149.lean` at commit `f7c94ead8e854bbbda427bf4d1238d3a6074a66a`,
and the theorem statement is a verbatim copy of `erdos_149.variants.max_degree_le_three` there.
Reference: <https://www.erdosproblems.com/149>.
-/

@[expose] public section

/-! ## Definitions

Copied verbatim from google-deepmind/formal-conjectures at commit
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a` (Apache-2.0, Copyright 2026 The Formal Conjectures
Authors): `SimpleGraph.StronglyIndependent`, `SimpleGraph.IsStrongEdgeColoring` and
`SimpleGraph.strongChromaticIndex` from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/StrongEdgeColouring.lean`. Only
declarations needed by the statement are kept.
-/

open Finset

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Two edges `e` and `f` (given as unordered pairs) are *strongly independent* in `G` if no
endpoint of `e` equals or is adjacent to an endpoint of `f`. -/
def StronglyIndependent (e f : Sym2 V) : Prop :=
  ∀ u ∈ e, ∀ v ∈ f, u ≠ v ∧ ¬ G.Adj u v

/-- A colouring of the edges of `G` with `k` colours is a *strong edge colouring* if any two
distinct edges of the same colour are strongly independent. Equivalently, each colour class
induces a union of vertex-disjoint edges. -/
def IsStrongEdgeColoring {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → c e = c f → G.StronglyIndependent e.1 f.1

/-- The *strong chromatic index* `sq(G)`: the least number of colours in a strong edge
colouring of `G`. -/
noncomputable def strongChromaticIndex : ℕ :=
  sInf {k : ℕ | ∃ c : G.edgeSet → Fin k, G.IsStrongEdgeColoring c}

end SimpleGraph

open Finset SimpleGraph

namespace Erdos149

/-- Andersen [An92] and Horák, He and Trotter [HHT93] proved $sq(G) \le 10$ when
$\Delta \le 3$. This agrees with the conjectured bound $\frac{5\Delta^2 - 2\Delta + 1}{4}$ for
odd $\Delta$. -/
theorem erdos_149.variants.max_degree_le_three (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.maxDegree ≤ 3) :
    G.strongChromaticIndex ≤ 10 := by
  sorry

end Erdos149
