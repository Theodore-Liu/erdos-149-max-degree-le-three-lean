/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos149MaxDegreeLeThreeLean

/-!
# Erdős Problem 149, `sq(G) ≤ 10` when `Δ(G) ≤ 3`: proof

Comparator checks that the theorem has the same statement as in `Challenge.lean`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Erdos149

theorem erdos_149.variants.max_degree_le_three (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.maxDegree ≤ 3) :
    G.strongChromaticIndex ≤ 10 :=
  Erdos149Proof.erdos_149_variants_max_degree_le_three V G hG

end Erdos149
