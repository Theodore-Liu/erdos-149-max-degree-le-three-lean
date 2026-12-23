/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib
public import Erdos149MaxDegreeLeThreeLean.Defs

/-!
# Two library lemmas from formal-conjectures

`SimpleGraph.StronglyIndependent.symm` and `SimpleGraph.strongChromaticIndex_le_of_coloring`,
copied verbatim from formal-conjectures
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/StrongEdgeColouring.lean` at commit
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a` (Apache-2.0, The Formal Conjectures Authors).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

lemma StronglyIndependent.symm {G : SimpleGraph V} {e f : Sym2 V}
    (h : G.StronglyIndependent e f) : G.StronglyIndependent f e := by
  intro u hu v hv
  obtain ⟨h1, h2⟩ := h v hv u hu
  exact ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩

lemma strongChromaticIndex_le_of_coloring {k : ℕ} (c : G.edgeSet → Fin k)
    (hc : G.IsStrongEdgeColoring c) : G.strongChromaticIndex ≤ k :=
  Nat.sInf_le ⟨c, hc⟩

end SimpleGraph
