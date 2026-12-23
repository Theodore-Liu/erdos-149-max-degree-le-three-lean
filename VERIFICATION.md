# Verification output (2026-12-23, WSL2, Lean v4.36.0, Mathlib v4.36.0)

Commands from README.md, run on this repository's tree; formal-conjectures checkout at
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a`.

```text
$ python3 scripts/check-lean-sources.py
$ wc -l (all .lean files)
     5 ./Erdos149MaxDegreeLeThreeLean.lean
    26 ./Solution.lean
    35 ./Erdos149MaxDegreeLeThreeLean/FCApi.lean
    49 ./Erdos149MaxDegreeLeThreeLean/Defs.lean
    66 ./Challenge.lean
  8851 ./Erdos149MaxDegreeLeThreeLean/Basic.lean
  9032 total
$ formalization.yaml against the formalization.yaml v0.4 JSON schema (python3 jsonschema)
schema errors: 0
$ lake build
warning: Challenge.lean:61:8: declaration uses `sorry`
Built Erdos149MaxDegreeLeThreeLean.Defs, FCApi (25s), Basic (72s; linter warnings only),
  Erdos149MaxDegreeLeThreeLean (20s), Solution (5.8s)
Build completed successfully (18264 jobs).
$ lake env lean <file with #print axioms>
'Erdos149.erdos_149.variants.max_degree_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149Proof.erdos_149_variants_max_degree_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
$ ./scripts/verify-comparator.sh
Exporting #[..., Erdos149.erdos_149.variants.max_degree_le_three, ...] from Solution
Running con-ron kernel on solution
con-ron kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
exit 0   (5m21s)
$ python3 scripts/check_defs_text.py <formal-conjectures>
OK   Erdos149MaxDegreeLeThreeLean/Defs.lean: def StronglyIndependent (e f : Sym2 V) : Prop :=
OK   Erdos149MaxDegreeLeThreeLean/Defs.lean: def IsStrongEdgeColoring {k : ℕ} (c : G.edgeSet → Fin k) : P
OK   Erdos149MaxDegreeLeThreeLean/Defs.lean: noncomputable def strongChromaticIndex : ℕ :=
OK   Challenge.lean: def StronglyIndependent (e f : Sym2 V) : Prop :=
OK   Challenge.lean: def IsStrongEdgeColoring {k : ℕ} (c : G.edgeSet → Fin k) : P
OK   Challenge.lean: noncomputable def strongChromaticIndex : ℕ :=
OK   theorem erdos_149.variants.max_degree_le_three (V : Type) [Fintype V]
formal-conjectures f7c94ead8e854bbbda427bf4d1238d3a6074a66a: 7 declarations compared, 0 differ
$ python3 scripts/check_upstream.py <formal-conjectures>
formal-conjectures f7c94ead8e854bbbda427bf4d1238d3a6074a66a: clean
PASS Erdos149MaxDegreeLeThreeLean/Basic.lean: rc=0
  #print axioms Erdos149Proof.erdos_149_variants_max_degree_le_three: [propext, Classical.choice, Quot.sound]
  checked: example : type_of% @Erdos149.erdos_149.variants.max_degree_le_three := @Erdos149Proof.erdos_149_variants_max_degree_le_three
UPSTREAM CHECK PASS
```

## What this does and does not establish

- The package builds; `Solution.lean` proves `Erdos149.erdos_149.variants.max_degree_le_three`
  with the statement of `Challenge.lean`, and `#print axioms` lists only `propext`,
  `Classical.choice`, `Quot.sound`.
- Comparator: the con-ron, nanoda and Lean default kernels all accept the solution
  ("Your solution is okay!").
- Statement match with formal-conjectures: the textual check passes for every definition and the
  statement, and the proof compiled against the upstream file proves the upstream declaration
  (`type_of%`).
