/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib
public import Erdos149MaxDegreeLeThreeLean.Defs
public import Erdos149MaxDegreeLeThreeLean.FCApi

/-!
# Erdős Problem 149, variant `max_degree_le_three`: `sq(G) ≤ 10` when `Δ(G) ≤ 3`

We follow

* [HHT93] P. Horák, H. Qing, W. T. Trotter, *Induced matchings in cubic graphs*,
  J. Graph Theory 17 (1993), 151–160, Lemma 1 and the proof of the Theorem (pp. 153–159).

The same theorem is due independently to L. D. Andersen, *The strong chromatic index of a cubic
graph is at most 10*, Discrete Math. 108 (1992), 231–252.

## Shape of the formalisation

HHT induct on the number of vertices and first colour `G - H`, the graph `G` with the edges of a
subgraph `H` deleted (for Lemma 1, `H` is the star at a vertex of degree ≤ 2; for the main
argument, `H = (C ∪ U, F)` is a shortest cycle with its pendant edges). We keep the vertex type
fixed and induct on the number of edges; `G - H` is `G.deleteEdges D` with `D` the edge set of
`H`. Two edges not in `D` are "neighbours" (HHT's word for *not* strongly independent) in
`G.deleteEdges D` iff they are neighbours in `G`, provided no edge of `D` joins them
(`conf_deleteEdges`); this is the remark HHT make about `G - H` on p. 155, and it holds for
both choices of `H` because every edge at a vertex of `C` (resp. at `v`) lies in `D`.

The extension step is `extend`: a strong colouring `c₀` of the edges outside `D` plus a choice
`ψ` on the edges in `D` that (i) avoids the colours of the coloured neighbours (`avail`, HHT's
`S(e)`), and (ii) separates neighbouring uncoloured edges, gives a strong colouring of `G`.
`exists_sdr` is the Hall-theorem SDR argument HHT use throughout (p. 153).

* `step_lowdeg` is HHT Lemma 1 (a vertex of degree 1 or 2): each of its at most two edges has
  at most 8 coloured neighbours (`card_forb_le`), so at least two free colours.
* `cubic_case` is the central part of HHT's proof (girth cases n = 3, 4, 5, 6, ≥ 7, pp. 154–159).
  It is stated with the induction hypothesis it needs and is proved from the girth cases.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos149Proof

variable {V : Type*} [Fintype V]

/- ### Neighbouring edges -/

/-- Two edges *conflict* (HHT: are *neighbours*) if they are distinct and not strongly
independent. -/
def Conf (G : SimpleGraph V) (e f : Sym2 V) : Prop := e ≠ f ∧ ¬ G.StronglyIndependent e f

lemma Conf.symm {G : SimpleGraph V} {e f : Sym2 V} (h : Conf G e f) : Conf G f e :=
  ⟨h.1.symm, fun h' => h.2 h'.symm⟩

lemma isStrongEdgeColoring_iff {G : SimpleGraph V} {k : ℕ} (c : G.edgeSet → Fin k) :
    G.IsStrongEdgeColoring c ↔ ∀ e f : G.edgeSet, Conf G e.1 f.1 → c e ≠ c f := by
  constructor
  · intro h e f hef hc
    exact hef.2 (h e f (fun h' => hef.1 (congrArg Subtype.val h')) hc)
  · intro h e f hef hc
    by_contra hsi
    exact h e f ⟨fun h' => hef (Subtype.ext h'), hsi⟩ hc

/- ### Deleting the edges of a subgraph -/

lemma mem_edgeSet_deleteEdges {G : SimpleGraph V} {D : Set (Sym2 V)} {e : Sym2 V} :
    e ∈ (G.deleteEdges D).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ D := by
  rw [edgeSet_deleteEdges]
  exact Iff.rfl

lemma edgeSet_deleteEdges_subset (G : SimpleGraph V) (D : Set (Sym2 V)) :
    (G.deleteEdges D).edgeSet ⊆ G.edgeSet :=
  fun _ he => (mem_edgeSet_deleteEdges.1 he).1

/-- Deleting an edge set that contains an edge of `G` lowers the number of edges. -/
lemma ncard_deleteEdges_lt {G : SimpleGraph V} {D : Set (Sym2 V)} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (heD : e ∈ D) :
    (G.deleteEdges D).edgeSet.ncard < G.edgeSet.ncard := by
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.2 ⟨edgeSet_deleteEdges_subset G D, ?_⟩)
    (Set.toFinite _)
  intro h
  exact (mem_edgeSet_deleteEdges.1 (by rw [h]; exact he)).2 heD

/-- HHT p. 155: two edges of `G - H` are neighbours in `G - H` iff they are neighbours in `G`,
as long as no edge of `H` joins them. -/
lemma stronglyIndependent_deleteEdges {G : SimpleGraph V} {D : Set (Sym2 V)} {e f : Sym2 V}
    (hjoin : ∀ x ∈ e, ∀ y ∈ f, s(x, y) ∉ D) :
    (G.deleteEdges D).StronglyIndependent e f ↔ G.StronglyIndependent e f := by
  unfold StronglyIndependent
  constructor
  · intro h u hu v hv
    obtain ⟨h1, h2⟩ := h u hu v hv
    exact ⟨h1, fun h' => h2 (deleteEdges_adj.2 ⟨h', hjoin u hu v hv⟩)⟩
  · intro h u hu v hv
    obtain ⟨h1, h2⟩ := h u hu v hv
    exact ⟨h1, fun h' => h2 (deleteEdges_adj.1 h').1⟩

lemma conf_deleteEdges {G : SimpleGraph V} {D : Set (Sym2 V)} {e f : Sym2 V}
    (hjoin : ∀ x ∈ e, ∀ y ∈ f, s(x, y) ∉ D) :
    Conf (G.deleteEdges D) e f ↔ Conf G e f := by
  unfold Conf
  rw [stronglyIndependent_deleteEdges hjoin]

lemma degree_deleteEdges_le (G : SimpleGraph V) (D : Set (Sym2 V))
    (v : V) : (G.deleteEdges D).degree v ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply card_le_card
  intro w hw
  rw [mem_neighborFinset] at hw ⊢
  exact (deleteEdges_adj.1 hw).1

/- ### Extending a colouring of the edges outside `D` -/

variable (G : SimpleGraph V)

/-- The colours that the colouring `c₀` of the edges outside `D` forbids for the edge `e`:
the colours of its coloured neighbours. HHT's `S(e)` is the complement, `avail`. -/
noncomputable def forb (D : Set (Sym2 V)) (c₀ : G.edgeSet → Fin 10) (e : Sym2 V) :
    Finset (Fin 10) :=
  (univ.filter fun f : G.edgeSet => f.1 ∉ D ∧ Conf G e f.1).image c₀

/-- HHT's `S(e)`: the colours still available for `e`. -/
noncomputable def avail (D : Set (Sym2 V)) (c₀ : G.edgeSet → Fin 10) (e : Sym2 V) : Finset (Fin 10) :=
  univ \ forb G D c₀ e

lemma card_avail (D : Set (Sym2 V)) (c₀ : G.edgeSet → Fin 10) (e : Sym2 V) :
    10 - (forb G D c₀ e).card ≤ (avail G D c₀ e).card := by
  have := le_card_sdiff (forb G D c₀ e) (univ : Finset (Fin 10))
  rwa [card_fin] at this

/-- The extension step used throughout HHT: a strong colouring `c₀` of the edges outside `D`
together with a choice `ψ` on the edges in `D` which uses available colours and separates
neighbouring uncoloured edges gives a strong 10-colouring of `G`. -/
theorem extend (D : Set (Sym2 V)) (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ D → f.1 ∉ D → Conf G e.1 f.1 → c₀ e ≠ c₀ f)
    (ψ : G.edgeSet → Fin 10)
    (hψ₁ : ∀ e : G.edgeSet, e.1 ∈ D → ψ e ∈ avail G D c₀ e.1)
    (hψ₂ : ∀ e f : G.edgeSet, e.1 ∈ D → f.1 ∈ D → Conf G e.1 f.1 → ψ e ≠ ψ f) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  refine ⟨fun e => if e.1 ∈ D then ψ e else c₀ e, ?_⟩
  rw [isStrongEdgeColoring_iff]
  intro e f hef
  by_cases he : e.1 ∈ D <;> by_cases hf : f.1 ∈ D
  · rw [if_pos he, if_pos hf]
    exact hψ₂ e f he hf hef
  · rw [if_pos he, if_neg hf]
    intro h
    have hmem : c₀ f ∈ forb G D c₀ e.1 :=
      mem_image.2 ⟨f, mem_filter.2 ⟨mem_univ _, hf, hef⟩, rfl⟩
    have h2 := hψ₁ e he
    rw [avail, mem_sdiff] at h2
    exact h2.2 (h.symm ▸ hmem)
  · rw [if_neg he, if_pos hf]
    intro h
    have hmem : c₀ e ∈ forb G D c₀ f.1 :=
      mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, he, hef.symm⟩, rfl⟩
    have h2 := hψ₁ f hf
    rw [avail, mem_sdiff] at h2
    exact h2.2 (h ▸ hmem)
  · rw [if_neg he, if_neg hf]
    exact h₀ e f he hf hef

/-- A strong colouring of `G - H` transported to the edges of `G` outside `D = E(H)`; it is
strong for the `G`-conflicts among those edges provided no edge of `D` joins two edges outside
`D`. -/
theorem transport (D : Set (Sym2 V))
    (hD : ∀ e f : Sym2 V, e ∈ G.edgeSet → f ∈ G.edgeSet → e ∉ D → f ∉ D →
      ∀ x ∈ e, ∀ y ∈ f, s(x, y) ∉ D)
    (c' : (G.deleteEdges D).edgeSet → Fin 10) (hc' : (G.deleteEdges D).IsStrongEdgeColoring c') :
    ∃ c₀ : G.edgeSet → Fin 10,
      ∀ e f : G.edgeSet, e.1 ∉ D → f.1 ∉ D → Conf G e.1 f.1 → c₀ e ≠ c₀ f := by
  refine ⟨fun e => if h : e.1 ∈ (G.deleteEdges D).edgeSet then c' ⟨e.1, h⟩ else 0, ?_⟩
  intro e f he hf hef
  have he' : e.1 ∈ (G.deleteEdges D).edgeSet := mem_edgeSet_deleteEdges.2 ⟨e.2, he⟩
  have hf' : f.1 ∈ (G.deleteEdges D).edgeSet := mem_edgeSet_deleteEdges.2 ⟨f.2, hf⟩
  simp only [dif_pos he', dif_pos hf']
  exact (isStrongEdgeColoring_iff c').1 hc' ⟨e.1, he'⟩ ⟨f.1, hf'⟩
    ((conf_deleteEdges (hD e.1 f.1 e.2 f.2 he hf)).2 hef)

/-- Hall's theorem in the form HHT use (p. 153): if every uncoloured edge has at least `|F|`
available colours, the family has a system of distinct representatives. -/
theorem exists_sdr (F : Finset G.edgeSet) (t : G.edgeSet → Finset (Fin 10))
    (h : ∀ e ∈ F, F.card ≤ (t e).card) :
    ∃ ψ : G.edgeSet → Fin 10, (∀ e ∈ F, ψ e ∈ t e) ∧
      ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ψ e ≠ ψ f := by
  have key : ∀ s : Finset F, s.card ≤ (s.biUnion fun x => t x.1).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · calc s.card ≤ Fintype.card F := card_le_univ s
        _ = F.card := Fintype.card_coe F
        _ ≤ (t x.1).card := h x.1 x.2
        _ ≤ (s.biUnion fun x => t x.1).card :=
            card_le_card (subset_biUnion_of_mem (fun x : F => t x.1) hx)
  obtain ⟨f, hinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : F => t x.1)).1 key
  refine ⟨fun e => if h : e ∈ F then f ⟨e, h⟩ else 0, ?_, ?_⟩
  · intro e he
    simp only [dif_pos he]
    exact hf ⟨e, he⟩
  · intro e he e' he' hne heq
    simp only [dif_pos he, dif_pos he'] at heq
    exact hne (congrArg Subtype.val (hinj heq))

/- ### HHT Lemma 1: a vertex of degree 1 or 2 -/

/-- The edges at `v`: the edge set of the star deleted in HHT Lemma 1. -/
def starD (v : V) : Set (Sym2 V) := {e | v ∈ e}

lemma starD_join (v : V) : ∀ e f : Sym2 V, e ∈ G.edgeSet → f ∈ G.edgeSet →
    e ∉ starD v → f ∉ starD v → ∀ x ∈ e, ∀ y ∈ f, s(x, y) ∉ starD v := by
  intro e f _ _ he hf x hx y hy hxy
  rcases Sym2.mem_iff.1 (show v ∈ s(x, y) from hxy) with rfl | rfl
  · exact he hx
  · exact hf hy

/-- Counting the coloured neighbours of the edge `vw`, where every edge at `v` is deleted
(HHT Lemma 1: "each `e ∈ F` has at most 8 neighbours in `G - v`"). The neighbours of `vw` not
containing `v` are: the other edges at `w`; the edges at the other neighbours `x ≠ w` of `v`,
other than `vx`; and the edges at the neighbours `y ≠ v` of `w`, other than `wy`. -/
theorem card_forb_le (D : Set (Sym2 V)) (c₀ : G.edgeSet → Fin 10)
    {v w : V} (hvw : G.Adj v w) (hvD : ∀ f : Sym2 V, v ∈ f → f ∈ D)
    (hdeg : ∀ x, G.degree x ≤ 3) :
    (forb G D c₀ s(v, w)).card ≤ 3 * (G.degree w - 1) + 2 * (G.degree v - 1) := by
  let T : Finset (Sym2 V) :=
    (G.incidenceFinset w).erase s(v, w) ∪
    (((G.neighborFinset v).erase w).biUnion fun x => (G.incidenceFinset x).erase s(v, x)) ∪
    (((G.neighborFinset w).erase v).biUnion fun y => (G.incidenceFinset y).erase s(w, y))
  have hinc : ∀ (f : Sym2 V) (y : V), f ∈ G.edgeSet → y ∈ f → f ∈ G.incidenceFinset y :=
    fun f y hf hy => mem_incidenceFinset.2 ⟨hf, hy⟩
  have hmaps : ∀ f ∈ univ.filter (fun f : G.edgeSet => f.1 ∉ D ∧ Conf G s(v, w) f.1),
      f.1 ∈ T := by
    rintro ⟨f, hf⟩ hmem
    rw [mem_filter] at hmem
    obtain ⟨-, hfD, hne, hnot⟩ := hmem
    have hvf : v ∉ f := fun h => hfD (hvD f h)
    simp only [T, mem_union, mem_erase, mem_biUnion, mem_neighborFinset]
    by_cases hwf : w ∈ f
    · exact Or.inl (Or.inl ⟨hne.symm, hinc f w hf hwf⟩)
    unfold StronglyIndependent at hnot
    push_neg at hnot
    obtain ⟨a, ha, b, hb, hab⟩ := hnot
    rcases Sym2.mem_iff.1 ha with rfl | rfl
    · have hbv : b ≠ a := fun h => hvf (h ▸ hb)
      have hadj : G.Adj a b := hab (Ne.symm hbv)
      have hbw : b ≠ w := fun h => hwf (h ▸ hb)
      refine Or.inl (Or.inr ⟨b, ⟨hbw, hadj⟩, ?_, hinc f b hf hb⟩)
      intro h
      exact hvf (h ▸ Sym2.mem_mk_left a b)
    · have hbw : b ≠ a := fun h => hwf (h ▸ hb)
      have hadj : G.Adj a b := hab (Ne.symm hbw)
      have hbv : b ≠ v := fun h => hvf (h ▸ hb)
      refine Or.inr ⟨b, ⟨hbv, hadj⟩, ?_, hinc f b hf hb⟩
      intro h
      exact hwf (h ▸ Sym2.mem_mk_left a b)
  have h1 : (univ.filter (fun f : G.edgeSet => f.1 ∉ D ∧ Conf G s(v, w) f.1)).card ≤
      T.card :=
    card_le_card_of_injOn (fun f : G.edgeSet => f.1) hmaps Subtype.val_injective.injOn
  have hA : ((G.incidenceFinset w).erase s(v, w)).card = G.degree w - 1 := by
    rw [card_erase_of_mem (mem_incidenceFinset.2 ⟨G.mem_edgeSet.2 hvw, Sym2.mem_mk_right v w⟩),
      card_incidenceFinset_eq_degree]
  have hB : (((G.neighborFinset v).erase w).biUnion
      fun x => (G.incidenceFinset x).erase s(v, x)).card ≤ (G.degree v - 1) * 2 := by
    refine card_biUnion_le.trans ?_
    have h := sum_le_card_nsmul ((G.neighborFinset v).erase w)
      (fun x => ((G.incidenceFinset x).erase s(v, x)).card) 2 ?_
    · rwa [card_erase_of_mem ((G.mem_neighborFinset v w).2 hvw), card_neighborFinset_eq_degree,
        smul_eq_mul] at h
    · intro x hx
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).1 (mem_of_mem_erase hx)
      rw [card_erase_of_mem (mem_incidenceFinset.2 ⟨G.mem_edgeSet.2 hvx, Sym2.mem_mk_right v x⟩),
        card_incidenceFinset_eq_degree]
      have := hdeg x
      omega
  have hC : (((G.neighborFinset w).erase v).biUnion
      fun y => (G.incidenceFinset y).erase s(w, y)).card ≤ (G.degree w - 1) * 2 := by
    refine card_biUnion_le.trans ?_
    have h := sum_le_card_nsmul ((G.neighborFinset w).erase v)
      (fun y => ((G.incidenceFinset y).erase s(w, y)).card) 2 ?_
    · rwa [card_erase_of_mem ((G.mem_neighborFinset w v).2 hvw.symm),
        card_neighborFinset_eq_degree, smul_eq_mul] at h
    · intro y hy
      have hwy : G.Adj w y := (G.mem_neighborFinset w y).1 (mem_of_mem_erase hy)
      rw [card_erase_of_mem (mem_incidenceFinset.2 ⟨G.mem_edgeSet.2 hwy, Sym2.mem_mk_right w y⟩),
        card_incidenceFinset_eq_degree]
      have := hdeg y
      omega
  have hT : T.card ≤ (G.degree w - 1) + (G.degree v - 1) * 2 + (G.degree w - 1) * 2 :=
    (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add hA.le hB)) hC)
  calc (forb G D c₀ s(v, w)).card ≤ _ := card_image_le
    _ ≤ T.card := h1
    _ ≤ _ := hT
    _ ≤ 3 * (G.degree w - 1) + 2 * (G.degree v - 1) := by omega

/-- HHT Lemma 1. If `v` has degree at most 2 and `G - v` has a strong 10-colouring, so has `G`:
each edge at `v` has at most 8 coloured neighbours, so at least 2 available colours, and there
are at most 2 such edges, so an SDR exists. -/
theorem step_lowdeg (hdeg : ∀ x, G.degree x ≤ 3) {v : V}
    (hv2 : G.degree v ≤ 2)
    (c' : (G.deleteEdges (starD v)).edgeSet → Fin 10)
    (hc' : (G.deleteEdges (starD v)).IsStrongEdgeColoring c') :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  obtain ⟨c₀, h₀⟩ := transport G (starD v) (starD_join G v) c' hc'
  -- the uncoloured edges: those at `v`
  let F : Finset G.edgeSet := univ.filter fun e => e.1 ∈ starD v
  have hmemF : ∀ e ∈ F, v ∈ e.1 := fun e he => (mem_filter.1 he).2
  have hFcard : F.card ≤ 2 := by
    have hmaps : ∀ e ∈ F, e.1 ∈ G.incidenceFinset v :=
      fun e he => mem_incidenceFinset.2 ⟨e.2, hmemF e he⟩
    have := card_le_card_of_injOn (fun e : G.edgeSet => e.1) hmaps Subtype.val_injective.injOn
    rw [card_incidenceFinset_eq_degree] at this
    omega
  have havail : ∀ e ∈ F, 2 ≤ (avail G (starD v) c₀ e.1).card := by
    intro e he
    have hv : v ∈ e.1 := hmemF e he
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hv
    have hvw : G.Adj v w := G.mem_edgeSet.1 (hw ▸ e.2)
    have hforb := card_forb_le G (starD v) c₀ hvw (fun f hf => hf) hdeg
    have hdw := hdeg w
    have h2 := card_avail G (starD v) c₀ s(v, w)
    have heq : avail G (starD v) c₀ e.1 = avail G (starD v) c₀ s(v, w) := congrArg _ hw
    rw [heq]
    omega
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_sdr G F (fun e => avail G (starD v) c₀ e.1)
    (fun e he => hFcard.trans (havail e he))
  refine extend G (starD v) c₀ h₀ ψ (fun e he => hψ1 e (mem_filter.2 ⟨mem_univ _, he⟩)) ?_
  intro e f he hf hef
  exact hψ2 e (mem_filter.2 ⟨mem_univ _, he⟩) f (mem_filter.2 ⟨mem_univ _, hf⟩)
    (fun h => hef.1 (congrArg Subtype.val h))

/- ### HHT, central part: the cubic case -/

/-- Hall's theorem in its general form (HHT p. 153): under Hall's condition on the family
`t` restricted to `F`, there is a system of distinct representatives. -/
theorem exists_sdr_hall (F : Finset G.edgeSet) (t : G.edgeSet → Finset (Fin 10))
    (h : ∀ s ⊆ F, s.card ≤ (s.biUnion t).card) :
    ∃ ψ : G.edgeSet → Fin 10, (∀ e ∈ F, ψ e ∈ t e) ∧
      ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ψ e ≠ ψ f := by
  have key : ∀ s : Finset F, s.card ≤ (s.biUnion fun x => t x.1).card := by
    intro s
    have h1 : s.card = (s.map (Function.Embedding.subtype _)).card := (card_map _).symm
    have h2 : (s.map (Function.Embedding.subtype _)).biUnion t = s.biUnion fun x => t x.1 := by
      ext a
      simp only [mem_biUnion, mem_map, Function.Embedding.coe_subtype, exists_exists_and_eq_and]
    rw [h1, ← h2]
    refine h _ fun x hx => ?_
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.2
  obtain ⟨f, hinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : F => t x.1)).1 key
  refine ⟨fun e => if h : e ∈ F then f ⟨e, h⟩ else 0, ?_, ?_⟩
  · intro e he
    simp only [dif_pos he]
    exact hf ⟨e, he⟩
  · intro e he e' he' hne heq
    simp only [dif_pos he, dif_pos he'] at heq
    exact hne (congrArg Subtype.val (hinj heq))

/-- The edges at `x` outside `D` (the edges of HHT's `G - H` at `x`). -/
noncomputable def ndinc (D : Set (Sym2 V)) (x : V) : Finset (Sym2 V) :=
  (G.incidenceFinset x).filter fun e => e ∉ D

lemma ndinc_eq_empty (D : Set (Sym2 V)) {x : V}
    (hx : ∀ f : Sym2 V, f ∈ G.edgeSet → x ∈ f → f ∈ D) : ndinc G D x = ∅ := by
  ext e
  simp only [ndinc, mem_filter, mem_incidenceFinset, notMem_empty, iff_false, not_and, not_not]
  intro he
  exact hx e he.1 he.2

lemma card_ndinc_le (D : Set (Sym2 V)) (x : V) : (ndinc G D x).card ≤ G.degree x :=
  (card_filter_le _ _).trans (le_of_eq (G.card_incidenceFinset_eq_degree x))

/-- At a neighbour `y` of `x`, the `D`-free edges other than `xy` number at most 2. -/
lemma card_ndinc_erase_le (D : Set (Sym2 V)) {x y : V} (hxy : G.Adj x y)
    (hdeg : ∀ z, G.degree z ≤ 3) : ((ndinc G D y).erase s(x, y)).card ≤ 2 := by
  calc ((ndinc G D y).erase s(x, y)).card ≤ ((G.incidenceFinset y).erase s(x, y)).card :=
        card_le_card (erase_subset_erase _ (filter_subset _ _))
    _ = G.degree y - 1 := by
        rw [card_erase_of_mem (mem_incidenceFinset.2 ⟨G.mem_edgeSet.2 hxy, Sym2.mem_mk_right x y⟩),
          card_incidenceFinset_eq_degree]
    _ ≤ 2 := by have := hdeg y; omega

/-- Counting the coloured neighbours of `vw` when every edge at `v` is in `D`, by the vertex
they are incident to (HHT p. 155: "`eᵢ` has at most 4 neighbours in `G - H`, the edges incident
with `uᵢ₋₁` and `uᵢ`"; "`fᵢ` has at most 6"). The coloured neighbours of `vw` are: the other
`D`-free edges at `w`; the `D`-free edges at the other neighbours `x` of `v` other than `vx`;
the `D`-free edges at the other neighbours `y` of `w` other than `wy`. -/
theorem card_forb_le' (D : Set (Sym2 V)) (c₀ : G.edgeSet → Fin 10) {v w : V}
    (hvw : G.Adj v w) (hvD : ∀ f : Sym2 V, f ∈ G.edgeSet → v ∈ f → f ∈ D) :
    (forb G D c₀ s(v, w)).card ≤ ((ndinc G D w).erase s(v, w)).card +
      ∑ x ∈ (G.neighborFinset v).erase w, ((ndinc G D x).erase s(v, x)).card +
      ∑ y ∈ (G.neighborFinset w).erase v, ((ndinc G D y).erase s(w, y)).card := by
  let T : Finset (Sym2 V) :=
    (ndinc G D w).erase s(v, w) ∪
    (((G.neighborFinset v).erase w).biUnion fun x => (ndinc G D x).erase s(v, x)) ∪
    (((G.neighborFinset w).erase v).biUnion fun y => (ndinc G D y).erase s(w, y))
  have hinc : ∀ (f : Sym2 V) (y : V), f ∈ G.edgeSet → f ∉ D → y ∈ f → f ∈ ndinc G D y :=
    fun f y hf hfD hy => mem_filter.2 ⟨mem_incidenceFinset.2 ⟨hf, hy⟩, hfD⟩
  have hmaps : ∀ f ∈ univ.filter (fun f : G.edgeSet => f.1 ∉ D ∧ Conf G s(v, w) f.1),
      f.1 ∈ T := by
    rintro ⟨f, hf⟩ hmem
    rw [mem_filter] at hmem
    obtain ⟨-, hfD, hne, hnot⟩ := hmem
    have hvf : v ∉ f := fun h => hfD (hvD f hf h)
    simp only [T, mem_union, mem_erase, mem_biUnion, mem_neighborFinset]
    by_cases hwf : w ∈ f
    · exact Or.inl (Or.inl ⟨hne.symm, hinc f w hf hfD hwf⟩)
    unfold StronglyIndependent at hnot
    push_neg at hnot
    obtain ⟨a, ha, b, hb, hab⟩ := hnot
    rcases Sym2.mem_iff.1 ha with rfl | rfl
    · have hbv : b ≠ a := fun h => hvf (h ▸ hb)
      have hadj : G.Adj a b := hab (Ne.symm hbv)
      have hbw : b ≠ w := fun h => hwf (h ▸ hb)
      refine Or.inl (Or.inr ⟨b, ⟨hbw, hadj⟩, ?_, hinc f b hf hfD hb⟩)
      intro h
      exact hvf (h ▸ Sym2.mem_mk_left a b)
    · have hbw : b ≠ a := fun h => hwf (h ▸ hb)
      have hadj : G.Adj a b := hab (Ne.symm hbw)
      have hbv : b ≠ v := fun h => hvf (h ▸ hb)
      refine Or.inr ⟨b, ⟨hbv, hadj⟩, ?_, hinc f b hf hfD hb⟩
      intro h
      exact hwf (h ▸ Sym2.mem_mk_left a b)
  have h1 : (univ.filter (fun f : G.edgeSet => f.1 ∉ D ∧ Conf G s(v, w) f.1)).card ≤
      T.card :=
    card_le_card_of_injOn (fun f : G.edgeSet => f.1) hmaps Subtype.val_injective.injOn
  calc (forb G D c₀ s(v, w)).card ≤ _ := card_image_le
    _ ≤ T.card := h1
    _ ≤ _ := (card_union_le _ _).trans (add_le_add
        ((card_union_le _ _).trans (add_le_add le_rfl card_biUnion_le)) card_biUnion_le)

/-- A colouring of `G - H` (`H` with edge set `D`) from the induction hypothesis, transported
to the edges of `G` outside `D`. -/
theorem exists_c₀ (D : Set (Sym2 V))
    (hD : ∀ e f : Sym2 V, e ∈ G.edgeSet → f ∈ G.edgeSet → e ∉ D → f ∉ D →
      ∀ x ∈ e, ∀ y ∈ f, s(x, y) ∉ D)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (heD : e ∈ D) (hdeg : ∀ x, G.degree x ≤ 3)
    (ih : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard →
      (∀ x, G'.degree x ≤ 3) → ∃ c : G'.edgeSet → Fin 10, G'.IsStrongEdgeColoring c) :
    ∃ c₀ : G.edgeSet → Fin 10,
      ∀ e f : G.edgeSet, e.1 ∉ D → f.1 ∉ D → Conf G e.1 f.1 → c₀ e ≠ c₀ f := by
  obtain ⟨c', hc'⟩ := ih (G.deleteEdges D) (ncard_deleteEdges_lt he heD)
    (fun x => by convert (degree_deleteEdges_le G D x).trans (hdeg x))
  exact transport G D hD c' hc'

/-- HHT's `H = (C ∪ U, F)` (p. 155): a shortest cycle `C = v₀ v₁ … v_{n-1}` (indices in
`ZMod n`) in a graph whose vertices have degree 0 or 3, with `uᵢ` the third neighbour of `vᵢ`.
The field `nb` says the neighbours of `vᵢ` are exactly `vᵢ₋₁, vᵢ₊₁, uᵢ`; `shortest` says `C`
is a cycle of minimum length (girth `n`). -/
structure CycleSetup (n : ℕ) where
  three_le : 3 ≤ n
  v : ZMod n → V
  u : ZMod n → V
  v_inj : Function.Injective v
  nb : ∀ i, G.neighborFinset (v i) = {v (i - 1), v (i + 1), u i}
  u_ne_v : ∀ i j, u i ≠ v j
  shortest : ∀ (a : V) (w : G.Walk a a), w.IsCycle → n ≤ w.length

/-- The edge set `F` of `H`: the cycle edges `eᵢ = vᵢvᵢ₊₁` and the pendant edges `fᵢ = vᵢuᵢ`. -/
def cycF {n : ℕ} (S : CycleSetup G n) : Set (Sym2 V) :=
  Set.range (fun i => s(S.v i, S.v (i + 1))) ∪ Set.range (fun i => s(S.v i, S.u i))

namespace CycleSetup

variable {G} {n : ℕ} (S : CycleSetup G n)

lemma adj_vv (i : ZMod n) : G.Adj (S.v i) (S.v (i + 1)) := by
  have : S.v (i + 1) ∈ G.neighborFinset (S.v i) := by
    rw [S.nb]
    simp
  exact (G.mem_neighborFinset _ _).1 this

lemma adj_vu (i : ZMod n) : G.Adj (S.v i) (S.u i) := by
  have : S.u i ∈ G.neighborFinset (S.v i) := by
    rw [S.nb]
    simp
  exact (G.mem_neighborFinset _ _).1 this

lemma e_mem_cycF (i : ZMod n) : s(S.v i, S.v (i + 1)) ∈ cycF G S :=
  Set.mem_union_left _ ⟨i, rfl⟩

lemma f_mem_cycF (i : ZMod n) : s(S.v i, S.u i) ∈ cycF G S :=
  Set.mem_union_right _ ⟨i, rfl⟩

/-- Every edge at a cycle vertex lies in `F`. -/
lemma star_subset_cycF (i : ZMod n) : ∀ e : Sym2 V, e ∈ G.edgeSet → S.v i ∈ e → e ∈ cycF G S := by
  intro e he hi
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hi
  have hz : z ∈ G.neighborFinset (S.v i) := (G.mem_neighborFinset _ _).2 (G.mem_edgeSet.1 he)
  rw [S.nb] at hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · refine Set.mem_union_left _ ⟨i - 1, ?_⟩
    beta_reduce
    rw [sub_add_cancel]
    exact Sym2.eq_swap
  · exact S.e_mem_cycF i
  · exact S.f_mem_cycF i

/-- No edge of `F` joins two edges outside `F` (every edge of `F` contains a cycle vertex, and
every edge at a cycle vertex is in `F`). -/
lemma join : ∀ e f : Sym2 V, e ∈ G.edgeSet → f ∈ G.edgeSet → e ∉ cycF G S → f ∉ cycF G S →
    ∀ x ∈ e, ∀ y ∈ f, s(x, y) ∉ cycF G S := by
  intro e f he hf heF hfF x hx y hy hxy
  have key : (∃ i, x = S.v i) ∨ (∃ i, y = S.v i) := by
    rcases hxy with ⟨i, hi⟩ | ⟨i, hi⟩
    · rcases Sym2.eq_iff.1 hi with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl ⟨i, h1.symm⟩
      · exact Or.inr ⟨i, h1.symm⟩
    · rcases Sym2.eq_iff.1 hi with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl ⟨i, h1.symm⟩
      · exact Or.inr ⟨i, h1.symm⟩
  rcases key with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact heF (S.star_subset_cycF i e he hx)
  · exact hfF (S.star_subset_cycF i f hf hy)

/-- `vᵢ₋₁ ≠ vᵢ₊₁`, since `n ≥ 3`. -/
lemma v_pred_ne_succ (i : ZMod n) : S.v (i - 1) ≠ S.v (i + 1) := by
  intro h
  have h2 : (i - 1 : ZMod n) = i + 1 := S.v_inj h
  have h3 : ((2 : ℕ) : ZMod n) = 0 := by
    have : (i + 1) - (i - 1) = (2 : ZMod n) := by ring
    rw [← h2, sub_self] at this
    exact_mod_cast this.symm
  have h4 := S.three_le
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 n).1 h3)
  omega

/-- No `F`-free edge at a cycle vertex. -/
lemma ndinc_v (i : ZMod n) : ndinc G (cycF G S) (S.v i) = ∅ :=
  ndinc_eq_empty G _ (S.star_subset_cycF i)

/-- At most two `F`-free edges at `uᵢ` (its third edge `fᵢ` is in `F`). -/
lemma card_ndinc_u_le (hdeg : ∀ x, G.degree x ≤ 3) (i : ZMod n) :
    (ndinc G (cycF G S) (S.u i)).card ≤ 2 := by
  have hsub : ndinc G (cycF G S) (S.u i) ⊆
      (G.incidenceFinset (S.u i)).erase s(S.v i, S.u i) := by
    intro e he
    rw [ndinc, mem_filter] at he
    rw [mem_erase]
    exact ⟨fun h => he.2 (h ▸ S.f_mem_cycF i), he.1⟩
  refine (card_le_card hsub).trans ?_
  rw [card_erase_of_mem (mem_incidenceFinset.2
    ⟨G.mem_edgeSet.2 (S.adj_vu i), Sym2.mem_mk_right _ _⟩), card_incidenceFinset_eq_degree]
  have := hdeg (S.u i)
  omega

/-- HHT p. 155: `eᵢ` has at most 4 coloured neighbours (the `F`-free edges at `uᵢ`, `uᵢ₊₁`),
so `|S(eᵢ)| ≥ 6`. -/
lemma card_forb_e_le (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10) (i : ZMod n) :
    (forb G (cycF G S) c₀ s(S.v i, S.v (i + 1))).card ≤ 4 := by
  have h := card_forb_le' G (cycF G S) c₀ (S.adj_vv i) (S.star_subset_cycF i)
  rw [S.ndinc_v (i + 1), erase_empty, card_empty] at h
  have hs1 : ∑ x ∈ (G.neighborFinset (S.v i)).erase (S.v (i + 1)),
      ((ndinc G (cycF G S) x).erase s(S.v i, x)).card ≤ 2 := by
    refine (sum_le_sum_of_subset (t := {S.v (i - 1), S.u i}) ?_).trans ?_
    · rw [S.nb]
      intro x hx
      rw [mem_erase] at hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx.2 with h | h | h
      · exact Or.inl h
      · exact absurd h hx.1
      · exact Or.inr h
    · rw [sum_pair (S.u_ne_v i (i - 1)).symm, S.ndinc_v, erase_empty, card_empty, zero_add]
      exact card_erase_le.trans (S.card_ndinc_u_le hdeg i)
  have hs2 : ∑ y ∈ (G.neighborFinset (S.v (i + 1))).erase (S.v i),
      ((ndinc G (cycF G S) y).erase s(S.v (i + 1), y)).card ≤ 2 := by
    refine (sum_le_sum_of_subset (t := {S.v (i + 1 + 1), S.u (i + 1)}) ?_).trans ?_
    · rw [S.nb]
      intro x hx
      rw [mem_erase] at hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx.2 with h | h | h
      · exact absurd (h.trans (congrArg S.v (add_sub_cancel_right i 1))) hx.1
      · exact Or.inl h
      · exact Or.inr h
    · rw [sum_pair (S.u_ne_v (i + 1) (i + 1 + 1)).symm, S.ndinc_v, erase_empty, card_empty,
        zero_add]
      exact card_erase_le.trans (S.card_ndinc_u_le hdeg (i + 1))
  omega

/-- HHT p. 155: `fᵢ` has at most 6 coloured neighbours (two `F`-free edges at `uᵢ`, two at each
of the two other neighbours of `uᵢ`), so `|S(fᵢ)| ≥ 4`. -/
lemma card_forb_f_le (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10) (i : ZMod n) :
    (forb G (cycF G S) c₀ s(S.v i, S.u i)).card ≤ 6 := by
  have h := card_forb_le' G (cycF G S) c₀ (S.adj_vu i) (S.star_subset_cycF i)
  have h1 : ((ndinc G (cycF G S) (S.u i)).erase s(S.v i, S.u i)).card ≤ 2 :=
    card_erase_le.trans (S.card_ndinc_u_le hdeg i)
  have hs1 : ∑ x ∈ (G.neighborFinset (S.v i)).erase (S.u i),
      ((ndinc G (cycF G S) x).erase s(S.v i, x)).card = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [S.nb, mem_erase] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx.2 with rfl | rfl | rfl
    · rw [S.ndinc_v, erase_empty, card_empty]
    · rw [S.ndinc_v, erase_empty, card_empty]
    · exact absurd rfl hx.1
  have hs2 : ∑ y ∈ (G.neighborFinset (S.u i)).erase (S.v i),
      ((ndinc G (cycF G S) y).erase s(S.u i, y)).card ≤ 4 := by
    have hb := sum_le_card_nsmul ((G.neighborFinset (S.u i)).erase (S.v i))
      (fun y => ((ndinc G (cycF G S) y).erase s(S.u i, y)).card) 2
      (fun y hy => card_ndinc_erase_le G _
        ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase hy)) hdeg)
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 (S.adj_vu i).symm),
      card_neighborFinset_eq_degree, smul_eq_mul] at hb
    have := hdeg (S.u i)
    calc _ ≤ (G.degree (S.u i) - 1) * 2 := hb
      _ ≤ 4 := by omega
  omega

/-- The edges of `F` as a finset of edges of `G`. -/
noncomputable def Fc : Finset G.edgeSet := univ.filter fun e => e.1 ∈ cycF G S

lemma mem_cycF_iff {e : Sym2 V} : e ∈ cycF G S ↔
    (∃ i, s(S.v i, S.v (i + 1)) = e) ∨ ∃ i, s(S.v i, S.u i) = e := by
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Set.mem_union_left _ ⟨i, hi⟩
    · exact Set.mem_union_right _ ⟨i, hi⟩

/-- Every edge of `F` has at least 4 available colours, and a cycle edge at least 6. -/
lemma card_avail_ge (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10) (e : G.edgeSet)
    (he : e.1 ∈ cycF G S) :
    4 ≤ (avail G (cycF G S) c₀ e.1).card ∧
      ((∃ i, s(S.v i, S.v (i + 1)) = e.1) → 6 ≤ (avail G (cycF G S) c₀ e.1).card) := by
  have hav := card_avail G (cycF G S) c₀ e.1
  constructor
  · rcases S.mem_cycF_iff.1 he with ⟨i, hi⟩ | ⟨i, hi⟩
    · have := S.card_forb_e_le hdeg c₀ i
      rw [hi] at this
      omega
    · have := S.card_forb_f_le hdeg c₀ i
      rw [hi] at this
      omega
  · rintro ⟨i, hi⟩
    have := S.card_forb_e_le hdeg c₀ i
    rw [hi] at this
    omega

/-- `|F| ≤ 2n`. -/
lemma card_Fc_le [Fintype (ZMod n)] : (Fc S).card ≤ 2 * Fintype.card (ZMod n) := by
  have hmaps : ∀ e ∈ Fc S, e.1 ∈
      (univ : Finset (ZMod n)).image (fun i => s(S.v i, S.v (i + 1))) ∪
      (univ : Finset (ZMod n)).image (fun i => s(S.v i, S.u i)) := by
    intro e he
    rcases S.mem_cycF_iff.1 (mem_filter.1 he).2 with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact mem_union_left _ (mem_image.2 ⟨i, mem_univ _, hi⟩)
    · exact mem_union_right _ (mem_image.2 ⟨i, mem_univ _, hi⟩)
  refine (card_le_card_of_injOn (fun e : G.edgeSet => e.1) hmaps
    Subtype.val_injective.injOn).trans ?_
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := (univ : Finset (ZMod n))) (f := fun i => s(S.v i, S.v (i + 1)))
  have h2 := card_image_le (s := (univ : Finset (ZMod n))) (f := fun i => s(S.v i, S.u i))
  rw [card_univ] at h1 h2
  omega

/-- At most `n` pendant edges. -/
lemma card_pendant_le [Fintype (ZMod n)] :
    (univ.filter fun e : G.edgeSet => ∃ i, s(S.v i, S.u i) = e.1).card ≤ Fintype.card (ZMod n) := by
  have hmaps : ∀ e ∈ univ.filter (fun e : G.edgeSet => ∃ i, s(S.v i, S.u i) = e.1),
      e.1 ∈ (univ : Finset (ZMod n)).image (fun i => s(S.v i, S.u i)) := by
    intro e he
    obtain ⟨i, hi⟩ := (mem_filter.1 he).2
    exact mem_image.2 ⟨i, mem_univ _, hi⟩
  refine (card_le_card_of_injOn (fun e : G.edgeSet => e.1) hmaps
    Subtype.val_injective.injOn).trans ?_
  have h := card_image_le (s := (univ : Finset (ZMod n))) (f := fun i => s(S.v i, S.u i))
  rwa [card_univ] at h

/-- The common last step: an SDR for `F` extends `c₀`. -/
lemma of_sdr (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f)
    (hall : ∀ s ⊆ Fc S, s.card ≤ (s.biUnion fun e => avail G (cycF G S) c₀ e.1).card) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_sdr_hall G (Fc S) (fun e => avail G (cycF G S) c₀ e.1) hall
  refine extend G (cycF G S) c₀ h₀ ψ (fun e he => hψ1 e (mem_filter.2 ⟨mem_univ _, he⟩)) ?_
  intro e f he hf hef
  exact hψ2 e (mem_filter.2 ⟨mem_univ _, he⟩) f (mem_filter.2 ⟨mem_univ _, hf⟩)
    (fun h => hef.1 (congrArg Subtype.val h))

end CycleSetup

section CycleExistence

variable {G}

/-- A path of length at least `2` from `a` to `b` does not use the edge `ab`. -/
lemma isPath_notMem_edges_of_two_le_length {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (h2 : 2 ≤ p.length) : s(b, a) ∉ p.edges := by
  intro h
  cases p with
  | nil => simp at h2
  | cons hadj q =>
    rw [Walk.cons_isPath_iff] at hp
    simp only [Walk.edges_cons, List.mem_cons] at h
    rcases h with h | h
    · rcases Sym2.eq_iff.1 h with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact hadj.ne h1
      · subst h1
        have := Walk.nil_iff_length_eq.1 (Walk.isPath_iff_nil.1 hp.1)
        simp only [Walk.length_cons] at h2
        omega
    · exact hp.2 (q.snd_mem_support_of_mem_edges h)

/-- A shortest cycle has no chord: vertices `c.getVert i`, `c.getVert j` with `i + 2 ≤ j < |c|`
and `j - i ≤ |c| - 2` are not adjacent (the chord would close a cycle of length `j - i + 1`). -/
lemma not_adj_getVert_of_shortest {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    (hmin : ∀ (b : V) (w : G.Walk b b), w.IsCycle → c.length ≤ w.length)
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < c.length) (hd : j + 2 ≤ c.length + i) :
    ¬ G.Adj (c.getVert i) (c.getVert j) := by
  intro hadj
  have hpj : (c.take j).IsPath := hc.isPath_take hj
  have hstart : (c.take j).getVert i = c.getVert i := by
    rw [Walk.take_getVert, Nat.min_eq_right (by omega)]
  let q : G.Walk (c.getVert i) (c.getVert j) := ((c.take j).drop i).copy hstart rfl
  have hq : q.IsPath := by simpa [q] using hpj.drop i
  have hqlen : q.length = j - i := by
    simp only [q, Walk.length_copy, Walk.drop_length, Walk.take_length]
    rw [Nat.min_eq_left hj.le]
  have hcyc : (Walk.cons hadj.symm q).IsCycle :=
    (Walk.cons_isCycle_iff q hadj.symm).2
      ⟨hq, isPath_notMem_edges_of_two_le_length hq (by omega)⟩
  have := hmin _ _ hcyc
  rw [Walk.length_cons, hqlen] at this
  omega

/-- A vertex of degree `0` reaches only itself. -/
lemma eq_of_reachable_of_degree_eq_zero {x y : V} (hx : G.degree x = 0) (h : G.Reachable x y) :
    x = y := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons hadj _ => exact absurd hadj ((G.degree_eq_zero _).1 hx _)

/-- A graph whose vertices have degree `0` or `3` and which has an edge is not acyclic: on the
`m ≥ 1` non-isolated vertices it has `3m/2 > m - 1` edges, but an acyclic graph has
`|V| - #components ≤ |V| - (#isolated + 1) = m - 1` edges. -/
lemma not_isAcyclic_of_cubic (hcub : ∀ x, G.degree x = 0 ∨ G.degree x = 3)
    (hE : G.edgeSet.Nonempty) : ¬ G.IsAcyclic := by
  intro hac
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | h a b =>
  have hab : G.Adj a b := he
  have hda : G.degree a ≠ 0 := Nat.pos_iff_ne_zero.1 ((G.degree_pos_iff_exists_adj _).2 ⟨b, hab⟩)
  -- edges + components = vertices
  have h1 := hac.ncard_edgeSet_add_card_connectedComponent
  rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at h1
  -- degree sum
  have h2 := G.sum_degrees_eq_twice_card_edges
  have hI := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun x => G.degree x = 0)
  rw [Finset.card_univ] at hI
  have h3 : ∑ v, G.degree v = 3 * (univ.filter fun x => ¬ G.degree x = 0).card := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => G.degree x = 0)]
    rw [Finset.sum_eq_zero (fun x hx => (mem_filter.1 hx).2), zero_add]
    rw [Finset.sum_congr rfl (g := fun _ => 3) (fun x hx => by
      rcases hcub x with h | h
      · exact absurd h (mem_filter.1 hx).2
      · exact h)]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hm : 0 < (univ.filter fun x => ¬ G.degree x = 0).card :=
    Finset.card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ _, hda⟩⟩
  -- components: one per isolated vertex, plus the component of `a`
  have hinj : Set.InjOn G.connectedComponentMk ((univ.filter fun x => G.degree x = 0) : Set V) := by
    intro x hx y _ hxy
    exact eq_of_reachable_of_degree_eq_zero (mem_filter.1 hx).2 (ConnectedComponent.exact hxy)
  have hnot : G.connectedComponentMk a ∉
      (univ.filter fun x => G.degree x = 0).image G.connectedComponentMk := by
    intro h
    obtain ⟨x, hx, hxa⟩ := mem_image.1 h
    have := eq_of_reachable_of_degree_eq_zero (mem_filter.1 hx).2 (ConnectedComponent.exact hxa)
    exact hda (this ▸ (mem_filter.1 hx).2)
  have hC := Finset.card_le_univ
    (insert (G.connectedComponentMk a)
      ((univ.filter fun x => G.degree x = 0).image G.connectedComponentMk))
  rw [card_insert_of_notMem hnot, card_image_of_injOn hinj] at hC
  omega

end CycleExistence

/-- A graph whose vertices have degree 0 or 3 and which has an edge contains a cycle
(`not_isAcyclic_of_cubic`); a shortest one, read off a `Walk` of length `girth`, gives a
`CycleSetup`: `v` injective since the walk is a cycle, `nb` since `vᵢ` has degree 3 and
`vᵢ₋₁ ≠ vᵢ₊₁` (as `n ≥ 3`), `u_ne_v` since a chord would give a shorter cycle
(`not_adj_getVert_of_shortest`). -/
theorem exists_cycleSetup (hdeg : ∀ x, G.degree x ≤ 3)
    (hcub : ∀ x, G.degree x = 0 ∨ G.degree x = 3) (hE : G.edgeSet.Nonempty) :
    ∃ n, Nonempty (CycleSetup G n) := by
  obtain ⟨a, w, hw, hg⟩ := exists_girth_eq_length.mpr (not_isAcyclic_of_cubic hcub hE)
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hmin : ∀ (b : V) (w' : G.Walk b b), w'.IsCycle → w.length ≤ w'.length := by
    intro b w' hw'
    rw [← hg]
    exact hw'.girth_le_length
  haveI : NeZero w.length := ⟨by omega⟩
  have hwrap : ∀ k, k ≤ w.length → w.getVert (k % w.length) = w.getVert k := by
    intro k hk
    rcases Nat.lt_or_ge k w.length with hk' | hk'
    · rw [Nat.mod_eq_of_lt hk']
    · obtain rfl : k = w.length := le_antisymm hk hk'
      rw [Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]
  have hval1 : ∀ i : ZMod w.length, (i + 1).val = (i.val + 1) % w.length := by
    intro i
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < w.length)]
  let v : ZMod w.length → V := fun i => w.getVert i.val
  have hmem : ∀ k, k ≤ w.length - 1 → k ∈ {i | i ≤ w.length - 1} := fun k hk => hk
  have hv_inj : Function.Injective v := by
    intro i j hij
    apply ZMod.val_injective w.length
    exact hw.getVert_injOn' (hmem _ (by have := ZMod.val_lt i; omega))
      (hmem _ (by have := ZMod.val_lt j; omega)) hij
  have hadj : ∀ i : ZMod w.length, G.Adj (v i) (v (i + 1)) := by
    intro i
    show G.Adj (w.getVert i.val) (w.getVert (i + 1).val)
    rw [hval1, hwrap _ (by have := ZMod.val_lt i; omega)]
    exact w.adj_getVert_succ (ZMod.val_lt i)
  have hadj' : ∀ i : ZMod w.length, G.Adj (v i) (v (i - 1)) := by
    intro i
    have := (hadj (i - 1)).symm
    rwa [sub_add_cancel] at this
  have hne : ∀ i : ZMod w.length, v (i - 1) ≠ v (i + 1) := by
    intro i h
    have h2 : (i - 1 : ZMod w.length) = i + 1 := hv_inj h
    have h3' : ((2 : ℕ) : ZMod w.length) = 0 := by
      have : (i + 1) - (i - 1) = (2 : ZMod w.length) := by ring
      rw [← h2, sub_self] at this
      exact_mod_cast this.symm
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 w.length).1 h3')
    omega
  have hdeg3 : ∀ i, G.degree (v i) = 3 := by
    intro i
    rcases hcub (v i) with h | h
    · have := (G.degree_pos_iff_exists_adj _).2 ⟨_, hadj i⟩
      omega
    · exact h
  have hu : ∀ i : ZMod w.length,
      ∃ x, x ∈ G.neighborFinset (v i) ∧ x ≠ v (i - 1) ∧ x ≠ v (i + 1) := by
    intro i
    have hcard : ({v (i - 1), v (i + 1)} : Finset V).card < (G.neighborFinset (v i)).card := by
      rw [card_neighborFinset_eq_degree, hdeg3, card_pair_eq_two_iff.2 (hne i)]
      norm_num
    obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [mem_insert, mem_singleton, not_or] at hx'
    exact ⟨x, hx, hx'.1, hx'.2⟩
  choose u hu_mem hu1 hu2 using hu
  have hnb : ∀ i, G.neighborFinset (v i) = {v (i - 1), v (i + 1), u i} := by
    intro i
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (mem_neighborFinset ..).2 (hadj' i)
      · exact (mem_neighborFinset ..).2 (hadj i)
      · exact hu_mem i
    · rw [card_neighborFinset_eq_degree, hdeg3, card_insert_of_notMem,
        card_pair_eq_two_iff.2 (hu2 i).symm]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne i, (hu1 i).symm⟩
  have hu_ne_v : ∀ i j, u i ≠ v j := by
    intro i j h
    have hadjij : G.Adj (v i) (v j) := by
      rw [← h]
      exact (mem_neighborFinset ..).1 (hu_mem i)
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    have hji : j ≠ i := by
      rintro rfl
      exact hadjij.ne rfl
    have hj1 : j ≠ i + 1 := fun h' => hu2 i (h.trans (congrArg v h'))
    have hj2 : j ≠ i - 1 := fun h' => hu1 i (h.trans (congrArg v h'))
    have e0 : i.val ≠ j.val := fun h' => hji (ZMod.val_injective _ h'.symm)
    have e1 : j.val ≠ (i.val + 1) % w.length :=
      fun h' => hj1 (ZMod.val_injective _ (h'.trans (hval1 i).symm))
    have e2 : i.val ≠ (j.val + 1) % w.length := by
      intro h'
      apply hj2
      rw [ZMod.val_injective _ (h'.trans (hval1 j).symm), add_sub_cancel_right]
    rcases Nat.lt_or_gt_of_ne e0 with hlt | hgt
    · rw [Nat.mod_eq_of_lt (by omega)] at e1
      refine not_adj_getVert_of_shortest hw hmin (i := i.val) (j := j.val) (by omega) hj ?_ hadjij
      rcases Nat.lt_or_ge (j.val + 1) w.length with h' | h'
      · omega
      · rw [show j.val + 1 = w.length by omega, Nat.mod_self] at e2
        omega
    · rw [Nat.mod_eq_of_lt (by omega)] at e2
      refine not_adj_getVert_of_shortest hw hmin (i := j.val) (j := i.val) (by omega) hi ?_
        hadjij.symm
      rcases Nat.lt_or_ge (i.val + 1) w.length with h' | h'
      · omega
      · rw [show i.val + 1 = w.length by omega, Nat.mod_self] at e1
        omega
  exact ⟨w.length, ⟨⟨h3, v, u, hv_inj, hnb, hu_ne_v, hmin⟩⟩⟩

/-- HHT Case 1, `n = 3` (p. 155): `|S(eᵢ)| ≥ 6` and `|S(fᵢ)| ≥ 4`, so the six sets have an
SDR: a subfamily containing some `S(eᵢ)` has union of size ≥ 6 ≥ |F|, and one made of
`S(fᵢ)`'s alone has at most 3 members, each of size ≥ 4. -/
theorem case_three (hdeg : ∀ x, G.degree x ≤ 3) (hcub : ∀ x, G.degree x = 0 ∨ G.degree x = 3)
    (S : CycleSetup G 3) (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  have hFc := S.card_Fc_le
  have hFf := S.card_pendant_le
  rw [ZMod.card] at hFc hFf
  refine S.of_sdr c₀ h₀ ?_
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  by_cases hex : ∃ x ∈ s, ∃ i, s(S.v i, S.v (i + 1)) = x.1
  · obtain ⟨x, hx, hxe⟩ := hex
    have hxD := (mem_filter.1 (hs hx)).2
    calc s.card ≤ (CycleSetup.Fc S).card := card_le_card hs
      _ ≤ 6 := hFc
      _ ≤ (avail G (cycF G S) c₀ x.1).card := (S.card_avail_ge hdeg c₀ x hxD).2 hxe
      _ ≤ _ := card_le_card (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1) hx)
  · push_neg at hex
    have hsub : s ⊆ univ.filter fun e : G.edgeSet => ∃ i, s(S.v i, S.u i) = e.1 := by
      intro y hy
      rcases S.mem_cycF_iff.1 (mem_filter.1 (hs hy)).2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact absurd hi (hex y hy i)
      · exact mem_filter.2 ⟨mem_univ _, i, hi⟩
    calc s.card ≤ _ := card_le_card hsub
      _ ≤ 3 := hFf
      _ ≤ 4 := by norm_num
      _ ≤ (avail G (cycF G S) c₀ x.1).card := (S.card_avail_ge hdeg c₀ x (mem_filter.1 (hs hx)).2).1
      _ ≤ _ := card_le_card (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1) hx)

/- ### HHT Case 2, `n = 4`: auxiliary lemmas -/

/-- Hall's condition from size bounds: every set has size `≥ k` with at most `k` members
outside `big`, every member of `big` has size `≥ m`, and subfamilies larger than `m` are
checked separately. -/
theorem hall_aux (F : Finset G.edgeSet) (t : G.edgeSet → Finset (Fin 10))
    (big : Finset G.edgeSet) (k m : ℕ)
    (hk : ∀ e ∈ F, k ≤ (t e).card) (hsmall : (F \ big).card ≤ k)
    (hm : ∀ e ∈ big, m ≤ (t e).card)
    (htop : ∀ s ⊆ F, m < s.card → s.card ≤ (s.biUnion t).card) :
    ∀ s ⊆ F, s.card ≤ (s.biUnion t).card := by
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  by_cases hb : ∃ y ∈ s, y ∈ big
  · obtain ⟨y, hy, hyb⟩ := hb
    by_cases hlt : m < s.card
    · exact htop s hs hlt
    push_neg at hlt
    calc s.card ≤ m := hlt
      _ ≤ (t y).card := hm y hyb
      _ ≤ _ := card_le_card (subset_biUnion_of_mem t hy)
  · push_neg at hb
    have hsub : s ⊆ F \ big := fun y hy => mem_sdiff.2 ⟨hs hy, hb y hy⟩
    calc s.card ≤ (F \ big).card := card_le_card hsub
      _ ≤ k := hsmall
      _ ≤ (t x).card := hk x (hs hx)
      _ ≤ _ := card_le_card (subset_biUnion_of_mem t hx)

/-- The colours of the `D`-free edges at the vertex `x`. -/
noncomputable def Cu (D : Set (Sym2 V)) (c₀ : G.edgeSet → Fin 10) (x : V) : Finset (Fin 10) :=
  (univ.filter fun f : G.edgeSet => f.1 ∉ D ∧ x ∈ f.1).image c₀

lemma card_Cu_le (D : Set (Sym2 V)) (c₀ : G.edgeSet → Fin 10) (x : V) :
    (Cu G D c₀ x).card ≤ (ndinc G D x).card := by
  refine card_image_le.trans ?_
  refine card_le_card_of_injOn (fun f : G.edgeSet => f.1) ?_ Subtype.val_injective.injOn
  intro f hf
  have hf' := mem_filter.1 (mem_coe.1 hf)
  exact mem_filter.2 ⟨mem_incidenceFinset.2 ⟨f.2, hf'.2.2⟩, hf'.2.1⟩

/-- `|S(a) ∪ S(b)| ≥ 10 - |forb a ∩ forb b|`. -/
lemma card_avail_union_ge (D : Set (Sym2 V)) (c₀ : G.edgeSet → Fin 10) (a b : Sym2 V) :
    10 - (forb G D c₀ a ∩ forb G D c₀ b).card ≤ (avail G D c₀ a ∪ avail G D c₀ b).card := by
  have h : avail G D c₀ a ∪ avail G D c₀ b = univ \ (forb G D c₀ a ∩ forb G D c₀ b) := by
    ext γ
    simp only [avail, mem_union, mem_sdiff, mem_univ, true_and, mem_inter]
    tauto
  rw [h]
  have := le_card_sdiff (forb G D c₀ a ∩ forb G D c₀ b) (univ : Finset (Fin 10))
  rwa [card_fin] at this

lemma card_avail_union4_ge (D : Set (Sym2 V)) (c₀ : G.edgeSet → Fin 10) (a b c d : Sym2 V) :
    10 - (forb G D c₀ a ∩ forb G D c₀ b ∩ forb G D c₀ c ∩ forb G D c₀ d).card ≤
      (avail G D c₀ a ∪ avail G D c₀ b ∪ avail G D c₀ c ∪ avail G D c₀ d).card := by
  have h : avail G D c₀ a ∪ avail G D c₀ b ∪ avail G D c₀ c ∪ avail G D c₀ d =
      univ \ (forb G D c₀ a ∩ forb G D c₀ b ∩ forb G D c₀ c ∩ forb G D c₀ d) := by
    ext γ
    simp only [avail, mem_union, mem_sdiff, mem_univ, true_and, mem_inter]
    tauto
  rw [h]
  have := le_card_sdiff (forb G D c₀ a ∩ forb G D c₀ b ∩ forb G D c₀ c ∩ forb G D c₀ d)
    (univ : Finset (Fin 10))
  rwa [card_fin] at this

namespace CycleSetup

variable {G} {n : ℕ} (S : CycleSetup G n)

/-- The cycle edge `eᵢ` as an edge of `G`. -/
def E (i : ZMod n) : G.edgeSet := ⟨s(S.v i, S.v (i + 1)), G.mem_edgeSet.2 (S.adj_vv i)⟩

/-- The pendant edge `fᵢ` as an edge of `G`. -/
def P (i : ZMod n) : G.edgeSet := ⟨s(S.v i, S.u i), G.mem_edgeSet.2 (S.adj_vu i)⟩

lemma E_val (i : ZMod n) : (S.E i).1 = s(S.v i, S.v (i + 1)) := rfl

lemma P_val (i : ZMod n) : (S.P i).1 = s(S.v i, S.u i) := rfl

lemma E_mem_Fc (i : ZMod n) : S.E i ∈ Fc S := mem_filter.2 ⟨mem_univ _, S.e_mem_cycF i⟩

lemma P_mem_Fc (i : ZMod n) : S.P i ∈ Fc S := mem_filter.2 ⟨mem_univ _, S.f_mem_cycF i⟩

lemma E_ne_P (i j : ZMod n) : S.E i ≠ S.P j := by
  intro h
  have h' := congrArg Subtype.val h
  rw [E_val, P_val] at h'
  rcases Sym2.eq_iff.1 h' with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact S.u_ne_v j (i + 1) h2.symm
  · exact S.u_ne_v j i h1.symm

lemma P_inj {i j : ZMod n} (h : S.P i = S.P j) : i = j := by
  have h' := congrArg Subtype.val h
  rw [P_val, P_val] at h'
  rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact S.v_inj h1
  · exact absurd h1.symm (S.u_ne_v j i)

lemma P_ne {i j : ZMod n} (h : i ≠ j) : S.P i ≠ S.P j := fun h' => h (S.P_inj h')

/-- Every member of `F` is some `eᵢ` or some `fᵢ`. -/
lemma mem_Fc_cases {x : G.edgeSet} (hx : x ∈ Fc S) : (∃ i, x = S.E i) ∨ ∃ i, x = S.P i := by
  rcases S.mem_cycF_iff.1 (mem_filter.1 hx).2 with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨i, Subtype.ext hi.symm⟩
  · exact Or.inr ⟨i, Subtype.ext hi.symm⟩

lemma adj_v_iff (i : ZMod n) (b : V) :
    G.Adj (S.v i) b ↔ b = S.v (i - 1) ∨ b = S.v (i + 1) ∨ b = S.u i := by
  rw [← mem_neighborFinset, S.nb]
  simp

lemma v_notMem {i : ZMod n} {f : Sym2 V} (hf : f ∈ G.edgeSet) (hfF : f ∉ cycF G S) :
    S.v i ∉ f := fun h => hfF (S.star_subset_cycF i f hf h)

/-- An `F`-free edge adjacent to `vᵢ` goes through `uᵢ`. -/
lemma eq_u_of_adj (i : ZMod n) {f : Sym2 V} (hf : f ∈ G.edgeSet) (hfF : f ∉ cycF G S)
    {b : V} (hb : b ∈ f) (hadj : G.Adj (S.v i) b) : b = S.u i := by
  rcases (S.adj_v_iff i b).1 hadj with rfl | rfl | rfl
  · exact absurd hb (S.v_notMem hf hfF)
  · exact absurd hb (S.v_notMem hf hfF)
  · rfl

lemma uu_notMem_cycF (i j : ZMod n) : s(S.u i, S.u j) ∉ cycF G S := by
  intro h
  rcases S.mem_cycF_iff.1 h with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases Sym2.eq_iff.1 hk with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact S.u_ne_v i k h1.symm
    · exact S.u_ne_v j k h1.symm
  · rcases Sym2.eq_iff.1 hk with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact S.u_ne_v i k h1.symm
    · exact S.u_ne_v j k h1.symm

/-- The coloured neighbours of `eᵢ` are `F`-free edges at `uᵢ` or `uᵢ₊₁`. -/
lemma forb_E_subset (c₀ : G.edgeSet → Fin 10) (i : ZMod n) :
    forb G (cycF G S) c₀ (S.E i).1 ⊆
      Cu G (cycF G S) c₀ (S.u i) ∪ Cu G (cycF G S) c₀ (S.u (i + 1)) := by
  intro γ hγ
  rw [forb, mem_image] at hγ
  obtain ⟨f, hf, rfl⟩ := hγ
  rw [mem_filter] at hf
  obtain ⟨-, hfF, -, hnot⟩ := hf
  unfold StronglyIndependent at hnot
  push_neg at hnot
  obtain ⟨a, ha, b, hb, hab⟩ := hnot
  have hmem : ∀ k, b = S.u k → c₀ f ∈ Cu G (cycF G S) c₀ (S.u k) := fun k hk =>
    mem_image.2 ⟨f, mem_filter.2 ⟨mem_univ _, hfF, by rw [← hk]; exact hb⟩, rfl⟩
  rw [E_val, Sym2.mem_iff] at ha
  rcases ha with rfl | rfl
  · have hne : S.v i ≠ b := fun h => S.v_notMem f.2 hfF (by rw [h]; exact hb)
    exact mem_union_left _ (hmem i (S.eq_u_of_adj i f.2 hfF hb (hab hne)))
  · have hne : S.v (i + 1) ≠ b := fun h => S.v_notMem f.2 hfF (by rw [h]; exact hb)
    exact mem_union_right _ (hmem (i + 1) (S.eq_u_of_adj (i + 1) f.2 hfF hb (hab hne)))

lemma card_Cu_u_le (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10) (i : ZMod n) :
    (Cu G (cycF G S) c₀ (S.u i)).card ≤ 2 :=
  (card_Cu_le G _ c₀ _).trans (S.card_ndinc_u_le hdeg i)

/-- The cycle edges as a finset. -/
noncomputable def Ec [Fintype (ZMod n)] : Finset G.edgeSet := (univ : Finset (ZMod n)).image S.E

lemma card_Ec_le [Fintype (ZMod n)] : (Ec S).card ≤ Fintype.card (ZMod n) := by
  rw [← card_univ]
  exact card_image_le

lemma E_mem_Ec [Fintype (ZMod n)] (i : ZMod n) : S.E i ∈ Ec S := mem_image.2 ⟨i, mem_univ _, rfl⟩

/-- The common last step with a pre-assignment `ψ₀` on `A ⊆ F` whose colours lie in `X`: an SDR
for `F \ A` avoiding `X` extends `c₀`. -/
lemma of_partial (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f)
    (A : Finset G.edgeSet) (ψ₀ : G.edgeSet → Fin 10) (X : Finset (Fin 10))
    (hA₁ : ∀ e ∈ A, ψ₀ e ∈ avail G (cycF G S) c₀ e.1)
    (hA₂ : ∀ e ∈ A, ∀ f ∈ A, Conf G e.1 f.1 → ψ₀ e ≠ ψ₀ f)
    (hX : ∀ e ∈ A, ψ₀ e ∈ X)
    (hall : ∀ s ⊆ Fc S \ A,
      s.card ≤ (s.biUnion fun e => avail G (cycF G S) c₀ e.1 \ X).card) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  obtain ⟨ψ, hψ1, hψ2⟩ :=
    exists_sdr_hall G (Fc S \ A) (fun e => avail G (cycF G S) c₀ e.1 \ X) hall
  have hmem : ∀ e : G.edgeSet, e.1 ∈ cycF G S → e ∉ A → e ∈ Fc S \ A := fun e he hA =>
    mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, he⟩, hA⟩
  refine extend G (cycF G S) c₀ h₀ (fun e => if e ∈ A then ψ₀ e else ψ e) ?_ ?_
  · intro e he
    by_cases hA : e ∈ A
    · rw [if_pos hA]
      exact hA₁ e hA
    · rw [if_neg hA]
      exact (mem_sdiff.1 (hψ1 e (hmem e he hA))).1
  · intro e f he hf hef
    by_cases hAe : e ∈ A <;> by_cases hAf : f ∈ A
    · rw [if_pos hAe, if_pos hAf]
      exact hA₂ e hAe f hAf hef
    · rw [if_pos hAe, if_neg hAf]
      intro h
      apply (mem_sdiff.1 (hψ1 f (hmem f hf hAf))).2
      rw [← h]
      exact hX e hAe
    · rw [if_neg hAe, if_pos hAf]
      intro h
      apply (mem_sdiff.1 (hψ1 e (hmem e he hAe))).2
      rw [h]
      exact hX f hAf
    · rw [if_neg hAe, if_neg hAf]
      exact hψ2 e (hmem e he hAe) f (hmem f hf hAf) (fun h => hef.1 (congrArg Subtype.val h))

/-- Two members of `s` bound the union from below. -/
lemma card_biUnion_ge_pair (c₀ : G.edgeSet → Fin 10) (X : Finset (Fin 10))
    {s : Finset G.edgeSet} {a b : G.edgeSet} (ha : a ∈ s) (hb : b ∈ s) :
    (avail G (cycF G S) c₀ a.1 ∪ avail G (cycF G S) c₀ b.1).card - X.card ≤
      (s.biUnion fun e => avail G (cycF G S) c₀ e.1 \ X).card := by
  refine (le_card_sdiff _ _).trans ?_
  rw [union_sdiff_distrib]
  exact card_le_card (union_subset
    (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1 \ X) ha)
    (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1 \ X) hb))

end CycleSetup

namespace CycleSetup

variable {G} (S : CycleSetup G 4)

/-- `fᵢ` and `fᵢ₊₂` are neighbours iff `uᵢ = uᵢ₊₂` or `uᵢuᵢ₊₂ ∈ E` (HHT p. 155). -/
lemma u_eq_or_adj (i : ZMod 4) (hN : Conf G (S.P i).1 (S.P (i + 2)).1) :
    S.u i = S.u (i + 2) ∨ G.Adj (S.u i) (S.u (i + 2)) := by
  obtain ⟨-, hnot⟩ := hN
  unfold StronglyIndependent at hnot
  push_neg at hnot
  obtain ⟨a, ha, b, hb, hab⟩ := hnot
  rw [P_val, Sym2.mem_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · have hne : S.v i ≠ S.v (i + 2) := fun h =>
      (by decide : ∀ i : ZMod 4, i ≠ i + 2) i (S.v_inj h)
    rcases (S.adj_v_iff i _).1 (hab hne) with h | h | h
    · exact absurd (S.v_inj h) ((by decide : ∀ i : ZMod 4, i + 2 ≠ i - 1) i)
    · exact absurd (S.v_inj h) ((by decide : ∀ i : ZMod 4, i + 2 ≠ i + 1) i)
    · exact absurd h.symm (S.u_ne_v i (i + 2))
  · have hne : S.v i ≠ S.u (i + 2) := fun h => S.u_ne_v (i + 2) i h.symm
    rcases (S.adj_v_iff i _).1 (hab hne) with h | h | h
    · exact absurd h (S.u_ne_v _ _)
    · exact absurd h (S.u_ne_v _ _)
    · exact Or.inl h.symm
  · have hne : S.u i ≠ S.v (i + 2) := S.u_ne_v _ _
    rcases (S.adj_v_iff (i + 2) _).1 (hab hne).symm with h | h | h
    · exact absurd h (S.u_ne_v _ _)
    · exact absurd h (S.u_ne_v _ _)
    · exact Or.inl h
  · by_cases h : S.u i = S.u (i + 2)
    · exact Or.inl h
    · exact Or.inr (hab h)

/-- When `fᵢ`, `fᵢ₊₂` are neighbours, `uᵢ` and `uᵢ₊₂` share at most one colour. -/
lemma card_Cu_inter_le_one (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f)
    (i : ZMod 4) (hN : Conf G (S.P i).1 (S.P (i + 2)).1) :
    (Cu G (cycF G S) c₀ (S.u i) ∩ Cu G (cycF G S) c₀ (S.u (i + 2))).card ≤ 1 := by
  rcases S.u_eq_or_adj i hN with heq | hadj
  · refine (card_le_card inter_subset_left).trans ((card_Cu_le G _ c₀ _).trans ?_)
    have hsub : ndinc G (cycF G S) (S.u i) ⊆
        ((G.incidenceFinset (S.u i)).erase s(S.v i, S.u i)).erase s(S.v (i + 2), S.u (i + 2)) := by
      intro e he
      rw [ndinc, mem_filter] at he
      rw [mem_erase, mem_erase]
      exact ⟨fun h => he.2 (by rw [h]; exact S.f_mem_cycF (i + 2)),
        fun h => he.2 (by rw [h]; exact S.f_mem_cycF i), he.1⟩
    refine (card_le_card hsub).trans ?_
    have hP : s(S.v (i + 2), S.u (i + 2)) ≠ s(S.v i, S.u i) := fun h =>
      (by decide : ∀ i : ZMod 4, i + 2 ≠ i) i (S.P_inj (Subtype.ext h))
    have hm2 : s(S.v (i + 2), S.u (i + 2)) ∈ (G.incidenceFinset (S.u i)).erase s(S.v i, S.u i) := by
      rw [mem_erase]
      refine ⟨hP, mem_incidenceFinset.2 ⟨G.mem_edgeSet.2 (S.adj_vu (i + 2)), ?_⟩⟩
      rw [heq]
      exact Sym2.mem_mk_right _ _
    rw [card_erase_of_mem hm2, card_erase_of_mem (mem_incidenceFinset.2
      ⟨G.mem_edgeSet.2 (S.adj_vu i), Sym2.mem_mk_right _ _⟩), card_incidenceFinset_eq_degree]
    have := hdeg (S.u i)
    omega
  · have hg : s(S.u i, S.u (i + 2)) ∈ G.edgeSet := G.mem_edgeSet.2 hadj
    have hsub : Cu G (cycF G S) c₀ (S.u i) ∩ Cu G (cycF G S) c₀ (S.u (i + 2)) ⊆
        {c₀ ⟨_, hg⟩} := by
      intro γ hγ
      rw [mem_inter, Cu, Cu, mem_image, mem_image] at hγ
      obtain ⟨⟨f1, hf1, rfl⟩, ⟨f3, hf3, h13⟩⟩ := hγ
      rw [mem_filter] at hf1 hf3
      rw [mem_singleton]
      by_contra hne
      have hf1g : f1 ≠ ⟨_, hg⟩ := fun h => hne (by rw [h])
      have hf13 : f1 ≠ f3 := by
        intro h
        subst h
        apply hf1g
        apply Subtype.ext
        exact (Sym2.mem_and_mem_iff hadj.ne).1 ⟨hf1.2.2, hf3.2.2⟩
      have hconf : Conf G f1.1 f3.1 :=
        ⟨fun h => hf13 (Subtype.ext h), fun hsi => (hsi _ hf1.2.2 _ hf3.2.2).2 hadj⟩
      exact h₀ f1 f3 hf1.2.1 hf3.2.1 hconf h13.symm
    exact (card_le_card hsub).trans (card_singleton _).le

/-- HHT (a): if `fᵢ`, `fᵢ₊₂` are neighbours then `|S(eᵢ) ∪ S(eᵢ₊₁)| ≥ 7`. -/
lemma card_forb_E_inter_le (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f)
    (i : ZMod 4) (hN : Conf G (S.P i).1 (S.P (i + 2)).1) :
    (forb G (cycF G S) c₀ (S.E i).1 ∩ forb G (cycF G S) c₀ (S.E (i + 1)).1).card ≤ 3 := by
  have h1 := S.forb_E_subset c₀ i
  have h2 := S.forb_E_subset c₀ (i + 1)
  have e2 : i + 1 + 1 = i + 2 := (by decide : ∀ i : ZMod 4, i + 1 + 1 = i + 2) i
  rw [e2] at h2
  have hsub : forb G (cycF G S) c₀ (S.E i).1 ∩ forb G (cycF G S) c₀ (S.E (i + 1)).1 ⊆
      Cu G (cycF G S) c₀ (S.u (i + 1)) ∪
        (Cu G (cycF G S) c₀ (S.u i) ∩ Cu G (cycF G S) c₀ (S.u (i + 2))) := by
    intro γ hγ
    rw [mem_inter] at hγ
    have := h1 hγ.1
    have := h2 hγ.2
    simp only [mem_union, mem_inter] at *
    tauto
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add (S.card_Cu_u_le hdeg c₀ (i + 1)) (S.card_Cu_inter_le_one hdeg c₀ h₀ i hN)))

/-- HHT (b): if both `f₀f₂` and `f₁f₃` are neighbouring pairs then `|⋃ S(eᵢ)| ≥ 8`. -/
lemma card_forb_E_inter4_le (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f)
    (hN0 : Conf G (S.P 0).1 (S.P (0 + 2)).1) (hN1 : Conf G (S.P 1).1 (S.P (1 + 2)).1) :
    (forb G (cycF G S) c₀ (S.E 0).1 ∩ forb G (cycF G S) c₀ (S.E 1).1 ∩
      forb G (cycF G S) c₀ (S.E 2).1 ∩ forb G (cycF G S) c₀ (S.E 3).1).card ≤ 2 := by
  have h0 := S.forb_E_subset c₀ 0
  have h1 := S.forb_E_subset c₀ 1
  have h2 := S.forb_E_subset c₀ 2
  have h3 := S.forb_E_subset c₀ 3
  have c0 := S.card_Cu_inter_le_one hdeg c₀ h₀ 0 hN0
  have c1 := S.card_Cu_inter_le_one hdeg c₀ h₀ 1 hN1
  have e01 : (0 : ZMod 4) + 1 = 1 := by decide
  have e11 : (1 : ZMod 4) + 1 = 2 := by decide
  have e21 : (2 : ZMod 4) + 1 = 3 := by decide
  have e31 : (3 : ZMod 4) + 1 = 0 := by decide
  have e02 : (0 : ZMod 4) + 2 = 2 := by decide
  have e12 : (1 : ZMod 4) + 2 = 3 := by decide
  rw [e01] at h0
  rw [e11] at h1
  rw [e21] at h2
  rw [e31] at h3
  rw [e02] at c0
  rw [e12] at c1
  have hsub : forb G (cycF G S) c₀ (S.E 0).1 ∩ forb G (cycF G S) c₀ (S.E 1).1 ∩
      forb G (cycF G S) c₀ (S.E 2).1 ∩ forb G (cycF G S) c₀ (S.E 3).1 ⊆
      (Cu G (cycF G S) c₀ (S.u 0) ∩ Cu G (cycF G S) c₀ (S.u 2)) ∪
        (Cu G (cycF G S) c₀ (S.u 1) ∩ Cu G (cycF G S) c₀ (S.u 3)) := by
    intro γ hγ
    simp only [mem_inter] at hγ
    rcases mem_union.1 (h0 hγ.1.1.1) with a0 | a0 <;>
    rcases mem_union.1 (h1 hγ.1.1.2) with a1 | a1 <;>
    rcases mem_union.1 (h2 hγ.1.2) with a2 | a2 <;>
    rcases mem_union.1 (h3 hγ.2) with a3 | a3 <;>
    first
      | exact mem_union_left _ (mem_inter.2 ⟨by assumption, by assumption⟩)
      | exact mem_union_right _ (mem_inter.2 ⟨by assumption, by assumption⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add c0 c1))

lemma E_inj {i j : ZMod 4} (h : S.E i = S.E j) : i = j := by
  have h' := congrArg Subtype.val h
  rw [E_val, E_val] at h'
  rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact S.v_inj h1
  · exact (by decide : ∀ i j : ZMod 4, i = j + 1 → i + 1 = j → i = j) i j (S.v_inj h1) (S.v_inj h2)

lemma E_ne {i j : ZMod 4} (h : i ≠ j) : S.E i ≠ S.E j := fun h' => h (S.E_inj h')

/-- `|F| ≥ 7` leaves at most one edge of `F` out of `s`. -/
lemma mem_or_mem_of_card {s : Finset G.edgeSet} (hs : s ⊆ Fc S) (h7 : 7 ≤ s.card)
    {a b : G.edgeSet} (ha : a ∈ Fc S) (hb : b ∈ Fc S) (hab : a ≠ b) : a ∈ s ∨ b ∈ s := by
  by_contra h
  push_neg at h
  have hsub : s ⊆ ((Fc S).erase a).erase b := fun x hx =>
    mem_erase.2 ⟨fun e => h.2 (by rw [← e]; exact hx),
      mem_erase.2 ⟨fun e => h.1 (by rw [← e]; exact hx), hs hx⟩⟩
  have := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hb⟩), card_erase_of_mem ha] at this
  have hF := S.card_Fc_le
  rw [ZMod.card] at hF
  omega

/-- With at most one edge missing, `s` contains `eⱼ, eⱼ₊₁` or `eⱼ₊₂, eⱼ₊₃`. -/
lemma pair_E_mem {s : Finset G.edgeSet} (hs : s ⊆ Fc S) (h7 : 7 ≤ s.card) (j : ZMod 4) :
    (S.E j ∈ s ∧ S.E (j + 1) ∈ s) ∨ (S.E (j + 2) ∈ s ∧ S.E (j + 2 + 1) ∈ s) := by
  by_cases h0 : S.E j ∈ s
  · by_cases h1 : S.E (j + 1) ∈ s
    · exact Or.inl ⟨h0, h1⟩
    · refine Or.inr ⟨?_, ?_⟩
      · exact (S.mem_or_mem_of_card hs h7 (S.E_mem_Fc _) (S.E_mem_Fc _)
          (S.E_ne ((by decide : ∀ j : ZMod 4, j + 1 ≠ j + 2) j))).resolve_left h1
      · exact (S.mem_or_mem_of_card hs h7 (S.E_mem_Fc _) (S.E_mem_Fc _)
          (S.E_ne ((by decide : ∀ j : ZMod 4, j + 1 ≠ j + 2 + 1) j))).resolve_left h1
  · refine Or.inr ⟨?_, ?_⟩
    · exact (S.mem_or_mem_of_card hs h7 (S.E_mem_Fc _) (S.E_mem_Fc _)
        (S.E_ne ((by decide : ∀ j : ZMod 4, j ≠ j + 2) j))).resolve_left h0
    · exact (S.mem_or_mem_of_card hs h7 (S.E_mem_Fc _) (S.E_mem_Fc _)
        (S.E_ne ((by decide : ∀ j : ZMod 4, j ≠ j + 2 + 1) j))).resolve_left h0

/-- With at most one edge missing, `s` contains `f₀, f₂` or `f₁, f₃`. -/
lemma pair_P_mem {s : Finset G.edgeSet} (hs : s ⊆ Fc S) (h7 : 7 ≤ s.card) :
    (S.P 0 ∈ s ∧ S.P (0 + 2) ∈ s) ∨ (S.P 1 ∈ s ∧ S.P (1 + 2) ∈ s) := by
  by_cases h0 : S.P 0 ∈ s
  · by_cases h1 : S.P (0 + 2) ∈ s
    · exact Or.inl ⟨h0, h1⟩
    · refine Or.inr ⟨?_, ?_⟩
      · exact (S.mem_or_mem_of_card hs h7 (S.P_mem_Fc _) (S.P_mem_Fc _)
          (S.P_ne (by decide))).resolve_left h1
      · exact (S.mem_or_mem_of_card hs h7 (S.P_mem_Fc _) (S.P_mem_Fc _)
          (S.P_ne (by decide))).resolve_left h1
  · refine Or.inr ⟨?_, ?_⟩
    · exact (S.mem_or_mem_of_card hs h7 (S.P_mem_Fc _) (S.P_mem_Fc _)
        (S.P_ne (by decide))).resolve_left h0
    · exact (S.mem_or_mem_of_card hs h7 (S.P_mem_Fc _) (S.P_mem_Fc _)
        (S.P_ne (by decide))).resolve_left h0

/-- `fᵢ`, `fᵢ₊₂` neighbours is symmetric under `i ↦ i + 2`. -/
lemma conf_P_shift (i : ZMod 4) (hN : Conf G (S.P i).1 (S.P (i + 2)).1) :
    Conf G (S.P (i + 2)).1 (S.P (i + 2 + 2)).1 := by
  rw [(by decide : ∀ i : ZMod 4, i + 2 + 2 = i) i]
  exact hN.symm

/-- `|S(fᵢ) ∪ S(fᵢ₊₂)| ≥ 8` when the two are disjoint. -/
lemma card_avail_P_union (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10) (i j : ZMod 4)
    (hdisj : ∀ α ∈ avail G (cycF G S) c₀ (S.P i).1, α ∉ avail G (cycF G S) c₀ (S.P j).1) :
    8 ≤ (avail G (cycF G S) c₀ (S.P i).1 ∪ avail G (cycF G S) c₀ (S.P j).1).card := by
  rw [card_union_of_disjoint (disjoint_left.2 hdisj)]
  have h1 := (S.card_avail_ge hdeg c₀ (S.P i) (S.f_mem_cycF i)).1
  have h2 := (S.card_avail_ge hdeg c₀ (S.P j) (S.f_mem_cycF j)).1
  omega

lemma six_le_avail_E (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10) (i : ZMod 4) :
    6 ≤ (avail G (cycF G S) c₀ (S.E i).1).card :=
  (S.card_avail_ge hdeg c₀ (S.E i) (S.e_mem_cycF i)).2 ⟨i, rfl⟩

lemma four_le_avail (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10) {e : G.edgeSet}
    (he : e ∈ Fc S) : 4 ≤ (avail G (cycF G S) c₀ e.1).card :=
  (S.card_avail_ge hdeg c₀ e (mem_filter.1 he).2).1

/-- HHT Case 2, the non-SDR branch: `f₀f₂` (indices shifted by `i`) are not neighbours and
share the colour `α`. -/
theorem case_four_A (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f)
    (i : ZMod 4) (hN : ¬ Conf G (S.P i).1 (S.P (i + 2)).1) (α : Fin 10)
    (hα : α ∈ avail G (cycF G S) c₀ (S.P i).1) (hα' : α ∈ avail G (cycF G S) c₀ (S.P (i + 2)).1) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  have hidx : ∀ j : ZMod 4, j = i ∨ j = i + 2 ∨ j = i + 1 ∨ j = i + 1 + 2 :=
    fun j => (by decide : ∀ i j : ZMod 4, j = i ∨ j = i + 2 ∨ j = i + 1 ∨ j = i + 1 + 2) i j
  have hP02 : S.P i ≠ S.P (i + 2) := S.P_ne ((by decide : ∀ i : ZMod 4, i ≠ i + 2) i)
  have hP13 : S.P (i + 1) ≠ S.P (i + 1 + 2) := S.P_ne ((by decide : ∀ i : ZMod 4, i + 1 ≠ i + 1 + 2) i)
  have hP01 : S.P i ≠ S.P (i + 1) := S.P_ne ((by decide : ∀ i : ZMod 4, i ≠ i + 1) i)
  have hP03 : S.P i ≠ S.P (i + 1 + 2) := S.P_ne ((by decide : ∀ i : ZMod 4, i ≠ i + 1 + 2) i)
  have hP21 : S.P (i + 2) ≠ S.P (i + 1) := S.P_ne ((by decide : ∀ i : ZMod 4, i + 2 ≠ i + 1) i)
  have hP23 : S.P (i + 2) ≠ S.P (i + 1 + 2) :=
    S.P_ne ((by decide : ∀ i : ZMod 4, i + 2 ≠ i + 1 + 2) i)
  by_cases hB : ¬ Conf G (S.P (i + 1)).1 (S.P (i + 1 + 2)).1 ∧ ∃ β, β ≠ α ∧
      β ∈ avail G (cycF G S) c₀ (S.P (i + 1)).1 ∧ β ∈ avail G (cycF G S) c₀ (S.P (i + 1 + 2)).1
  · -- α on `fᵢ, fᵢ₊₂`, β on `fᵢ₊₁, fᵢ₊₃`, then an SDR for the four cycle edges
    obtain ⟨hN1, β, hβα, hβ, hβ'⟩ := hB
    let A : Finset G.edgeSet := {S.P i, S.P (i + 2), S.P (i + 1), S.P (i + 1 + 2)}
    have hmemA : ∀ e, e ∈ A ↔ e = S.P i ∨ e = S.P (i + 2) ∨ e = S.P (i + 1) ∨ e = S.P (i + 1 + 2) := by
      intro e
      simp only [A, mem_insert, mem_singleton]
    refine S.of_partial c₀ h₀ A (fun e => if e = S.P i ∨ e = S.P (i + 2) then α else β) {α, β}
      ?_ ?_ ?_ ?_
    · intro e he
      rcases (hmemA e).1 he with rfl | rfl | rfl | rfl
      · rw [if_pos (Or.inl rfl)]; exact hα
      · rw [if_pos (Or.inr rfl)]; exact hα'
      · rw [if_neg (by rintro (h | h); exact hP01 h.symm; exact hP21 h.symm)]; exact hβ
      · rw [if_neg (by rintro (h | h); exact hP03 h.symm; exact hP23 h.symm)]; exact hβ'
    · intro e he f hf hef heq
      have hne : e ≠ f := fun h => hef.1 (congrArg Subtype.val h)
      by_cases he2 : e = S.P i ∨ e = S.P (i + 2) <;> by_cases hf2 : f = S.P i ∨ f = S.P (i + 2)
      · rcases he2 with rfl | rfl <;> rcases hf2 with rfl | rfl
        · exact hne rfl
        · exact hN hef
        · exact hN hef.symm
        · exact hne rfl
      · rw [if_pos he2, if_neg hf2] at heq; exact hβα heq.symm
      · rw [if_neg he2, if_pos hf2] at heq; exact hβα heq
      · have he' : e = S.P (i + 1) ∨ e = S.P (i + 1 + 2) := by
          rcases (hmemA e).1 he with h | h | h | h
          · exact absurd (Or.inl h) he2
          · exact absurd (Or.inr h) he2
          · exact Or.inl h
          · exact Or.inr h
        have hf' : f = S.P (i + 1) ∨ f = S.P (i + 1 + 2) := by
          rcases (hmemA f).1 hf with h | h | h | h
          · exact absurd (Or.inl h) hf2
          · exact absurd (Or.inr h) hf2
          · exact Or.inl h
          · exact Or.inr h
        rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl
        · exact hne rfl
        · exact hN1 hef
        · exact hN1 hef.symm
        · exact hne rfl
    · intro e he
      by_cases h : e = S.P i ∨ e = S.P (i + 2)
      · rw [if_pos h]; exact mem_insert_self _ _
      · rw [if_neg h]; exact mem_insert_of_mem (mem_singleton_self _)
    · intro s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      have hsub : Fc S \ A ⊆ Ec S := by
        intro y hy
        rw [mem_sdiff] at hy
        rcases S.mem_Fc_cases hy.1 with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact S.E_mem_Ec j
        · exfalso
          apply hy.2
          rw [hmemA]
          rcases hidx j with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      have hx' := hs hx
      have hxE : 6 ≤ (avail G (cycF G S) c₀ x.1).card := by
        obtain ⟨j, hj⟩ := mem_image.1 (hsub hx')
        rw [← hj.2]
        exact S.six_le_avail_E hdeg c₀ j
      have hX : ({α, β} : Finset (Fin 10)).card ≤ 2 := card_le_two
      have hEc := S.card_Ec_le
      rw [ZMod.card] at hEc
      calc s.card ≤ (Fc S \ A).card := card_le_card hs
        _ ≤ (Ec S).card := card_le_card hsub
        _ ≤ 4 := hEc
        _ ≤ (avail G (cycF G S) c₀ x.1).card - ({α, β} : Finset (Fin 10)).card := by omega
        _ ≤ (avail G (cycF G S) c₀ x.1 \ {α, β}).card := le_card_sdiff _ _
        _ ≤ _ := card_le_card (subset_biUnion_of_mem
            (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1 \ {α, β}) hx)
  · -- α on `fᵢ, fᵢ₊₂`, then an SDR for the other six edges avoiding α
    let A : Finset G.edgeSet := {S.P i, S.P (i + 2)}
    have hmemA : ∀ e, e ∈ A ↔ e = S.P i ∨ e = S.P (i + 2) := by
      intro e
      simp only [A, mem_insert, mem_singleton]
    have hEA : ∀ j, S.E j ∉ A := fun j h => by
      rcases (hmemA _).1 h with h | h
      · exact S.E_ne_P _ _ h
      · exact S.E_ne_P _ _ h
    have hP1A : S.P (i + 1) ∉ A := fun h => by
      rcases (hmemA _).1 h with h | h
      · exact hP01 h.symm
      · exact hP21 h.symm
    have hP3A : S.P (i + 1 + 2) ∉ A := fun h => by
      rcases (hmemA _).1 h with h | h
      · exact hP03 h.symm
      · exact hP23 h.symm
    refine S.of_partial c₀ h₀ A (fun _ => α) {α} ?_ ?_ ?_ ?_
    · intro e he
      rcases (hmemA e).1 he with rfl | rfl
      · exact hα
      · exact hα'
    · intro e he f hf hef _
      have hne : e ≠ f := fun h => hef.1 (congrArg Subtype.val h)
      rcases (hmemA e).1 he with rfl | rfl <;> rcases (hmemA f).1 hf with rfl | rfl
      · exact hne rfl
      · exact hN hef
      · exact hN hef.symm
      · exact hne rfl
    · intro e _
      exact mem_singleton_self _
    · -- Hall for `F \ {fᵢ, fᵢ₊₂}` with the colour α removed
      have hsub : Fc S \ A ⊆ Ec S ∪ {S.P (i + 1), S.P (i + 1 + 2)} := by
        intro y hy
        rw [mem_sdiff] at hy
        rcases S.mem_Fc_cases hy.1 with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact mem_union_left _ (S.E_mem_Ec j)
        · refine mem_union_right _ ?_
          rw [mem_insert, mem_singleton]
          rcases hidx j with rfl | rfl | rfl | rfl
          · exact absurd ((hmemA _).2 (Or.inl rfl)) hy.2
          · exact absurd ((hmemA _).2 (Or.inr rfl)) hy.2
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hEc := S.card_Ec_le
      rw [ZMod.card] at hEc
      have hcard : (Fc S \ A).card ≤ 6 := by
        refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
        have := card_le_two (a := S.P (i + 1)) (b := S.P (i + 1 + 2))
        omega
      refine hall_aux G (Fc S \ A) (fun e => avail G (cycF G S) c₀ e.1 \ {α}) (Ec S) 3 5
        ?_ ?_ ?_ ?_
      · intro e he
        have := S.four_le_avail hdeg c₀ (mem_sdiff.1 he).1
        have := le_card_sdiff {α} (avail G (cycF G S) c₀ e.1)
        rw [card_singleton] at this
        omega
      · refine (card_le_card ?_).trans
          ((card_le_two (a := S.P (i + 1)) (b := S.P (i + 1 + 2))).trans (by norm_num))
        intro y hy
        rw [mem_sdiff] at hy
        rcases mem_union.1 (hsub hy.1) with h | h
        · exact absurd h hy.2
        · exact h
      · intro e he
        obtain ⟨j, -, rfl⟩ := mem_image.1 he
        have := S.six_le_avail_E hdeg c₀ j
        have := le_card_sdiff {α} (avail G (cycF G S) c₀ (S.E j).1)
        rw [card_singleton] at this
        omega
      · intro s hs h5
        have hs6 : s.card ≤ 6 := (card_le_card hs).trans hcard
        have heq : s = Fc S \ A := eq_of_subset_of_card_le hs (by omega)
        have hmem : ∀ e, e.1 ∈ cycF G S → e ∉ A → e ∈ s := fun e he hA =>
          by rw [heq]; exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, he⟩, hA⟩
        by_cases hN1 : Conf G (S.P (i + 1)).1 (S.P (i + 1 + 2)).1
        · -- (a): `|S(eᵢ₊₁) ∪ S(eᵢ₊₂)| ≥ 7`
          have h7 := S.card_forb_E_inter_le hdeg c₀ h₀ (i + 1) hN1
          have hu := card_avail_union_ge G (cycF G S) c₀ (S.E (i + 1)).1 (S.E (i + 1 + 1)).1
          have hb := S.card_biUnion_ge_pair c₀ {α}
            (hmem _ (S.e_mem_cycF (i + 1)) (hEA _)) (hmem _ (S.e_mem_cycF (i + 1 + 1)) (hEA _))
          rw [card_singleton] at hb
          omega
        · -- `S(fᵢ₊₁) ∩ S(fᵢ₊₃) ⊆ {α}`
          have hd : ∀ β, β ≠ α → β ∈ avail G (cycF G S) c₀ (S.P (i + 1)).1 →
              β ∉ avail G (cycF G S) c₀ (S.P (i + 1 + 2)).1 := by
            intro β hβα hβ hβ'
            exact hB ⟨hN1, β, hβα, hβ, hβ'⟩
          have hdisj : Disjoint (avail G (cycF G S) c₀ (S.P (i + 1)).1 \ {α})
              (avail G (cycF G S) c₀ (S.P (i + 1 + 2)).1 \ {α}) := by
            rw [Finset.disjoint_left]
            intro β hβ hβ'
            rw [mem_sdiff, mem_singleton] at hβ hβ'
            exact hd β hβ.2 hβ.1 hβ'.1
          have h1 := S.four_le_avail hdeg c₀ (S.P_mem_Fc (i + 1))
          have h3 := S.four_le_avail hdeg c₀ (S.P_mem_Fc (i + 1 + 2))
          have l1 := le_card_sdiff {α} (avail G (cycF G S) c₀ (S.P (i + 1)).1)
          have l3 := le_card_sdiff {α} (avail G (cycF G S) c₀ (S.P (i + 1 + 2)).1)
          rw [card_singleton] at l1 l3
          have hsubU : avail G (cycF G S) c₀ (S.P (i + 1)).1 \ {α} ∪
              avail G (cycF G S) c₀ (S.P (i + 1 + 2)).1 \ {α} ⊆
              s.biUnion fun e => avail G (cycF G S) c₀ e.1 \ {α} :=
            union_subset
              (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1 \ {α})
                (hmem _ (S.f_mem_cycF _) hP1A))
              (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1 \ {α})
                (hmem _ (S.f_mem_cycF _) hP3A))
          have := card_le_card hsubU
          rw [card_union_of_disjoint hdisj] at this
          omega

end CycleSetup

/-- HHT Case 2, `n = 4` (pp. 155–156): `fᵢ` and `fᵢ₊₂` are neighbours iff `uᵢuᵢ₊₂ ∈ E` or
`uᵢ = uᵢ₊₂`, in which case `uᵢ, uᵢ₊₂` share at most one colour, giving (a) `|S(eᵢ) ∪ S(eᵢ₊₁)| ≥ 7`
and (b) `|⋃ S(eᵢ)| ≥ 8`. Either the family has an SDR (`hall_aux`), or some `fᵢ, fᵢ₊₂` are not
neighbours and share a colour `α` (`case_four_A`). -/
theorem case_four (hdeg : ∀ x, G.degree x ≤ 3) (hcub : ∀ x, G.degree x = 0 ∨ G.degree x = 3)
    (S : CycleSetup G 4) (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  by_cases h0 : ¬ Conf G (S.P 0).1 (S.P (0 + 2)).1 ∧ ∃ α, α ∈ avail G (cycF G S) c₀ (S.P 0).1 ∧
      α ∈ avail G (cycF G S) c₀ (S.P (0 + 2)).1
  · obtain ⟨hN, α, hα, hα'⟩ := h0
    exact S.case_four_A hdeg c₀ h₀ 0 hN α hα hα'
  by_cases h1 : ¬ Conf G (S.P 1).1 (S.P (1 + 2)).1 ∧ ∃ α, α ∈ avail G (cycF G S) c₀ (S.P 1).1 ∧
      α ∈ avail G (cycF G S) c₀ (S.P (1 + 2)).1
  · obtain ⟨hN, α, hα, hα'⟩ := h1
    exact S.case_four_A hdeg c₀ h₀ 1 hN α hα hα'
  -- the family `{S(e) : e ∈ F}` has an SDR
  push_neg at h0 h1
  refine S.of_partial c₀ h₀ ∅ (fun _ => 0) ∅ (by simp) (by simp) (by simp) ?_
  simp only [sdiff_empty]
  have hF := S.card_Fc_le
  rw [ZMod.card] at hF
  refine hall_aux G (CycleSetup.Fc S) (fun e => avail G (cycF G S) c₀ e.1) (CycleSetup.Ec S) 4 6 ?_ ?_ ?_ ?_
  · intro e he
    exact S.four_le_avail hdeg c₀ he
  · refine (card_le_card (t := (univ : Finset (ZMod 4)).image S.P) ?_).trans ?_
    · intro y hy
      rw [mem_sdiff] at hy
      rcases S.mem_Fc_cases hy.1 with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact absurd (S.E_mem_Ec j) hy.2
      · exact mem_image.2 ⟨j, mem_univ _, rfl⟩
    · exact card_image_le.trans (by rw [card_univ, ZMod.card])
  · intro e he
    obtain ⟨j, -, rfl⟩ := mem_image.1 he
    exact S.six_le_avail_E hdeg c₀ j
  · intro s hs h6
    have h7 : 7 ≤ s.card := h6
    have hs8 : s.card ≤ 8 := (card_le_card hs).trans hF
    have pairb : ∀ a b : G.edgeSet, a ∈ s → b ∈ s →
        10 - (forb G (cycF G S) c₀ a.1 ∩ forb G (cycF G S) c₀ b.1).card ≤
          (s.biUnion fun e => avail G (cycF G S) c₀ e.1).card := fun a b ha hb =>
      (card_avail_union_ge G (cycF G S) c₀ a.1 b.1).trans (card_le_card
        (union_subset (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1) ha) (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1) hb)))
    have pairP : ∀ a b : G.edgeSet, a ∈ s → b ∈ s →
        (avail G (cycF G S) c₀ a.1 ∪ avail G (cycF G S) c₀ b.1).card ≤
          (s.biUnion fun e => avail G (cycF G S) c₀ e.1).card := fun a b ha hb =>
      card_le_card (union_subset (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1) ha) (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1) hb))
    by_cases h8 : 8 ≤ s.card
    · -- `s = F`
      have heq : s = CycleSetup.Fc S := eq_of_subset_of_card_le hs (by omega)
      have hmem : ∀ e : G.edgeSet, e.1 ∈ cycF G S → e ∈ s := fun e he => by
        rw [heq]
        exact mem_filter.2 ⟨mem_univ _, he⟩
      by_cases hd0 : ∀ α ∈ avail G (cycF G S) c₀ (S.P 0).1,
          α ∉ avail G (cycF G S) c₀ (S.P (0 + 2)).1
      · have := S.card_avail_P_union hdeg c₀ 0 (0 + 2) hd0
        have := pairP _ _ (hmem (S.P 0) (S.f_mem_cycF 0)) (hmem (S.P (0 + 2)) (S.f_mem_cycF (0 + 2)))
        omega
      by_cases hd1 : ∀ α ∈ avail G (cycF G S) c₀ (S.P 1).1,
          α ∉ avail G (cycF G S) c₀ (S.P (1 + 2)).1
      · have := S.card_avail_P_union hdeg c₀ 1 (1 + 2) hd1
        have := pairP _ _ (hmem (S.P 1) (S.f_mem_cycF 1)) (hmem (S.P (1 + 2)) (S.f_mem_cycF (1 + 2)))
        omega
      push_neg at hd0 hd1
      have hN0 : Conf G (S.P 0).1 (S.P (0 + 2)).1 := by
        by_contra hN
        obtain ⟨α, hα, hα'⟩ := hd0
        exact h0 hN α hα hα'
      have hN1 : Conf G (S.P 1).1 (S.P (1 + 2)).1 := by
        by_contra hN
        obtain ⟨α, hα, hα'⟩ := hd1
        exact h1 hN α hα hα'
      have h2 := S.card_forb_E_inter4_le hdeg c₀ h₀ hN0 hN1
      have hu := card_avail_union4_ge G (cycF G S) c₀ (S.E 0).1 (S.E 1).1 (S.E 2).1 (S.E 3).1
      have hsub : avail G (cycF G S) c₀ (S.E 0).1 ∪ avail G (cycF G S) c₀ (S.E 1).1 ∪
          avail G (cycF G S) c₀ (S.E 2).1 ∪ avail G (cycF G S) c₀ (S.E 3).1 ⊆
          s.biUnion fun e => avail G (cycF G S) c₀ e.1 :=
        union_subset (union_subset (union_subset
          (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1) (hmem (S.E 0) (S.e_mem_cycF 0)))
          (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1) (hmem (S.E 1) (S.e_mem_cycF 1))))
          (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1) (hmem (S.E 2) (S.e_mem_cycF 2))))
          (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1) (hmem (S.E 3) (S.e_mem_cycF 3)))
      have := card_le_card hsub
      omega
    · -- `|s| = 7`
      by_cases hN0 : Conf G (S.P 0).1 (S.P (0 + 2)).1
      · rcases S.pair_E_mem hs h7 0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have := S.card_forb_E_inter_le hdeg c₀ h₀ 0 hN0
          have := pairb _ _ ha hb
          omega
        · have := S.card_forb_E_inter_le hdeg c₀ h₀ (0 + 2) (S.conf_P_shift 0 hN0)
          have := pairb _ _ ha hb
          omega
      by_cases hN1 : Conf G (S.P 1).1 (S.P (1 + 2)).1
      · rcases S.pair_E_mem hs h7 1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have := S.card_forb_E_inter_le hdeg c₀ h₀ 1 hN1
          have := pairb _ _ ha hb
          omega
        · have := S.card_forb_E_inter_le hdeg c₀ h₀ (1 + 2) (S.conf_P_shift 1 hN1)
          have := pairb _ _ ha hb
          omega
      have hd0 := h0 hN0
      have hd1 := h1 hN1
      rcases S.pair_P_mem hs h7 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := S.card_avail_P_union hdeg c₀ 0 (0 + 2) hd0
        have := pairP _ _ ha hb
        omega
      · have := S.card_avail_P_union hdeg c₀ 1 (1 + 2) hd1
        have := pairP _ _ ha hb
        omega

/- ### HHT Case 3, `n = 5`: auxiliary lemmas -/

/-- `|S(e)| = 10 - |forb e|`. -/
lemma card_avail_eq (D : Set (Sym2 V)) (c₀ : G.edgeSet → Fin 10) (e : Sym2 V) :
    (avail G D c₀ e).card = 10 - (forb G D c₀ e).card := by
  rw [avail, card_sdiff_of_subset (subset_univ _), card_fin]

namespace CycleSetup

variable {G} {n : ℕ} (S : CycleSetup G n)

lemma six_le_avail_E' (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10) (i : ZMod n) :
    6 ≤ (avail G (cycF G S) c₀ (S.E i).1).card :=
  (S.card_avail_ge hdeg c₀ (S.E i) (S.e_mem_cycF i)).2 ⟨i, rfl⟩

lemma four_le_avail_P' (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10) (i : ZMod n) :
    4 ≤ (avail G (cycF G S) c₀ (S.P i).1).card :=
  (S.card_avail_ge hdeg c₀ (S.P i) (S.f_mem_cycF i)).1

/-- HHT p. 156: if `uᵢuⱼ ∈ E` then `fᵢ` has at most 5 coloured neighbours (two at `uᵢ`, one
more at `uⱼ`, two at the third neighbour of `uᵢ`). -/
lemma card_forb_P_le_five (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10) (i j : ZMod n)
    (hadj : G.Adj (S.u i) (S.u j)) :
    (forb G (cycF G S) c₀ (S.P i).1).card ≤ 5 := by
  rw [P_val]
  have h := card_forb_le' G (cycF G S) c₀ (S.adj_vu i) (S.star_subset_cycF i)
  have h1 : ((ndinc G (cycF G S) (S.u i)).erase s(S.v i, S.u i)).card ≤ 2 :=
    card_erase_le.trans (S.card_ndinc_u_le hdeg i)
  have hs1 : ∑ x ∈ (G.neighborFinset (S.v i)).erase (S.u i),
      ((ndinc G (cycF G S) x).erase s(S.v i, x)).card = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [S.nb, mem_erase] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx.2 with rfl | rfl | rfl
    · rw [S.ndinc_v, erase_empty, card_empty]
    · rw [S.ndinc_v, erase_empty, card_empty]
    · exact absurd rfl hx.1
  have huj : S.u j ∈ (G.neighborFinset (S.u i)).erase (S.v i) :=
    mem_erase.2 ⟨S.u_ne_v j i, (G.mem_neighborFinset _ _).2 hadj⟩
  have hterm : ((ndinc G (cycF G S) (S.u j)).erase s(S.u i, S.u j)).card ≤ 1 := by
    have hsub : (ndinc G (cycF G S) (S.u j)).erase s(S.u i, S.u j) ⊆
        ((G.incidenceFinset (S.u j)).erase s(S.v j, S.u j)).erase s(S.u i, S.u j) := by
      intro e he
      rw [mem_erase] at he
      rw [mem_erase, mem_erase]
      rw [ndinc, mem_filter] at he
      exact ⟨he.1, fun h => he.2.2 (by rw [h]; exact S.f_mem_cycF j), he.2.1⟩
    have hg : s(S.u i, S.u j) ∈ (G.incidenceFinset (S.u j)).erase s(S.v j, S.u j) := by
      rw [mem_erase]
      refine ⟨?_, mem_incidenceFinset.2 ⟨G.mem_edgeSet.2 hadj, Sym2.mem_mk_right _ _⟩⟩
      intro h
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact S.u_ne_v i j h1
      · exact S.u_ne_v j j h2
    refine (card_le_card hsub).trans ?_
    rw [card_erase_of_mem hg, card_erase_of_mem (mem_incidenceFinset.2
      ⟨G.mem_edgeSet.2 (S.adj_vu j), Sym2.mem_mk_right _ _⟩), card_incidenceFinset_eq_degree]
    have := hdeg (S.u j)
    omega
  have hrest : ∑ y ∈ ((G.neighborFinset (S.u i)).erase (S.v i)).erase (S.u j),
      ((ndinc G (cycF G S) y).erase s(S.u i, y)).card ≤ 2 := by
    have hb := sum_le_card_nsmul (((G.neighborFinset (S.u i)).erase (S.v i)).erase (S.u j))
      (fun y => ((ndinc G (cycF G S) y).erase s(S.u i, y)).card) 2
      (fun y hy => card_ndinc_erase_le G _
        ((G.mem_neighborFinset _ _).1 (mem_of_mem_erase (mem_of_mem_erase hy))) hdeg)
    rw [card_erase_of_mem huj, card_erase_of_mem ((G.mem_neighborFinset _ _).2 (S.adj_vu i).symm),
      card_neighborFinset_eq_degree, smul_eq_mul] at hb
    have := hdeg (S.u i)
    calc _ ≤ (G.degree (S.u i) - 1 - 1) * 2 := hb
      _ ≤ 2 := by omega
  have hsplit := add_sum_erase ((G.neighborFinset (S.u i)).erase (S.v i))
    (fun y => ((ndinc G (cycF G S) y).erase s(S.u i, y)).card) huj
  beta_reduce at hsplit
  omega

end CycleSetup

namespace CycleSetup

variable {G} (S : CycleSetup G 5)

lemma E_inj5 {i j : ZMod 5} (h : S.E i = S.E j) : i = j := by
  have h' := congrArg Subtype.val h
  rw [E_val, E_val] at h'
  rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact S.v_inj h1
  · exact (by decide : ∀ i j : ZMod 5, i = j + 1 → i + 1 = j → i = j) i j (S.v_inj h1) (S.v_inj h2)

/-- `uᵢ ≠ uᵢ₊₁`: otherwise `vᵢ uᵢ vᵢ₊₁` is a triangle. -/
lemma u_ne_u_succ (i : ZMod 5) : S.u i ≠ S.u (i + 1) := by
  intro h
  have a1 : G.Adj (S.v i) (S.u i) := S.adj_vu i
  have a2 : G.Adj (S.u i) (S.v (i + 1)) := by
    rw [h]
    exact (S.adj_vu (i + 1)).symm
  have a3 : G.Adj (S.v (i + 1)) (S.v i) := (S.adj_vv i).symm
  have hc : (Walk.cons a1 (Walk.cons a2 (Walk.cons a3 Walk.nil))).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    constructor
    · rw [Walk.cons_isPath_iff]
      constructor
      · rw [Walk.cons_isPath_iff]
        refine ⟨Walk.IsPath.nil, ?_⟩
        simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        exact fun e => (by decide : ∀ i : ZMod 5, i + 1 ≠ i) i (S.v_inj e)
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
            not_or]
        exact ⟨S.u_ne_v _ _, S.u_ne_v _ _⟩
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      constructor
      · intro e
        rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact S.u_ne_v i i h1.symm
        · exact (by decide : ∀ i : ZMod 5, i ≠ i + 1) i (S.v_inj h1)
      · intro e
        rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact (by decide : ∀ i : ZMod 5, i ≠ i + 1) i (S.v_inj h1)
        · exact S.u_ne_v i (i + 1) h2
  have h5 := S.shortest _ _ hc
  simp only [Walk.length_cons, Walk.length_nil] at h5
  omega

/-- `uᵢ ≠ uᵢ₊₂`: otherwise `vᵢ uᵢ vᵢ₊₂ vᵢ₊₁` is a 4-cycle. -/
lemma u_ne_u_add_two (i : ZMod 5) : S.u i ≠ S.u (i + 2) := by
  intro h
  have e11 : i + 1 + 1 = i + 2 := (by decide : ∀ i : ZMod 5, i + 1 + 1 = i + 2) i
  have a1 : G.Adj (S.v i) (S.u i) := S.adj_vu i
  have a2 : G.Adj (S.u i) (S.v (i + 2)) := by
    rw [h]
    exact (S.adj_vu (i + 2)).symm
  have a3 : G.Adj (S.v (i + 2)) (S.v (i + 1)) := by
    have := (S.adj_vv (i + 1)).symm
    rwa [e11] at this
  have a4 : G.Adj (S.v (i + 1)) (S.v i) := (S.adj_vv i).symm
  have hv1 : S.v i ≠ S.v (i + 1) := fun e => (by decide : ∀ i : ZMod 5, i ≠ i + 1) i (S.v_inj e)
  have hv2 : S.v i ≠ S.v (i + 2) := fun e => (by decide : ∀ i : ZMod 5, i ≠ i + 2) i (S.v_inj e)
  have hv3 : S.v (i + 2) ≠ S.v (i + 1) :=
    fun e => (by decide : ∀ i : ZMod 5, i + 2 ≠ i + 1) i (S.v_inj e)
  have hc : (Walk.cons a1 (Walk.cons a2 (Walk.cons a3 (Walk.cons a4 Walk.nil)))).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    constructor
    · rw [Walk.cons_isPath_iff]
      constructor
      · rw [Walk.cons_isPath_iff]
        constructor
        · rw [Walk.cons_isPath_iff]
          refine ⟨Walk.IsPath.nil, ?_⟩
          simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
          exact fun e => hv1 e.symm
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
            not_or]
          exact ⟨hv3, fun e => hv2 e.symm⟩
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
            not_or]
        exact ⟨S.u_ne_v _ _, S.u_ne_v _ _, S.u_ne_v _ _⟩
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro e
        rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact S.u_ne_v i i h1.symm
        · exact hv2 h1
      · intro e
        rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hv2 h1
        · exact hv1 h1
      · intro e
        rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact hv1 h1
        · exact S.u_ne_v i (i + 1) h2
  have h5 := S.shortest _ _ hc
  simp only [Walk.length_cons, Walk.length_nil] at h5
  omega

/-- The `uᵢ` are distinct (HHT p. 156: "otherwise the girth of `G` would be less than 5"). -/
lemma u_inj5 {i j : ZMod 5} (h : S.u i = S.u j) : i = j := by
  rcases (by decide : ∀ i j : ZMod 5, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 2 ∨ i = j + 1) i j
    with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd h (S.u_ne_u_succ i)
  · exact absurd h (S.u_ne_u_add_two i)
  · exact absurd h.symm (S.u_ne_u_add_two j)
  · exact absurd h.symm (S.u_ne_u_succ j)

lemma not_adj_v_v (i k : ZMod 5) (h0 : k ≠ i - 1) (h1 : k ≠ i + 1) :
    ¬ G.Adj (S.v i) (S.v k) := by
  intro hadj
  rcases (S.adj_v_iff i _).1 hadj with h | h | h
  · exact h0 (S.v_inj h)
  · exact h1 (S.v_inj h)
  · exact S.u_ne_v i k h.symm

lemma not_adj_u_v (i k : ZMod 5) (h0 : k ≠ i) : ¬ G.Adj (S.u i) (S.v k) := by
  intro hadj
  rcases (S.adj_v_iff k _).1 hadj.symm with h | h | h
  · exact S.u_ne_v _ _ h
  · exact S.u_ne_v _ _ h
  · exact h0 (S.u_inj5 h).symm

/-- HHT p. 156: `fᵢ` and `eᵢ₊₂` are not neighbours. -/
lemma not_conf_P_E (i : ZMod 5) : ¬ Conf G (S.P i).1 (S.E (i + 2)).1 := by
  rintro ⟨-, hnot⟩
  unfold StronglyIndependent at hnot
  push_neg at hnot
  obtain ⟨a, ha, b, hb, hab⟩ := hnot
  rw [P_val, Sym2.mem_iff] at ha
  rw [E_val, Sym2.mem_iff] at hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact S.not_adj_v_v i (i + 2) ((by decide : ∀ i : ZMod 5, i + 2 ≠ i - 1) i)
      ((by decide : ∀ i : ZMod 5, i + 2 ≠ i + 1) i)
      (hab fun e => (by decide : ∀ i : ZMod 5, i ≠ i + 2) i (S.v_inj e))
  · exact S.not_adj_v_v i (i + 2 + 1) ((by decide : ∀ i : ZMod 5, i + 2 + 1 ≠ i - 1) i)
      ((by decide : ∀ i : ZMod 5, i + 2 + 1 ≠ i + 1) i)
      (hab fun e => (by decide : ∀ i : ZMod 5, i ≠ i + 2 + 1) i (S.v_inj e))
  · exact S.not_adj_u_v i (i + 2) ((by decide : ∀ i : ZMod 5, i + 2 ≠ i) i) (hab (S.u_ne_v _ _))
  · exact S.not_adj_u_v i (i + 2 + 1) ((by decide : ∀ i : ZMod 5, i + 2 + 1 ≠ i) i)
      (hab (S.u_ne_v _ _))

/-- Neighbouring pendant edges at non-adjacent cycle vertices come from an edge `uᵢuⱼ`. -/
lemma adj_u_of_conf (i j : ZMod 5) (hij : i ≠ j) (h1 : j ≠ i + 1) (h2 : j ≠ i - 1)
    (hN : Conf G (S.P i).1 (S.P j).1) : G.Adj (S.u i) (S.u j) := by
  obtain ⟨-, hnot⟩ := hN
  unfold StronglyIndependent at hnot
  push_neg at hnot
  obtain ⟨a, ha, b, hb, hab⟩ := hnot
  rw [P_val, Sym2.mem_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd (hab fun e => hij (S.v_inj e)) (S.not_adj_v_v i j h2 h1)
  · exact absurd (hab fun e => S.u_ne_v j i e.symm).symm
      (S.not_adj_u_v j i hij)
  · exact absurd (hab (S.u_ne_v i j)) (S.not_adj_u_v i j (Ne.symm hij))
  · exact hab fun e => hij (S.u_inj5 e)

/-- If `fᵢ` has 6 coloured neighbours, it is not a neighbour of `fⱼ` for `j ∉ {i, i ± 1}`. -/
lemma not_conf_P_of_forb (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10) (i j : ZMod 5)
    (hij : i ≠ j) (h1 : j ≠ i + 1) (h2 : j ≠ i - 1)
    (h6 : 6 ≤ (forb G (cycF G S) c₀ (S.P i).1).card) : ¬ Conf G (S.P i).1 (S.P j).1 := by
  intro hN
  have := S.card_forb_P_le_five hdeg c₀ i j (S.adj_u_of_conf i j hij h1 h2 hN)
  omega

/-- HHT's `Bᵢ = S(fᵢ) ∩ S(eᵢ₊₂)`. -/
noncomputable def B (c₀ : G.edgeSet → Fin 10) (i : ZMod 5) : Finset (Fin 10) :=
  avail G (cycF G S) c₀ (S.P i).1 ∩ avail G (cycF G S) c₀ (S.E (i + 2)).1

/-- The edges `fₖ, eₖ₊₂` for `k ∈ K` (HHT's `F'`). -/
noncomputable def AK (K : Finset (ZMod 5)) : Finset G.edgeSet :=
  K.image S.P ∪ K.image fun k => S.E (k + 2)

lemma pair_idx_unique {e : G.edgeSet} {k k' : ZMod 5} (h : e = S.P k ∨ e = S.E (k + 2))
    (h' : e = S.P k' ∨ e = S.E (k' + 2)) : k = k' := by
  rcases h with rfl | rfl <;> rcases h' with h' | h'
  · exact S.P_inj h'
  · exact absurd h'.symm (S.E_ne_P _ _)
  · exact absurd h' (S.E_ne_P _ _)
  · exact add_right_cancel (S.E_inj5 h')

lemma mem_AK {K : Finset (ZMod 5)} {e : G.edgeSet} :
    e ∈ AK S K ↔ ∃ k ∈ K, e = S.P k ∨ e = S.E (k + 2) := by
  simp only [AK, mem_union, mem_image]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, hk, Or.inl rfl⟩
    · exact ⟨k, hk, Or.inr rfl⟩
  · rintro ⟨k, hk, rfl | rfl⟩
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨k, hk, rfl⟩

/-- The colour `αₖ` on `fₖ` and `eₖ₊₂`. -/
noncomputable def pairColor (α : ZMod 5 → Fin 10) (e : G.edgeSet) : Fin 10 :=
  if h : ∃ k, e = S.P k ∨ e = S.E (k + 2) then α h.choose else 0

lemma pairColor_eq (α : ZMod 5 → Fin 10) {e : G.edgeSet} {k : ZMod 5}
    (he : e = S.P k ∨ e = S.E (k + 2)) : pairColor S α e = α k := by
  have hex : ∃ k, e = S.P k ∨ e = S.E (k + 2) := ⟨k, he⟩
  rw [pairColor, dif_pos hex]
  exact congrArg α (S.pair_idx_unique hex.choose_spec he)

/-- An SDR of `{Bₖ : k ∈ K}` gives a proper pre-colouring of `F'`. -/
lemma AK_proper {K : Finset (ZMod 5)} (α : ZMod 5 → Fin 10)
    (hdist : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → α k ≠ α k')
    {e f : G.edgeSet} (he : e ∈ AK S K) (hf : f ∈ AK S K) (hef : Conf G e.1 f.1)
    (heq : pairColor S α e = pairColor S α f) : False := by
  obtain ⟨k, hk, he'⟩ := S.mem_AK.1 he
  obtain ⟨k', hk', hf'⟩ := S.mem_AK.1 hf
  rw [S.pairColor_eq α he', S.pairColor_eq α hf'] at heq
  have hkk : k = k' := by
    by_contra h
    exact hdist k hk k' hk' h heq
  subst hkk
  have hne : e ≠ f := fun h => hef.1 (congrArg Subtype.val h)
  rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl
  · exact hne rfl
  · exact S.not_conf_P_E k hef
  · exact S.not_conf_P_E k hef.symm
  · exact hne rfl

/-- A subfamily `T ⊆ F` is counted by its index sets. -/
lemma card_le_idx {T : Finset G.edgeSet} (hT : T ⊆ Fc S) :
    T.card ≤ (univ.filter fun k => S.P k ∈ T).card +
      (univ.filter fun k => S.E (k + 2) ∈ T).card := by
  have hsub : T ⊆ (univ.filter fun k => S.P k ∈ T).image S.P ∪
      (univ.filter fun k => S.E (k + 2) ∈ T).image (fun k => S.E (k + 2)) := by
    intro e he
    rcases S.mem_Fc_cases (hT he) with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine mem_union_right _ (mem_image.2 ⟨m - 2, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩)
      · rw [sub_add_cancel]
        exact he
      · rw [sub_add_cancel]
    · exact mem_union_left _ (mem_image.2 ⟨m, mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩)
  exact (card_le_card hsub).trans
    ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))

/-- HHT (1): an opposite pair `fₖ, eₖ₊₂` with `Bₖ ⊆ W` contributes `(4 - w) + (6 - w)`. -/
lemma ten_sub_le_biUnion (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10)
    {W : Finset (Fin 10)} {T : Finset G.edgeSet} {k : ZMod 5}
    (hBk : B S c₀ k ⊆ W) (hP : S.P k ∈ T) (hE : S.E (k + 2) ∈ T) :
    (4 - W.card) + (6 - W.card) ≤
      (T.biUnion fun e => avail G (cycF G S) c₀ e.1 \ W).card := by
  have hdisj : Disjoint (avail G (cycF G S) c₀ (S.P k).1 \ W)
      (avail G (cycF G S) c₀ (S.E (k + 2)).1 \ W) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_sdiff] at hx hx'
    exact hx.2 (hBk (mem_inter.2 ⟨hx.1, hx'.1⟩))
  have hsub : avail G (cycF G S) c₀ (S.P k).1 \ W ∪ avail G (cycF G S) c₀ (S.E (k + 2)).1 \ W ⊆
      T.biUnion fun e => avail G (cycF G S) c₀ e.1 \ W :=
    union_subset
      (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1 \ W) hP)
      (subset_biUnion_of_mem (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1 \ W) hE)
  have h1 := le_card_sdiff W (avail G (cycF G S) c₀ (S.P k).1)
  have h2 := le_card_sdiff W (avail G (cycF G S) c₀ (S.E (k + 2)).1)
  have h3 := S.four_le_avail_P' hdeg c₀ k
  have h4 := S.six_le_avail_E' hdeg c₀ (k + 2)
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at this
  omega

/-- HHT p. 156, the counting (1)–(3): when Hall fails for `F''` with the colours `W` removed,
every `fᵢ` with `i ∉ K` has exactly 6 coloured neighbours, contains `W`, and the sets
`S(fᵢ) - W` coincide. -/
lemma caseB_facts (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10)
    (K : Finset (ZMod 5)) (α : ZMod 5 → Fin 10)
    (hdist : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → α k ≠ α k')
    (hBW : ∀ i, i ∉ K → B S c₀ i ⊆ K.image α)
    {T : Finset G.edgeSet} (hT : T ⊆ Fc S \ AK S K)
    (hlt : (T.biUnion fun e => avail G (cycF G S) c₀ e.1 \ K.image α).card < T.card) :
    (∃ i, i ∉ K) ∧ ∀ i, i ∉ K → 6 ≤ (forb G (cycF G S) c₀ (S.P i).1).card ∧
      K.image α ⊆ avail G (cycF G S) c₀ (S.P i).1 ∧
      ∀ i', i' ∉ K → avail G (cycF G S) c₀ (S.P i).1 \ K.image α =
        avail G (cycF G S) c₀ (S.P i').1 \ K.image α := by
  have hTF : T ⊆ Fc S := fun e he => (mem_sdiff.1 (hT he)).1
  have hTA : ∀ e ∈ T, e ∉ AK S K := fun e he => (mem_sdiff.1 (hT he)).2
  have hW : (K.image α).card = K.card :=
    card_image_of_injOn fun a ha b hb h => by
      by_contra hne
      exact hdist a ha b hb hne h
  have hK5 : K.card ≤ 5 := by
    have := card_le_univ K
    rwa [ZMod.card] at this
  have hcardI : (univ \ K).card = 5 - K.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
  have hIP : (univ.filter fun k => S.P k ∈ T) ⊆ univ \ K := by
    intro k hk
    rw [mem_filter] at hk
    exact mem_sdiff.2 ⟨mem_univ _, fun h => hTA _ hk.2 (S.mem_AK.2 ⟨k, h, Or.inl rfl⟩)⟩
  have hIE : (univ.filter fun k => S.E (k + 2) ∈ T) ⊆ univ \ K := by
    intro k hk
    rw [mem_filter] at hk
    exact mem_sdiff.2 ⟨mem_univ _, fun h => hTA _ hk.2 (S.mem_AK.2 ⟨k, h, Or.inr rfl⟩)⟩
  have hc := S.card_le_idx hTF
  have hcP := card_le_card hIP
  have hcE := card_le_card hIE
  -- no opposite pair in `T`
  have hnopair : ∀ k, S.P k ∈ T → S.E (k + 2) ∈ T → False := by
    intro k hP hE
    have hkK : k ∉ K := fun h => hTA _ hP (S.mem_AK.2 ⟨k, h, Or.inl rfl⟩)
    have := S.ten_sub_le_biUnion hdeg c₀ (hBW k hkK) hP hE
    omega
  have hdisjI : Disjoint (univ.filter fun k => S.P k ∈ T)
      (univ.filter fun k => S.E (k + 2) ∈ T) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact hnopair k (mem_filter.1 hk).2 (mem_filter.1 hk').2
  have hu : ((univ.filter fun k => S.P k ∈ T) ∪ (univ.filter fun k => S.E (k + 2) ∈ T)).card ≤
      (univ \ K).card := card_le_card (union_subset hIP hIE)
  rw [card_union_of_disjoint hdisjI] at hu
  -- no cycle edge in `T`
  have hnoE : ∀ k, S.E (k + 2) ∉ T := by
    intro k hE
    have h6 := S.six_le_avail_E' hdeg c₀ (k + 2)
    have hl := le_card_sdiff (K.image α) (avail G (cycF G S) c₀ (S.E (k + 2)).1)
    have hm := card_le_card (subset_biUnion_of_mem
      (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1 \ K.image α) hE)
    omega
  -- so `T` consists of the pendant edges with index in `I_P`
  have hTeq : T = (univ.filter fun k => S.P k ∈ T).image S.P := by
    apply Subset.antisymm
    · intro e he
      rcases S.mem_Fc_cases (hTF he) with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exfalso
        apply hnoE (m - 2)
        rw [sub_add_cancel]
        exact he
      · exact mem_image.2 ⟨m, mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩
    · intro e he
      obtain ⟨k, hk, rfl⟩ := mem_image.1 he
      exact (mem_filter.1 hk).2
  have hPinj : Function.Injective S.P := fun a b h => S.P_inj h
  rw [hTeq, image_biUnion, card_image_of_injective _ hPinj] at hlt
  obtain ⟨k₀, hk₀⟩ : (univ.filter fun k => S.P k ∈ T).Nonempty := by
    rw [← card_pos]
    omega
  have hIPfull : (univ.filter fun k => S.P k ∈ T) = univ \ K := by
    apply eq_of_subset_of_card_le hIP
    have h4 := S.four_le_avail_P' hdeg c₀ k₀
    have hl := le_card_sdiff (K.image α) (avail G (cycF G S) c₀ (S.P k₀).1)
    have hm := card_le_card (subset_biUnion_of_mem
      (fun k => avail G (cycF G S) c₀ (S.P k).1 \ K.image α) hk₀)
    omega
  rw [hIPfull] at hlt
  have hU : ((univ \ K).biUnion fun k => avail G (cycF G S) c₀ (S.P k).1 \ K.image α).card ≤
      4 - K.card := by omega
  have hexI : ∃ i, i ∉ K := ⟨k₀, (mem_sdiff.1 (hIPfull ▸ hk₀)).2⟩
  have key : ∀ i, i ∉ K → avail G (cycF G S) c₀ (S.P i).1 \ K.image α =
      (univ \ K).biUnion fun k => avail G (cycF G S) c₀ (S.P k).1 \ K.image α := by
    intro i hi
    have hmem : i ∈ univ \ K := mem_sdiff.2 ⟨mem_univ _, hi⟩
    have hsubU := subset_biUnion_of_mem
      (fun k => avail G (cycF G S) c₀ (S.P k).1 \ K.image α) hmem
    refine eq_of_subset_of_card_le hsubU ?_
    have h4 := S.four_le_avail_P' hdeg c₀ i
    have hl := le_card_sdiff (K.image α) (avail G (cycF G S) c₀ (S.P i).1)
    omega
  refine ⟨hexI, fun i hi => ⟨?_, ?_, fun i' hi' => by rw [key i hi, key i' hi']⟩⟩
  · have hK4 : K.card ≤ 4 := by
      have : K ⊆ univ.erase i := fun k hk => mem_erase.2 ⟨fun h => hi (h ▸ hk), mem_univ _⟩
      have := card_le_card this
      rwa [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
    have h4 := S.four_le_avail_P' hdeg c₀ i
    have hl := le_card_sdiff (K.image α) (avail G (cycF G S) c₀ (S.P i).1)
    have hc' := card_le_card (subset_biUnion_of_mem
      (fun k => avail G (cycF G S) c₀ (S.P k).1 \ K.image α) (mem_sdiff.2 ⟨mem_univ _, hi⟩))
    have := card_avail_eq G (cycF G S) c₀ (S.P i).1
    omega
  · have hK4 : K.card ≤ 4 := by
      have : K ⊆ univ.erase i := fun k hk => mem_erase.2 ⟨fun h => hi (h ▸ hk), mem_univ _⟩
      have := card_le_card this
      rwa [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
    have h4 := S.four_le_avail_P' hdeg c₀ i
    have hl := le_card_sdiff (K.image α) (avail G (cycF G S) c₀ (S.P i).1)
    have hc' := card_le_card (subset_biUnion_of_mem
      (fun k => avail G (cycF G S) c₀ (S.P k).1 \ K.image α) (mem_sdiff.2 ⟨mem_univ _, hi⟩))
    have hsd := card_sdiff (s := K.image α) (t := avail G (cycF G S) c₀ (S.P i).1)
    have hint := card_le_card (inter_subset_left (s₁ := K.image α)
      (s₂ := avail G (cycF G S) c₀ (S.P i).1))
    have heq : K.image α ∩ avail G (cycF G S) c₀ (S.P i).1 = K.image α :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    intro x hx
    have : x ∈ K.image α ∩ avail G (cycF G S) c₀ (S.P i).1 := by
      rw [heq]
      exact hx
    exact (mem_inter.1 this).2

/-- A nonempty proper `K ⊆ ℤ/5` has some `j ∈ K` with `j + 2 ∉ K`. -/
lemma exists_succ_two_notMem {K : Finset (ZMod 5)} (hne : K.Nonempty) (hnot : ∃ i, i ∉ K) :
    ∃ j ∈ K, j + 2 ∉ K := by
  by_contra h
  push_neg at h
  obtain ⟨j₀, hj₀⟩ := hne
  obtain ⟨i, hi⟩ := hnot
  have h1 := h _ hj₀
  have h2 := h _ h1
  have h3 := h _ h2
  have h4 := h _ h3
  rcases (by decide : ∀ j x : ZMod 5, x = j ∨ x = j + 2 ∨ x = j + 2 + 2 ∨ x = j + 2 + 2 + 2 ∨
      x = j + 2 + 2 + 2 + 2) j₀ i with rfl | rfl | rfl | rfl | rfl
  · exact hi hj₀
  · exact hi h1
  · exact hi h2
  · exact hi h3
  · exact hi h4

/-- The three-colour pattern `a, b, a, b, c` on the pendant edges. -/
def col5 (a b c : Fin 10) (k : ZMod 5) : Fin 10 :=
  if k = 0 ∨ k = 2 then a else if k = 1 ∨ k = 3 then b else c

lemma col5_eq_cases {a b c : Fin 10} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k k' : ZMod 5}
    (hne : k ≠ k') (heq : col5 a b c k = col5 a b c k') :
    (k = 0 ∧ k' = 2) ∨ (k = 2 ∧ k' = 0) ∨ (k = 1 ∧ k' = 3) ∨ (k = 3 ∧ k' = 1) := by
  unfold col5 at heq
  by_cases h02 : k = 0 ∨ k = 2 <;> by_cases h02' : k' = 0 ∨ k' = 2
  · rcases h02 with rfl | rfl <;> rcases h02' with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd rfl hne
  · rw [if_pos h02, if_neg h02'] at heq
    split_ifs at heq
    · exact absurd heq hab
    · exact absurd heq hac
  · rw [if_neg h02, if_pos h02'] at heq
    split_ifs at heq
    · exact absurd heq.symm hab
    · exact absurd heq.symm hac
  · rw [if_neg h02, if_neg h02'] at heq
    by_cases h13 : k = 1 ∨ k = 3 <;> by_cases h13' : k' = 1 ∨ k' = 3
    · rcases h13 with rfl | rfl <;> rcases h13' with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact absurd rfl hne
    · rw [if_pos h13, if_neg h13'] at heq
      exact absurd heq hbc
    · rw [if_neg h13, if_pos h13'] at heq
      exact absurd heq.symm hbc
    · exfalso
      apply hne
      have hk : k = 4 := by
        rcases (by decide : ∀ k : ZMod 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k
          with h | h | h | h | h
        · exact absurd (Or.inl h) h02
        · exact absurd (Or.inl h) h13
        · exact absurd (Or.inr h) h02
        · exact absurd (Or.inr h) h13
        · exact h
      have hk' : k' = 4 := by
        rcases (by decide : ∀ k : ZMod 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k'
          with h | h | h | h | h
        · exact absurd (Or.inl h) h02'
        · exact absurd (Or.inl h) h13'
        · exact absurd (Or.inr h) h02'
        · exact absurd (Or.inr h) h13'
        · exact h
      rw [hk, hk']

/-- The colour of a pendant edge under `col5`. -/
noncomputable def pendColor (a b c : Fin 10) (e : G.edgeSet) : Fin 10 :=
  if h : ∃ k, e = S.P k then col5 a b c h.choose else 0

lemma pendColor_P (a b c : Fin 10) (k : ZMod 5) : pendColor S a b c (S.P k) = col5 a b c k := by
  have hex : ∃ k', S.P k = S.P k' := ⟨k, rfl⟩
  rw [pendColor, dif_pos hex]
  exact congrArg _ (S.P_inj hex.choose_spec).symm

/-- HHT Case 3 with `w = 0`: all `S(fᵢ)` equal a 4-set `U` disjoint from every `S(eᵢ)`; colour
the pendant edges `a, b, a, b, c` from `U` and the cycle edges by an SDR. -/
theorem case_five_B0 (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f)
    (hB : ∀ i, B S c₀ i = ∅)
    (h6 : ∀ i, 6 ≤ (forb G (cycF G S) c₀ (S.P i).1).card)
    (hU : ∀ i, avail G (cycF G S) c₀ (S.P i).1 = avail G (cycF G S) c₀ (S.P 0).1) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1
    (show 2 < (avail G (cycF G S) c₀ (S.P 0).1).card by
      have := S.four_le_avail_P' hdeg c₀ 0
      omega)
  have hcol : ∀ k, col5 a b c k ∈ avail G (cycF G S) c₀ (S.P 0).1 := by
    intro k
    unfold col5
    split_ifs <;> assumption
  have hN02 : ¬ Conf G (S.P 0).1 (S.P 2).1 :=
    S.not_conf_P_of_forb hdeg c₀ 0 2 (by decide) (by decide) (by decide) (h6 0)
  have hN13 : ¬ Conf G (S.P 1).1 (S.P 3).1 :=
    S.not_conf_P_of_forb hdeg c₀ 1 3 (by decide) (by decide) (by decide) (h6 1)
  refine S.of_partial c₀ h₀ ((univ : Finset (ZMod 5)).image S.P) (pendColor S a b c)
    (avail G (cycF G S) c₀ (S.P 0).1) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨k, -, rfl⟩ := mem_image.1 he
    rw [pendColor_P, hU k]
    exact hcol k
  · intro e he f hf hef heq
    obtain ⟨k, -, rfl⟩ := mem_image.1 he
    obtain ⟨k', -, rfl⟩ := mem_image.1 hf
    rw [pendColor_P, pendColor_P] at heq
    have hne : k ≠ k' := fun h => hef.1 (by rw [h])
    rcases col5_eq_cases hab hac hbc hne heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hN02 hef
    · exact hN02 hef.symm
    · exact hN13 hef
    · exact hN13 hef.symm
  · intro e he
    obtain ⟨k, -, rfl⟩ := mem_image.1 he
    rw [pendColor_P]
    exact hcol k
  · intro T hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have hsub : Fc S \ (univ : Finset (ZMod 5)).image S.P ⊆ Ec S := by
      intro y hy
      rw [mem_sdiff] at hy
      rcases S.mem_Fc_cases hy.1 with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact S.E_mem_Ec m
      · exact absurd (mem_image.2 ⟨m, mem_univ _, rfl⟩) hy.2
    have hEc := S.card_Ec_le
    rw [ZMod.card] at hEc
    obtain ⟨m, -, rfl⟩ := mem_image.1 (hsub (hT hx))
    have hdisj : avail G (cycF G S) c₀ (S.P 0).1 ∩ avail G (cycF G S) c₀ (S.E m).1 = ∅ := by
      rw [← hU (m - 2)]
      have := hB (m - 2)
      rw [B, sub_add_cancel] at this
      exact this
    have h6' := S.six_le_avail_E' hdeg c₀ m
    have hsd := card_sdiff (s := avail G (cycF G S) c₀ (S.P 0).1)
      (t := avail G (cycF G S) c₀ (S.E m).1)
    rw [hdisj, card_empty] at hsd
    calc T.card ≤ (Fc S \ (univ : Finset (ZMod 5)).image S.P).card := card_le_card hT
      _ ≤ (Ec S).card := card_le_card hsub
      _ ≤ 5 := hEc
      _ ≤ (avail G (cycF G S) c₀ (S.E m).1 \ avail G (cycF G S) c₀ (S.P 0).1).card := by omega
      _ ≤ _ := card_le_card (subset_biUnion_of_mem
          (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1 \ avail G (cycF G S) c₀ (S.P 0).1) hx)

/-- HHT Case 3, the recolouring with `ψ(f₁) = ψ(f₃)` (here `j ∈ K`, `i = j + 2 ∉ K`): `fᵢ` takes
`αⱼ`, `eⱼ₊₂` is released, and the rest gets an SDR avoiding `W`. -/
theorem case_five_B1 (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f)
    (K : Finset (ZMod 5)) (α : ZMod 5 → Fin 10)
    (hα : ∀ k ∈ K, α k ∈ B S c₀ k)
    (hdist : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → α k ≠ α k')
    (hBW : ∀ i, i ∉ K → B S c₀ i ⊆ K.image α)
    (j : ZMod 5) (hj : j ∈ K) (hi : j + 2 ∉ K)
    (hNi : ¬ Conf G (S.P (j + 2)).1 (S.P (j + 2 + 3)).1)
    (hWi : K.image α ⊆ avail G (cycF G S) c₀ (S.P (j + 2)).1) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  have hW : (K.image α).card = K.card :=
    card_image_of_injOn fun a ha b hb h => by
      by_contra hne
      exact hdist a ha b hb hne h
  have hcardI : (univ \ K).card = 5 - K.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
  have hiI : j + 2 ∈ univ \ K := mem_sdiff.2 ⟨mem_univ _, hi⟩
  have hjI : j ∉ univ \ K := fun h => (mem_sdiff.1 h).2 hj
  have hK4 : K.card ≤ 4 := by
    have : K ⊆ univ.erase (j + 2) := fun k hk => mem_erase.2 ⟨fun h => hi (h ▸ hk), mem_univ _⟩
    have := card_le_card this
    rwa [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
  have hPiA : S.P (j + 2) ∉ AK S K := by
    intro h
    obtain ⟨k, hk, hk'⟩ := S.mem_AK.1 h
    rcases hk' with h' | h'
    · exact hi ((S.P_inj h') ▸ hk)
    · exact S.E_ne_P _ _ h'.symm
  have hjj : j + 2 + 3 = j := (by decide : ∀ j : ZMod 5, j + 2 + 3 = j) j
  rw [hjj] at hNi
  -- the pre-coloured edges `A'` and the colouring `ψ₀'`
  refine S.of_partial c₀ h₀ (insert (S.P (j + 2)) ((AK S K).erase (S.E (j + 2))))
    (fun e => if e = S.P (j + 2) then α j else pairColor S α e) (K.image α) ?_ ?_ ?_ ?_
  · intro e he
    rcases mem_insert.1 he with rfl | he'
    · rw [if_pos rfl]
      exact hWi (mem_image.2 ⟨j, hj, rfl⟩)
    · have heA := mem_of_mem_erase he'
      have hne : e ≠ S.P (j + 2) := fun h => hPiA (h ▸ heA)
      rw [if_neg hne]
      obtain ⟨k, hk, hk'⟩ := S.mem_AK.1 heA
      rw [S.pairColor_eq α hk']
      rcases hk' with rfl | rfl
      · exact (mem_inter.1 (hα k hk)).1
      · exact (mem_inter.1 (hα k hk)).2
  · intro e he f hf hef heq
    have hne : e ≠ f := fun h => hef.1 (congrArg Subtype.val h)
    -- an edge of `A'` other than `fᵢ` with colour `αⱼ` is `fⱼ`
    have key : ∀ g ∈ (AK S K).erase (S.E (j + 2)), pairColor S α g = α j → g = S.P j := by
      intro g hg hgc
      obtain ⟨k, hk, hk'⟩ := S.mem_AK.1 (mem_of_mem_erase hg)
      rw [S.pairColor_eq α hk'] at hgc
      have hkj : k = j := by
        by_contra h
        exact hdist k hk j hj h hgc
      subst hkj
      rcases hk' with rfl | rfl
      · rfl
      · exact absurd rfl (mem_erase.1 hg).1
    rcases mem_insert.1 he with rfl | he' <;> rcases mem_insert.1 hf with rfl | hf'
    · exact hne rfl
    · have hnf : f ≠ S.P (j + 2) := fun h => hPiA (h ▸ mem_of_mem_erase hf')
      rw [if_pos rfl, if_neg hnf] at heq
      rw [key f hf' heq.symm] at hef
      exact hNi hef
    · have hne' : e ≠ S.P (j + 2) := fun h => hPiA (h ▸ mem_of_mem_erase he')
      rw [if_neg hne', if_pos rfl] at heq
      rw [key e he' heq] at hef
      exact hNi hef.symm
    · have hne' : e ≠ S.P (j + 2) := fun h => hPiA (h ▸ mem_of_mem_erase he')
      have hnf : f ≠ S.P (j + 2) := fun h => hPiA (h ▸ mem_of_mem_erase hf')
      rw [if_neg hne', if_neg hnf] at heq
      exact S.AK_proper α hdist (mem_of_mem_erase he') (mem_of_mem_erase hf') hef heq
  · intro e he
    rcases mem_insert.1 he with rfl | he'
    · rw [if_pos rfl]
      exact mem_image.2 ⟨j, hj, rfl⟩
    · have hne : e ≠ S.P (j + 2) := fun h => hPiA (h ▸ mem_of_mem_erase he')
      rw [if_neg hne]
      obtain ⟨k, hk, hk'⟩ := S.mem_AK.1 (mem_of_mem_erase he')
      rw [S.pairColor_eq α hk']
      exact mem_image.2 ⟨k, hk, rfl⟩
  · -- Hall for `F'''`
    intro T hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have hTF : T ⊆ Fc S := fun e he => (mem_sdiff.1 (hT he)).1
    have hTA : ∀ e ∈ T, e ∉ insert (S.P (j + 2)) ((AK S K).erase (S.E (j + 2))) :=
      fun e he => (mem_sdiff.1 (hT he)).2
    have hIP : (univ.filter fun k => S.P k ∈ T) ⊆ (univ \ K).erase (j + 2) := by
      intro k hk
      rw [mem_filter] at hk
      have h1 := hTA _ hk.2
      rw [mem_insert, not_or] at h1
      refine mem_erase.2 ⟨fun h => h1.1 (by rw [h]), mem_sdiff.2 ⟨mem_univ _, fun hkK => ?_⟩⟩
      apply h1.2
      rw [mem_erase]
      exact ⟨S.E_ne_P _ _ |>.symm, S.mem_AK.2 ⟨k, hkK, Or.inl rfl⟩⟩
    have hIE : (univ.filter fun k => S.E (k + 2) ∈ T) ⊆ insert j (univ \ K) := by
      intro k hk
      rw [mem_filter] at hk
      have h1 := hTA _ hk.2
      rw [mem_insert, not_or] at h1
      rw [mem_insert, mem_sdiff]
      by_cases hkj : k = j
      · exact Or.inl hkj
      · refine Or.inr ⟨mem_univ _, fun hkK => h1.2 (mem_erase.2 ⟨?_, S.mem_AK.2 ⟨k, hkK, Or.inr rfl⟩⟩)⟩
        intro h
        exact hkj (add_right_cancel (S.E_inj5 h))
    have hc := S.card_le_idx hTF
    have hcP := card_le_card hIP
    have hcE := card_le_card hIE
    rw [card_erase_of_mem hiI] at hcP
    rw [card_insert_of_notMem hjI] at hcE
    by_cases hpair : ∃ k, S.P k ∈ T ∧ S.E (k + 2) ∈ T
    · obtain ⟨k, hP, hE⟩ := hpair
      have hkK : k ∉ K := by
        have := hIP (mem_filter.2 ⟨mem_univ _, hP⟩)
        exact (mem_sdiff.1 (mem_of_mem_erase this)).2
      have := S.ten_sub_le_biUnion hdeg c₀ (hBW k hkK) hP hE
      omega
    · push_neg at hpair
      have hdisjI : Disjoint (univ.filter fun k => S.P k ∈ T)
          (univ.filter fun k => S.E (k + 2) ∈ T) := by
        rw [Finset.disjoint_left]
        intro k hk hk'
        exact hpair k (mem_filter.1 hk).2 (mem_filter.1 hk').2
      have hu : ((univ.filter fun k => S.P k ∈ T) ∪
          (univ.filter fun k => S.E (k + 2) ∈ T)).card ≤ (insert j (univ \ K)).card :=
        card_le_card (union_subset (hIP.trans ((erase_subset _ _).trans (subset_insert _ _))) hIE)
      rw [card_union_of_disjoint hdisjI, card_insert_of_notMem hjI] at hu
      by_cases hE : ∃ k, S.E (k + 2) ∈ T
      · obtain ⟨k, hk⟩ := hE
        have h6 := S.six_le_avail_E' hdeg c₀ (k + 2)
        have hl := le_card_sdiff (K.image α) (avail G (cycF G S) c₀ (S.E (k + 2)).1)
        have hm := card_le_card (subset_biUnion_of_mem
          (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1 \ K.image α) hk)
        omega
      · push_neg at hE
        have hIE0 : (univ.filter fun k => S.E (k + 2) ∈ T) = ∅ := by
          rw [filter_eq_empty_iff]
          intro k _
          exact hE k
        rw [hIE0, card_empty] at hc
        rcases S.mem_Fc_cases (hTF hx) with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exfalso
          apply hE (m - 2)
          rw [sub_add_cancel]
          exact hx
        · have h4 := S.four_le_avail_P' hdeg c₀ m
          have hl := le_card_sdiff (K.image α) (avail G (cycF G S) c₀ (S.P m).1)
          have hm := card_le_card (subset_biUnion_of_mem
            (fun e : G.edgeSet => avail G (cycF G S) c₀ e.1 \ K.image α) hx)
          omega

end CycleSetup

/-- HHT Case 3, `n = 5` (pp. 156–157): the `uᵢ` are distinct (`u_inj5`) and `fᵢ`, `eᵢ₊₂` are not
neighbours (`not_conf_P_E`). Take a maximum `K` for which `{Bᵢ = S(fᵢ) ∩ S(eᵢ₊₂) : i ∈ K}` has
an SDR `α`; colour `fₖ, eₖ₊₂` by `αₖ`. If Hall holds for the rest minus `W = α(K)`, done
(`of_partial`); otherwise the counting (1)–(3) (`caseB_facts`) gives `|S(fᵢ)| = 4`, `W ⊆ S(fᵢ)`
for `i ∉ K`, so `fᵢ, fᵢ₊₂` are not neighbours; for `K = ∅` colour the pendant edges `a b a b c`
(`case_five_B0`), else pick `j ∈ K` with `j + 2 ∉ K` and set `ψ(fⱼ₊₂) = αⱼ`, releasing `eⱼ₊₂`
(`case_five_B1`). -/
theorem case_five (hdeg : ∀ x, G.degree x ≤ 3) (hcub : ∀ x, G.degree x = 0 ∨ G.degree x = 3)
    (S : CycleSetup G 5) (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  -- a maximum `K` with an SDR of `{Bₖ : k ∈ K}`
  let good : Finset (Finset (ZMod 5)) := univ.filter fun K => ∃ α : ZMod 5 → Fin 10,
    (∀ k ∈ K, α k ∈ CycleSetup.B S c₀ k) ∧ ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → α k ≠ α k'
  have hgood : good.Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun _ => 0, by simp, by simp⟩⟩
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image good Finset.card hgood
  obtain ⟨α, hα, hdist⟩ := (mem_filter.1 hK).2
  have hBW : ∀ i, i ∉ K → CycleSetup.B S c₀ i ⊆ K.image α := by
    intro i hi β hβ
    by_contra hβW
    have hK' : insert i K ∈ good := by
      refine mem_filter.2 ⟨mem_univ _, fun k => if k = i then β else α k, ?_, ?_⟩
      · intro k hk
        rcases mem_insert.1 hk with rfl | hk
        · beta_reduce
          rw [if_pos rfl]
          exact hβ
        · have hne : k ≠ i := fun h => hi (h ▸ hk)
          beta_reduce
          rw [if_neg hne]
          exact hα k hk
      · intro k hk k' hk' hne
        rcases mem_insert.1 hk with rfl | hkK <;> rcases mem_insert.1 hk' with rfl | hk'K
        · exact absurd rfl hne
        · beta_reduce
          rw [if_pos rfl, if_neg (Ne.symm hne)]
          exact fun h => hβW (mem_image.2 ⟨k', hk'K, h.symm⟩)
        · beta_reduce
          rw [if_neg hne, if_pos rfl]
          exact fun h => hβW (mem_image.2 ⟨k, hkK, h⟩)
        · have h1 : k ≠ i := fun h => hi (h ▸ hkK)
          have h2 : k' ≠ i := fun h => hi (h ▸ hk'K)
          beta_reduce
          rw [if_neg h1, if_neg h2]
          exact hdist k hkK k' hk'K hne
    have := hmax _ hK'
    rw [card_insert_of_notMem hi] at this
    omega
  by_cases hHall : ∀ T ⊆ CycleSetup.Fc S \ CycleSetup.AK S K,
      T.card ≤ (T.biUnion fun e => avail G (cycF G S) c₀ e.1 \ K.image α).card
  · -- Case A: `B''` has an SDR
    refine S.of_partial c₀ h₀ (CycleSetup.AK S K) (CycleSetup.pairColor S α) (K.image α)
      ?_ ?_ ?_ hHall
    · intro e he
      obtain ⟨k, hk, hk'⟩ := S.mem_AK.1 he
      rw [S.pairColor_eq α hk']
      rcases hk' with rfl | rfl
      · exact (mem_inter.1 (hα k hk)).1
      · exact (mem_inter.1 (hα k hk)).2
    · intro e he f hf hef heq
      exact S.AK_proper α hdist he hf hef heq
    · intro e he
      obtain ⟨k, hk, hk'⟩ := S.mem_AK.1 he
      rw [S.pairColor_eq α hk']
      exact mem_image.2 ⟨k, hk, rfl⟩
  · -- Case B: Hall fails, so (1)–(3) hold
    push_neg at hHall
    obtain ⟨T, hT, hlt⟩ := hHall
    obtain ⟨hexI, hfacts⟩ := S.caseB_facts hdeg c₀ K α hdist hBW hT hlt
    by_cases hK0 : K = ∅
    · subst hK0
      refine S.case_five_B0 hdeg c₀ h₀ ?_ ?_ ?_
      · intro i
        have := hBW i (notMem_empty i)
        rw [image_empty] at this
        exact subset_empty.1 this
      · intro i
        exact (hfacts i (notMem_empty i)).1
      · intro i
        have := (hfacts i (notMem_empty i)).2.2 0 (notMem_empty 0)
        rwa [image_empty, sdiff_empty, sdiff_empty] at this
    · obtain ⟨j, hj, hi⟩ := CycleSetup.exists_succ_two_notMem (nonempty_iff_ne_empty.2 hK0) hexI
      obtain ⟨h6, hW, -⟩ := hfacts (j + 2) hi
      refine S.case_five_B1 hdeg c₀ h₀ K α hα hdist hBW j hj hi ?_ hW
      exact S.not_conf_P_of_forb hdeg c₀ (j + 2) (j + 2 + 3)
        ((by decide : ∀ j : ZMod 5, j + 2 ≠ j + 2 + 3) j)
        ((by decide : ∀ j : ZMod 5, j + 2 + 3 ≠ j + 2 + 1) j)
        ((by decide : ∀ j : ZMod 5, j + 2 + 3 ≠ j + 2 - 1) j) h6

/- ### Structure of `U` for larger girth: `uᵢ = uⱼ` and `uᵢuⱼ ∈ E` close short cycles -/

section ZModAux

variable {n : ℕ}

lemma add_natCast_sub (i : ZMod n) {k : ℕ} (hk : k ≤ n) :
    i + (k : ZMod n) + ((n - k : ℕ) : ZMod n) = i := by
  rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hk, ZMod.natCast_self, add_zero]

lemma val_sub_pos_of_ne [NeZero n] {i j : ZMod n} (h : i ≠ j) : 0 < (j - i).val := by
  rcases Nat.eq_zero_or_pos (j - i).val with h0 | h0
  · exact absurd (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0)).symm h
  · exact h0

lemma add_val_sub [NeZero n] (i j : ZMod n) : i + ((j - i).val : ZMod n) = j := by
  rw [ZMod.natCast_zmod_val, add_sub_cancel]

/-- The two cyclic distances between distinct `i`, `j` add up to `n`. -/
lemma val_sub_add_val_sub [NeZero n] {i j : ZMod n} (hij : i ≠ j) :
    (j - i).val + (i - j).val = n := by
  have := ZMod.val_add (j - i) (i - j)
  rw [sub_add_sub_cancel, sub_self, ZMod.val_zero] at this
  have hpos := val_sub_pos_of_ne hij
  have hpos' := val_sub_pos_of_ne (Ne.symm hij)
  have hlt := ZMod.val_lt (j - i)
  have hlt' := ZMod.val_lt (i - j)
  rcases Nat.lt_or_ge ((j - i).val + (i - j).val) n with hs | hs
  · rw [Nat.mod_eq_of_lt hs] at this
    omega
  · have hs2 : (j - i).val + (i - j).val - n < n := by omega
    rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt hs2] at this
    omega

end ZModAux

namespace CycleSetup

variable {G} {n : ℕ} (S : CycleSetup G n)

/-- The walk `vᵢ vᵢ₊₁ … vᵢ₊ₖ` along the cycle. -/
def cycPath (i : ZMod n) : (k : ℕ) → G.Walk (S.v i) (S.v (i + k))
  | 0 => (Walk.nil : G.Walk (S.v i) (S.v i)).copy rfl (by simp)
  | k + 1 => (cycPath i k).concat
      (show G.Adj (S.v (i + k)) (S.v (i + ((k + 1 : ℕ) : ZMod n))) by
        rw [Nat.cast_succ, ← add_assoc]
        exact S.adj_vv (i + k))

@[simp] lemma length_cycPath (i : ZMod n) (k : ℕ) : (S.cycPath i k).length = k := by
  induction k with
  | zero => simp [cycPath]
  | succ k ih => simp [cycPath, Walk.length_concat, ih]

lemma support_cycPath (i : ZMod n) (k : ℕ) :
    (S.cycPath i k).support = (List.range (k + 1)).map fun a : ℕ => S.v (i + a) := by
  induction k with
  | zero => simp [cycPath]
  | succ k ih => simp [cycPath, Walk.support_concat, ih, List.range_succ]

lemma mem_support_cycPath {i : ZMod n} {k : ℕ} {x : V} (hx : x ∈ (S.cycPath i k).support) :
    ∃ m, x = S.v m := by
  rw [S.support_cycPath, List.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  exact ⟨_, rfl⟩

lemma isPath_cycPath (i : ZMod n) {k : ℕ} (hk : k < n) : (S.cycPath i k).IsPath := by
  rw [Walk.isPath_def, S.support_cycPath]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb hab
  rw [List.mem_range] at ha hb
  have h1 : ((a : ℕ) : ZMod n) = (b : ℕ) := add_left_cancel (S.v_inj hab)
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  exact h1

/-- An edge `uᵢuᵢ₊ₖ` (`0 < k < n`) closes the cycle `vᵢ uᵢ uᵢ₊ₖ vᵢ₊ₖ vᵢ₊ₖ₊₁ … vᵢ` of length
`n - k + 3`, so `k ≤ 3` by minimality of `C`. -/
lemma le_three_of_adj_u (i : ZMod n) {k : ℕ} (hk : 0 < k) (hkn : k < n)
    (h : G.Adj (S.u i) (S.u (i + k))) : k ≤ 3 := by
  let p : G.Walk (S.v (i + k)) (S.v i) :=
    (S.cycPath (i + k) (n - k)).copy rfl (by rw [add_natCast_sub i hkn.le])
  let q : G.Walk (S.u i) (S.v i) := Walk.cons h (Walk.cons (S.adj_vu (i + k)).symm p)
  let w : G.Walk (S.v i) (S.v i) := Walk.cons (S.adj_vu i) q
  have hpsupp : ∀ x ∈ p.support, ∃ m, x = S.v m := fun x hx =>
    S.mem_support_cycPath (by simpa [p, Walk.support_copy] using hx)
  have hp : p.IsPath := by
    simpa [p, Walk.isPath_copy] using S.isPath_cycPath (i + k) (by omega : n - k < n)
  have hq : q.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨hp, fun hx => ?_⟩, fun hx => ?_⟩
    · obtain ⟨m, hm⟩ := hpsupp _ hx
      exact S.u_ne_v _ m hm
    · simp only [Walk.support_cons, List.mem_cons] at hx
      rcases hx with hx | hx
      · exact h.ne hx
      · obtain ⟨m, hm⟩ := hpsupp _ hx
        exact S.u_ne_v i m hm
  have hw : w.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hq, ?_⟩
    simp only [q, Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
    · rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact S.u_ne_v i i h1.symm
      · exact S.u_ne_v _ i h1.symm
    · rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact S.u_ne_v _ i h1.symm
      · exact h.ne h2
    · obtain ⟨m, hm⟩ := hpsupp _ (p.snd_mem_support_of_mem_edges he)
      exact S.u_ne_v i m hm
  have := S.shortest _ w hw
  simp only [w, q, p, Walk.length_cons, Walk.length_copy, S.length_cycPath] at this
  omega

/-- `uᵢ = uᵢ₊ₖ` (`0 < k < n`) closes the cycle `vᵢ uᵢ vᵢ₊ₖ vᵢ₊ₖ₊₁ … vᵢ` of length `n - k + 2`,
so `k ≤ 2`. -/
lemma le_two_of_u_eq (i : ZMod n) {k : ℕ} (hk : 0 < k) (hkn : k < n)
    (h : S.u i = S.u (i + k)) : k ≤ 2 := by
  let p : G.Walk (S.v (i + k)) (S.v i) :=
    (S.cycPath (i + k) (n - k)).copy rfl (by rw [add_natCast_sub i hkn.le])
  have hadj : G.Adj (S.u i) (S.v (i + k)) := by
    rw [h]
    exact (S.adj_vu (i + k)).symm
  let q : G.Walk (S.u i) (S.v i) := Walk.cons hadj p
  let w : G.Walk (S.v i) (S.v i) := Walk.cons (S.adj_vu i) q
  have hpsupp : ∀ x ∈ p.support, ∃ m, x = S.v m := fun x hx =>
    S.mem_support_cycPath (by simpa [p, Walk.support_copy] using hx)
  have hp : p.IsPath := by
    simpa [p, Walk.isPath_copy] using S.isPath_cycPath (i + k) (by omega : n - k < n)
  have hq : q.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hp, fun hx => ?_⟩
    obtain ⟨m, hm⟩ := hpsupp _ hx
    exact S.u_ne_v i m hm
  have hw : w.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hq, ?_⟩
    simp only [q, Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨fun he => ?_, fun he => ?_⟩
    · rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact S.u_ne_v i i h1.symm
      · have h3 : ((k : ℕ) : ZMod n) = 0 := add_eq_left.1 (S.v_inj h1).symm
        have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k n).1 h3)
        omega
    · obtain ⟨m, hm⟩ := hpsupp _ (p.snd_mem_support_of_mem_edges he)
      exact S.u_ne_v i m hm
  have := S.shortest _ w hw
  simp only [w, q, p, Walk.length_cons, Walk.length_copy, S.length_cycPath] at this
  omega

/-- `uᵢuⱼ ∈ E` forces both cyclic distances between `i` and `j` to be `≤ 3`. -/
lemma adj_u_dist [NeZero n] {i j : ZMod n} (h : G.Adj (S.u i) (S.u j)) :
    (j - i).val ≤ 3 ∧ (i - j).val ≤ 3 := by
  have hij : i ≠ j := fun hij => h.ne (congrArg S.u hij)
  exact ⟨S.le_three_of_adj_u i (val_sub_pos_of_ne hij) (ZMod.val_lt _)
      (by rw [add_val_sub]; exact h),
    S.le_three_of_adj_u j (val_sub_pos_of_ne (Ne.symm hij)) (ZMod.val_lt _)
      (by rw [add_val_sub]; exact h.symm)⟩

/-- For `n ≥ 5` the pendant vertices are distinct (HHT p. 156). -/
lemma u_injective (h5 : 5 ≤ n) : Function.Injective S.u := by
  haveI : NeZero n := ⟨by omega⟩
  intro i j h
  by_contra hij
  have h1 := S.le_two_of_u_eq i (val_sub_pos_of_ne hij) (ZMod.val_lt _)
    (by rw [add_val_sub]; exact h)
  have h2 := S.le_two_of_u_eq j (val_sub_pos_of_ne (Ne.symm hij)) (ZMod.val_lt _)
    (by rw [add_val_sub]; exact h.symm)
  have h3 := val_sub_add_val_sub hij
  omega

/-- For `n ≥ 7` no two pendant vertices are adjacent: `H` is induced (HHT p. 157). -/
lemma not_adj_u (h7 : 7 ≤ n) (i j : ZMod n) : ¬ G.Adj (S.u i) (S.u j) := by
  haveI : NeZero n := ⟨by omega⟩
  intro h
  have hij : i ≠ j := fun hij => h.ne (congrArg S.u hij)
  have h1 := S.adj_u_dist h
  have h3 := val_sub_add_val_sub hij
  omega

/-- For `n = 6` the only possible edges among the `uᵢ` are the "diameters" `uᵢuᵢ₊₃`
(HHT p. 159). -/
lemma eq_add_three_of_adj_u (S : CycleSetup G 6) {i j : ZMod 6} (h : G.Adj (S.u i) (S.u j)) :
    j = i + 3 := by
  have hij : i ≠ j := fun hij => h.ne (congrArg S.u hij)
  have h1 := S.adj_u_dist h
  have h3 := val_sub_add_val_sub hij
  have h4 : (j - i).val = 3 := by omega
  have := add_val_sub i j
  rw [h4] at this
  rw [← this]
  simp

end CycleSetup

/- ### The neighbour structure of `H` when `H` is induced (HHT p. 157) -/

lemma conf_elim {G : SimpleGraph V} {e f : Sym2 V} (h : Conf G e f) :
    ∃ a ∈ e, ∃ b ∈ f, a = b ∨ G.Adj a b := by
  have h2 := h.2
  unfold StronglyIndependent at h2
  push_neg at h2
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  refine ⟨a, ha, b, hb, ?_⟩
  by_cases hab' : a = b
  · exact Or.inl hab'
  · exact Or.inr (hab hab')

lemma conf_intro {G : SimpleGraph V} {e f : Sym2 V} (hne : e ≠ f) {a b : V} (ha : a ∈ e)
    (hb : b ∈ f) (h : a = b ∨ G.Adj a b) : Conf G e f := by
  refine ⟨hne, fun hsi => ?_⟩
  obtain ⟨h1, h2⟩ := hsi a ha b hb
  rcases h with h | h
  · exact h1 h
  · exact h2 h

lemma Conf.mono {G G' : SimpleGraph V} (hle : G ≤ G') {e f : Sym2 V} (h : Conf G e f) :
    Conf G' e f := by
  obtain ⟨a, ha, b, hb, hab⟩ := conf_elim h
  refine conf_intro h.1 ha hb ?_
  rcases hab with hab | hab
  · exact Or.inl hab
  · exact Or.inr (hle hab)

namespace CycleSetup

variable {G} {n : ℕ} (S : CycleSetup G n)

/-- `vᵢ` equal or adjacent to `vⱼ` forces `j ∈ {i, i ± 1}`. -/
lemma v_near {i j : ZMod n} (h : S.v i = S.v j ∨ G.Adj (S.v i) (S.v j)) :
    j = i ∨ j = i + 1 ∨ j = i - 1 := by
  rcases h with h | h
  · exact Or.inl (S.v_inj h).symm
  · rcases (S.adj_v_iff i (S.v j)).1 h with h | h | h
    · exact Or.inr (Or.inr (S.v_inj h))
    · exact Or.inr (Or.inl (S.v_inj h))
    · exact absurd h.symm (S.u_ne_v i j)

/-- `vᵢ` equal or adjacent to `uⱼ` forces `j = i` (pendant vertices distinct). -/
lemma v_near_u (hinj : Function.Injective S.u) {i j : ZMod n}
    (h : S.v i = S.u j ∨ G.Adj (S.v i) (S.u j)) : j = i := by
  rcases h with h | h
  · exact absurd h.symm (S.u_ne_v j i)
  · rcases (S.adj_v_iff i (S.u j)).1 h with h | h | h
    · exact absurd h (S.u_ne_v j _)
    · exact absurd h (S.u_ne_v j _)
    · exact hinj h

lemma E_inj' {i j : ZMod n} (h : S.E i = S.E j) : i = j := by
  have h' : s(S.v i, S.v (i + 1)) = s(S.v j, S.v (j + 1)) := congrArg Subtype.val h
  rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact S.v_inj h1
  · exfalso
    have e1 : i = j + 1 := S.v_inj h1
    apply S.v_pred_ne_succ (j + 1)
    rw [add_sub_cancel_right, ← e1, h2]

lemma E_ne' {i j : ZMod n} (h : i ≠ j) : S.E i ≠ S.E j := fun h' => h (S.E_inj' h')

/-- Neighbouring cycle edges: `eᵢ`, `eⱼ` are neighbours only for `j ∈ {i ± 1, i ± 2}`. -/
lemma conf_E_E {i j : ZMod n} (h : Conf G (S.E i).1 (S.E j).1) :
    j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2 := by
  have hij : i ≠ j := fun hij => h.1 (by rw [hij])
  obtain ⟨a, ha, b, hb, hab⟩ := conf_elim h
  rw [E_val, Sym2.mem_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases S.v_near hab with h | h | h
    · exact absurd h.symm hij
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases S.v_near hab with h | h | h
    · right; left; rw [eq_sub_of_add_eq h]
    · exact absurd (add_right_cancel h).symm hij
    · right; right; right; rw [eq_sub_of_add_eq h]; ring
  · rcases S.v_near hab with h | h | h
    · exact Or.inl h
    · right; right; left; rw [h]; ring
    · exact absurd (by rw [h]; ring) hij
  · rcases S.v_near hab with h | h | h
    · exact absurd (add_right_cancel h).symm hij
    · exact Or.inl (add_right_cancel h)
    · right; left; rw [eq_sub_of_add_eq h]; ring

/-- A cycle edge `eᵢ` and a pendant edge `fⱼ` are neighbours only for `j ∈ {i - 1, i, i + 1, i + 2}`. -/
lemma conf_E_P (hinj : Function.Injective S.u) {i j : ZMod n}
    (h : Conf G (S.E i).1 (S.P j).1) :
    j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := conf_elim h
  rw [E_val, Sym2.mem_iff] at ha
  rw [P_val, Sym2.mem_iff] at hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases S.v_near hab with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
  · exact Or.inr (Or.inl (S.v_near_u hinj hab))
  · rcases S.v_near hab with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · right; right; right; rw [h]; ring
    · right; left; rw [h]; ring
  · exact Or.inr (Or.inr (Or.inl (S.v_near_u hinj hab)))

/-- Two pendant edges `fᵢ`, `fⱼ` are neighbours only for `j = i ± 1` or `uᵢuⱼ ∈ E`. -/
lemma conf_P_P (hinj : Function.Injective S.u) {i j : ZMod n}
    (h : Conf G (S.P i).1 (S.P j).1) :
    j = i + 1 ∨ j = i - 1 ∨ G.Adj (S.u i) (S.u j) := by
  have hij : i ≠ j := fun hij => h.1 (by rw [hij])
  obtain ⟨a, ha, b, hb, hab⟩ := conf_elim h
  rw [P_val, Sym2.mem_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rcases S.v_near hab with h | h | h
    · exact absurd h.symm hij
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact absurd (S.v_near_u hinj hab).symm hij
  · rcases hab with h | h
    · exact absurd (S.v_near_u hinj (Or.inl h.symm)) hij
    · exact absurd (S.v_near_u hinj (Or.inr h.symm)) hij
  · rcases hab with h | h
    · exact absurd (hinj h) hij
    · exact Or.inr (Or.inr h)

/-- An `F`-edge through `uᵢ` is `fᵢ`. -/
lemma eq_v_of_mem_cycF (hinj : Function.Injective S.u) {i : ZMod n} {b : V}
    (h : s(S.u i, b) ∈ cycF G S) : b = S.v i := by
  rcases S.mem_cycF_iff.1 h with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases Sym2.eq_iff.1 hk with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1.symm (S.u_ne_v i k)
    · exact absurd h2.symm (S.u_ne_v i _)
  · rcases Sym2.eq_iff.1 hk with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact absurd h1.symm (S.u_ne_v i k)
    · rw [← h1, hinj h2]

end CycleSetup

/- ### HHT p. 157: the graph `G' = (G - H) + u₁u₃ + u₂u₄`, coloured by the induction hypothesis -/

lemma natCast_ne_zero_of_lt {n k : ℕ} (hk : 0 < k) (hkn : k < n) : (k : ZMod n) ≠ 0 := by
  intro h
  have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k n).1 h)
  omega

lemma zmod_natCast_ne {n a b : ℕ} (hab : a < b) (hbn : b < n) : (a : ZMod n) ≠ (b : ZMod n) := by
  intro h
  apply natCast_ne_zero_of_lt (n := n) (k := b - a) (by omega) (by omega)
  rw [Nat.cast_sub hab.le, h, sub_self]

namespace CycleSetup

variable {G} {n : ℕ} (S : CycleSetup G n)

/-- The two non-edges `g₁ = u₁u₃`, `g₂ = u₂u₄` added to `G - H`. -/
def gset : Set (Sym2 V) := {s(S.u 1, S.u 3), s(S.u 2, S.u 4)}

/-- HHT's `G'`. -/
def G' : SimpleGraph V := G.deleteEdges (cycF G S) ⊔ fromEdgeSet (gset S)

lemma mem_gset_iff {e : Sym2 V} : e ∈ gset S ↔ e = s(S.u 1, S.u 3) ∨ e = s(S.u 2, S.u 4) := by
  simp [gset]

lemma G'_adj {x y : V} : (G' S).Adj x y ↔
    (G.Adj x y ∧ s(x, y) ∉ cycF G S) ∨ (s(x, y) ∈ gset S ∧ x ≠ y) := by
  rw [G', sup_adj, deleteEdges_adj, fromEdgeSet_adj]

lemma deleteEdges_le_G' : G.deleteEdges (cycF G S) ≤ G' S := le_sup_left

lemma mem_edgeSet_G' {e : Sym2 V} (he : e ∈ G.edgeSet) (hF : e ∉ cycF G S) :
    e ∈ (G' S).edgeSet := by
  rw [G', edgeSet_sup]
  exact Or.inl (mem_edgeSet_deleteEdges.2 ⟨he, hF⟩)

lemma edgeSet_G'_subset : (G' S).edgeSet ⊆ (G.edgeSet \ cycF G S) ∪ gset S := by
  rw [G', edgeSet_sup, edgeSet_deleteEdges, edgeSet_fromEdgeSet]
  exact Set.union_subset_union_right _ Set.diff_subset

/-- `G'` has fewer edges than `G`: at least the three cycle edges `e₀, e₁, e₂` are removed and
only two edges are added. -/
lemma ncard_G'_lt : (G' S).edgeSet.ncard < G.edgeSet.ncard := by
  have h3 := S.three_le
  have h1 : (G' S).edgeSet.ncard ≤ (G.edgeSet \ cycF G S).ncard + 2 := by
    refine (Set.ncard_le_ncard (S.edgeSet_G'_subset) (Set.toFinite _)).trans ?_
    refine (Set.ncard_union_le _ _).trans ?_
    have : (gset S).ncard ≤ 2 := by
      unfold gset
      exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    omega
  have h2 : (G.edgeSet ∩ cycF G S).ncard + (G.edgeSet \ cycF G S).ncard = G.edgeSet.ncard :=
    Set.ncard_inter_add_ncard_diff_eq_ncard _ _ (Set.toFinite _)
  have h4 : 3 ≤ (G.edgeSet ∩ cycF G S).ncard := by
    have hsub : ({(S.E 0).1, (S.E 1).1, (S.E 2).1} : Set (Sym2 V)) ⊆ G.edgeSet ∩ cycF G S := by
      intro e he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨(S.E 0).2, S.e_mem_cycF 0⟩
      · exact ⟨(S.E 1).2, S.e_mem_cycF 1⟩
      · exact ⟨(S.E 2).2, S.e_mem_cycF 2⟩
    refine le_trans ?_ (Set.ncard_le_ncard hsub (Set.toFinite _))
    have hne : ∀ a b : ZMod n, a ≠ b → (S.E a).1 ≠ (S.E b).1 :=
      fun a b hab h => S.E_ne' hab (Subtype.ext h)
    have h01 : (0 : ZMod n) ≠ 1 := by
      have := zmod_natCast_ne (n := n) (a := 0) (b := 1) (by norm_num) (by omega)
      exact_mod_cast this
    have h02 : (0 : ZMod n) ≠ 2 := by
      have := zmod_natCast_ne (n := n) (a := 0) (b := 2) (by norm_num) (by omega)
      exact_mod_cast this
    have h12 : (1 : ZMod n) ≠ 2 := by
      have := zmod_natCast_ne (n := n) (a := 1) (b := 2) (by norm_num) (by omega)
      exact_mod_cast this
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp only [Set.mem_singleton_iff]
      exact hne 1 2 h12
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hne 0 1 h01, hne 0 2 h02⟩
  omega

/-- The new neighbours of `x` in `G'`. -/
noncomputable def gnb (x : V) : Finset V := univ.filter fun y => s(x, y) ∈ gset S ∧ x ≠ y

lemma neighborFinset_G'_subset (x : V) :
    (G' S).neighborFinset x ⊆ G.neighborFinset x ∪ gnb S x := by
  intro y hy
  rw [mem_neighborFinset, G'_adj] at hy
  rcases hy with ⟨h, -⟩ | h
  · exact mem_union_left _ ((G.mem_neighborFinset _ _).2 h)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)

lemma neighborFinset_G'_subset_u (i : ZMod n) :
    (G' S).neighborFinset (S.u i) ⊆ (G.neighborFinset (S.u i)).erase (S.v i) ∪ gnb S (S.u i) := by
  intro y hy
  rw [mem_neighborFinset, G'_adj] at hy
  rcases hy with ⟨h, hF⟩ | h
  · refine mem_union_left _ (mem_erase.2 ⟨?_, (G.mem_neighborFinset _ _).2 h⟩)
    rintro rfl
    apply hF
    rw [Sym2.eq_swap]
    exact S.f_mem_cycF i
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)

/-- The pendant vertices `u₁, u₂, u₃, u₄` are pairwise distinct (`n ≥ 5`). -/
lemma u_distinct (hinj : Function.Injective S.u) (h5 : 5 ≤ n) :
    S.u 1 ≠ S.u 2 ∧ S.u 1 ≠ S.u 3 ∧ S.u 1 ≠ S.u 4 ∧ S.u 2 ≠ S.u 3 ∧ S.u 2 ≠ S.u 4 ∧
      S.u 3 ≠ S.u 4 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have := hinj h
  · exact zmod_natCast_ne (n := n) (a := 1) (b := 2) (by norm_num) (by omega) (by exact_mod_cast this)
  · exact zmod_natCast_ne (n := n) (a := 1) (b := 3) (by norm_num) (by omega) (by exact_mod_cast this)
  · exact zmod_natCast_ne (n := n) (a := 1) (b := 4) (by norm_num) (by omega) (by exact_mod_cast this)
  · exact zmod_natCast_ne (n := n) (a := 2) (b := 3) (by norm_num) (by omega) (by exact_mod_cast this)
  · exact zmod_natCast_ne (n := n) (a := 2) (b := 4) (by norm_num) (by omega) (by exact_mod_cast this)
  · exact zmod_natCast_ne (n := n) (a := 3) (b := 4) (by norm_num) (by omega) (by exact_mod_cast this)

lemma eq_u_of_gnb_nonempty {x : V} (h : (gnb S x).Nonempty) : ∃ i, x = S.u i := by
  obtain ⟨y, hy⟩ := h
  rw [gnb, mem_filter, mem_gset_iff] at hy
  rcases hy.2.1 with h | h <;> rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact ⟨1, h1⟩
  · exact ⟨3, h1⟩
  · exact ⟨2, h1⟩
  · exact ⟨4, h1⟩

lemma card_gnb_le (hinj : Function.Injective S.u) (h5 : 5 ≤ n) (x : V) : (gnb S x).card ≤ 1 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := S.u_distinct hinj h5
  rw [card_le_one]
  intro a ha b hb
  rw [gnb, mem_filter, mem_gset_iff] at ha hb
  obtain ⟨-, ha, hxa⟩ := ha
  obtain ⟨-, hb, hxb⟩ := hb
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases Sym2.eq_iff.1 ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases Sym2.eq_iff.1 hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · rw [ha2, hb2]
  · exact absurd (ha2.trans hb1.symm).symm hxa
  · exact absurd (hb2.trans ha1.symm).symm hxb
  · rw [ha2, hb2]
  · exact absurd (ha1.symm.trans hb1) h12
  · exact absurd (ha1.symm.trans hb1) h14
  · exact absurd (ha1.symm.trans hb1).symm h23
  · exact absurd (ha1.symm.trans hb1) h34
  · exact absurd (hb1.symm.trans ha1) h12
  · exact absurd (hb1.symm.trans ha1).symm h23
  · exact absurd (hb1.symm.trans ha1) h14
  · exact absurd (hb1.symm.trans ha1) h34
  · rw [ha2, hb2]
  · exact absurd (ha2.trans hb1.symm).symm hxa
  · exact absurd (hb2.trans ha1.symm).symm hxb
  · rw [ha2, hb2]

lemma G'_degree_le (hdeg : ∀ x, G.degree x ≤ 3) (hinj : Function.Injective S.u) (h5 : 5 ≤ n)
    (x : V) : (G' S).degree x ≤ 3 := by
  rw [← card_neighborFinset_eq_degree]
  rcases (gnb S x).eq_empty_or_nonempty with hg | hg
  · refine (card_le_card (S.neighborFinset_G'_subset x)).trans ?_
    rw [hg, union_empty, card_neighborFinset_eq_degree]
    exact hdeg x
  · obtain ⟨i, rfl⟩ := S.eq_u_of_gnb_nonempty hg
    refine (card_le_card (S.neighborFinset_G'_subset_u i)).trans ?_
    refine (card_union_le _ _).trans ?_
    have h1 := S.card_gnb_le hinj h5 (S.u i)
    have h2 : ((G.neighborFinset (S.u i)).erase (S.v i)).card ≤ 2 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 (S.adj_vu i).symm),
        card_neighborFinset_eq_degree]
      have := hdeg (S.u i)
      omega
    omega

/-- A strong colouring of `G'` transported to the edges of `G` (`0` on `F`). -/
noncomputable def c₀of (c' : (G' S).edgeSet → Fin 10) : G.edgeSet → Fin 10 :=
  fun e => if h : e.1 ∈ (G' S).edgeSet then c' ⟨e.1, h⟩ else 0

lemma c₀of_eq (c' : (G' S).edgeSet → Fin 10) {e : G.edgeSet} (he : e.1 ∉ cycF G S) :
    c₀of S c' e = c' ⟨e.1, S.mem_edgeSet_G' e.2 he⟩ := by
  unfold c₀of
  rw [dif_pos (S.mem_edgeSet_G' e.2 he)]

lemma conf_G'_of_conf {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet)
    (heF : e ∉ cycF G S) (hfF : f ∉ cycF G S) (h : Conf G e f) : Conf (G' S) e f :=
  Conf.mono (S.deleteEdges_le_G') ((conf_deleteEdges (S.join e f he hf heF hfF)).2 h)

lemma c₀of_conf (c' : (G' S).edgeSet → Fin 10) (hc' : (G' S).IsStrongEdgeColoring c') :
    ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 →
      c₀of S c' e ≠ c₀of S c' f := by
  intro e f he hf hef
  rw [S.c₀of_eq c' he, S.c₀of_eq c' hf]
  exact (isStrongEdgeColoring_iff c').1 hc' _ _ (S.conf_G'_of_conf e.2 f.2 he hf hef)

/-- HHT p. 157: the colours at `uᵢ` and at `uⱼ` are disjoint when `uᵢuⱼ` is one of the added
edges. -/
lemma disjoint_Cu_of_gset (c' : (G' S).edgeSet → Fin 10) (hc' : (G' S).IsStrongEdgeColoring c')
    {i j : ZMod n} (hg : s(S.u i, S.u j) ∈ gset S) (hne : S.u i ≠ S.u j)
    (hadj : ¬ G.Adj (S.u i) (S.u j)) :
    Disjoint (Cu G (cycF G S) (c₀of S c') (S.u i)) (Cu G (cycF G S) (c₀of S c') (S.u j)) := by
  rw [Finset.disjoint_left]
  intro γ hi hj
  rw [Cu, mem_image] at hi hj
  obtain ⟨e, he, rfl⟩ := hi
  obtain ⟨f, hf, hef⟩ := hj
  rw [mem_filter] at he hf
  obtain ⟨-, heF, hie⟩ := he
  obtain ⟨-, hfF, hjf⟩ := hf
  rw [S.c₀of_eq c' heF, S.c₀of_eq c' hfF] at hef
  have hne' : e.1 ≠ f.1 := by
    intro h
    rw [h] at hie
    have := (Sym2.mem_and_mem_iff hne).1 ⟨hie, hjf⟩
    exact hadj (G.mem_edgeSet.1 (this ▸ f.2))
  exact (isStrongEdgeColoring_iff c').1 hc' _ _
    (conf_intro hne' hie hjf (Or.inr ((S.G'_adj).2 (Or.inr ⟨hg, hne⟩)))) hef.symm

lemma gset_mem_edgeSet_G' {i j : ZMod n} (hg : s(S.u i, S.u j) ∈ gset S) (hne : S.u i ≠ S.u j) :
    s(S.u i, S.u j) ∈ (G' S).edgeSet := by
  rw [mem_edgeSet, G'_adj]
  exact Or.inr ⟨hg, hne⟩

/-- HHT p. 157: the colour of the added edge `uᵢuⱼ` is available for `fₖ` when `uₖ ∈ {uᵢ, uⱼ}`
("`ψ₀'(gᵢ) ∈ S'(fᵢ) ∩ S'(fᵢ₊₂)`"). -/
lemma gset_colour_avail (hinj : Function.Injective S.u) (c' : (G' S).edgeSet → Fin 10)
    (hc' : (G' S).IsStrongEdgeColoring c') {i j : ZMod n} (hg : s(S.u i, S.u j) ∈ gset S)
    (hne : S.u i ≠ S.u j) (hadj : ¬ G.Adj (S.u i) (S.u j)) {k : ZMod n}
    (hk : S.u k ∈ s(S.u i, S.u j)) :
    c' ⟨s(S.u i, S.u j), S.gset_mem_edgeSet_G' hg hne⟩ ∈
      avail G (cycF G S) (c₀of S c') (S.P k).1 := by
  rw [avail, mem_sdiff]
  refine ⟨mem_univ _, ?_⟩
  rw [forb, mem_image]
  rintro ⟨f, hf, hfc⟩
  rw [mem_filter] at hf
  obtain ⟨-, hfF, hconf⟩ := hf
  rw [S.c₀of_eq c' hfF] at hfc
  have hgf : s(S.u i, S.u j) ≠ f.1 := fun h => hadj (G.mem_edgeSet.1 (h ▸ f.2))
  refine (isStrongEdgeColoring_iff c').1 hc' ⟨_, S.gset_mem_edgeSet_G' hg hne⟩
    ⟨f.1, S.mem_edgeSet_G' f.2 hfF⟩ ?_ hfc.symm
  obtain ⟨a, ha, b, hb, hab⟩ := conf_elim hconf
  rw [P_val, Sym2.mem_iff] at ha
  rcases ha with rfl | rfl
  · have hbu : b = S.u k := by
      rcases hab with h | h
      · exact absurd (by rw [h]; exact hb) (S.v_notMem (i := k) f.2 hfF)
      · exact S.eq_u_of_adj k f.2 hfF hb h
    exact conf_intro hgf hk (by rw [← hbu]; exact hb) (Or.inl rfl)
  · rcases hab with h | h
    · exact conf_intro hgf hk (by rw [h]; exact hb) (Or.inl rfl)
    · have hbv : b ≠ S.v k := fun hbv =>
        S.v_notMem (i := k) f.2 hfF (by rw [← hbv]; exact hb)
      have hG' : (G' S).Adj (S.u k) b :=
        (S.G'_adj).2 (Or.inl ⟨h, fun hc => hbv (S.eq_v_of_mem_cycF hinj hc)⟩)
      exact conf_intro hgf hk hb (Or.inr hG')

/-- HHT p. 157, assembled: for `n ≥ 5` with `u₁u₃, u₂u₄ ∉ E`, the induction hypothesis colours
`G'`, giving a colouring `c₀` of `G - H` (transported to `G`) such that the colours at `u₁`, `u₃`
(resp. `u₂`, `u₄`) are disjoint and `f₁, f₃` (resp. `f₂, f₄`) have a common available colour. -/
theorem exists_c₀_G' (hdeg : ∀ x, G.degree x ≤ 3) (h5 : 5 ≤ n) (hinj : Function.Injective S.u)
    (h13 : ¬ G.Adj (S.u 1) (S.u 3)) (h24 : ¬ G.Adj (S.u 2) (S.u 4))
    (ih : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard →
      (∀ x, G'.degree x ≤ 3) → ∃ c : G'.edgeSet → Fin 10, G'.IsStrongEdgeColoring c) :
    ∃ c₀ : G.edgeSet → Fin 10,
      (∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f) ∧
      Disjoint (Cu G (cycF G S) c₀ (S.u 1)) (Cu G (cycF G S) c₀ (S.u 3)) ∧
      Disjoint (Cu G (cycF G S) c₀ (S.u 2)) (Cu G (cycF G S) c₀ (S.u 4)) ∧
      (∃ γ, γ ∈ avail G (cycF G S) c₀ (S.P 1).1 ∧ γ ∈ avail G (cycF G S) c₀ (S.P 3).1) ∧
      (∃ γ, γ ∈ avail G (cycF G S) c₀ (S.P 2).1 ∧ γ ∈ avail G (cycF G S) c₀ (S.P 4).1) := by
  obtain ⟨-, h13', -, -, h24', -⟩ := S.u_distinct hinj h5
  obtain ⟨c', hc'⟩ := ih (G' S) S.ncard_G'_lt (S.G'_degree_le hdeg hinj h5)
  have hg1 : s(S.u 1, S.u 3) ∈ gset S := (S.mem_gset_iff).2 (Or.inl rfl)
  have hg2 : s(S.u 2, S.u 4) ∈ gset S := (S.mem_gset_iff).2 (Or.inr rfl)
  refine ⟨c₀of S c', S.c₀of_conf c' hc', S.disjoint_Cu_of_gset c' hc' hg1 h13' h13,
    S.disjoint_Cu_of_gset c' hc' hg2 h24' h24,
    ⟨c' ⟨s(S.u 1, S.u 3), S.gset_mem_edgeSet_G' hg1 h13'⟩, ?_, ?_⟩,
    ⟨c' ⟨s(S.u 2, S.u 4), S.gset_mem_edgeSet_G' hg2 h24'⟩, ?_, ?_⟩⟩
  · exact S.gset_colour_avail hinj c' hc' hg1 h13' h13 (Sym2.mem_mk_left _ _)
  · exact S.gset_colour_avail hinj c' hc' hg1 h13' h13 (Sym2.mem_mk_right _ _)
  · exact S.gset_colour_avail hinj c' hc' hg2 h24' h24 (Sym2.mem_mk_left _ _)
  · exact S.gset_colour_avail hinj c' hc' hg2 h24' h24 (Sym2.mem_mk_right _ _)

end CycleSetup

/- ### The list-colouring problem for `H` (HHT pp. 157–159), stated abstractly -/

/-- The edges of `H`: `Sum.inl i = eᵢ = vᵢvᵢ₊₁`, `Sum.inr i = fᵢ = vᵢuᵢ`. -/
abbrev HEdge (n : ℕ) := ZMod n ⊕ ZMod n

/- ### First Fit (HHT p. 153, used in Lemma 2) -/

section FirstFit

variable {X : Type*}

/-- HHT's First Fit algorithm, abstractly: colour the entries of a duplicate-free list `l` in
order; if every entry has more list colours than conflicting earlier entries, the result is a
proper list colouring of the entries of `l`. -/
theorem first_fit (R : X → X → Prop) :
    ∀ (l : List X), l.Nodup → ∀ (L : X → Finset (Fin 10)),
      (∀ k (hk : k < l.length), ((l.take k).filter (fun y => R y l[k])).length < (L l[k]).card) →
      ∃ ψ : X → Fin 10, (∀ x ∈ l, ψ x ∈ L x) ∧
        ∀ i j (hi : i < l.length) (hj : j < l.length), j < i → R l[j] l[i] → ψ l[i] ≠ ψ l[j] := by
  intro l
  induction l with
  | nil =>
    intro _ L _
    exact ⟨fun _ => 0, fun x hx => absurd hx (List.not_mem_nil), fun i j hi _ _ _ => absurd hi (by simp)⟩
  | cons x l ih =>
    intro hnd L h
    rw [List.nodup_cons] at hnd
    obtain ⟨hxl, hnd⟩ := hnd
    -- the colour of `x`
    have h0 := h 0 (by simp)
    simp only [List.take_zero, List.filter_nil, List.length_nil, List.getElem_cons_zero] at h0
    obtain ⟨c, hc⟩ := card_pos.1 h0
    -- the reduced lists for the rest
    let L' : X → Finset (Fin 10) := fun y => if R x y then (L y).erase c else L y
    have hL' : ∀ y, L' y ⊆ L y := by
      intro y
      simp only [L']
      split_ifs
      · exact erase_subset _ _
      · exact subset_refl _
    have h' : ∀ k (hk : k < l.length),
        ((l.take k).filter (fun y => R y l[k])).length < (L' l[k]).card := by
      intro k hk
      have := h (k + 1) (by simp; omega)
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.filter_cons] at this
      simp only [L']
      split_ifs with hR
      · simp only [hR, decide_true, ite_true, List.length_cons] at this
        have := pred_card_le_card_erase (s := L l[k]) (a := c)
        omega
      · simp only [hR, decide_false, Bool.false_eq_true, ite_false] at this
        exact this
    obtain ⟨ψ, hψ₁, hψ₂⟩ := ih hnd L' h'
    refine ⟨fun y => if y = x then c else ψ y, ?_, ?_⟩
    · intro y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · simp only [if_pos rfl]
        exact hc
      · have hyx : y ≠ x := fun h => hxl (h ▸ hy)
        simp only [if_neg hyx]
        exact hL' y (hψ₁ y hy)
    · intro i j hi hj hji hR
      cases j with
      | zero =>
        cases i with
        | zero => omega
        | succ i =>
          have hi' : i < l.length := by simpa using hi
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hR ⊢
          have hmem : l[i] ∈ l := List.getElem_mem hi'
          have hne : l[i] ≠ x := fun h => hxl (h ▸ hmem)
          show (if l[i] = x then c else ψ l[i]) ≠ (if True then c else ψ x)
          rw [if_neg hne, if_pos trivial]
          have := hψ₁ l[i] hmem
          simp only [L', if_pos hR] at this
          exact ne_of_mem_erase this
      | succ j =>
        cases i with
        | zero => omega
        | succ i =>
          have hi' : i < l.length := by simpa using hi
          have hj' : j < l.length := by simpa using hj
          simp only [List.getElem_cons_succ] at hR ⊢
          have hne1 : l[i] ≠ x := fun h => hxl (h ▸ List.getElem_mem hi')
          have hne2 : l[j] ≠ x := fun h => hxl (h ▸ List.getElem_mem hj')
          show (if l[i] = x then c else ψ l[i]) ≠ (if l[j] = x then c else ψ l[j])
          rw [if_neg hne1, if_neg hne2]
          exact hψ₂ i j hi' hj' (by omega) hR

end FirstFit

/- ### HHT Lemma 2, case (5b) (p. 154), with a corrected induction -/

section Lemma2

/-- Two nonempty sets whose union has at least two elements have distinct representatives. -/
lemma sdr2 {C D : Finset (Fin 10)} (hC : C.Nonempty) (hD : D.Nonempty)
    (hCD : 2 ≤ (C ∪ D).card) : ∃ γ ∈ C, ∃ δ ∈ D, γ ≠ δ := by
  by_cases h : ∃ δ ∈ D, δ ∉ C
  · obtain ⟨δ, hδ, hδC⟩ := h
    obtain ⟨γ, hγ⟩ := hC
    exact ⟨γ, hγ, δ, hδ, fun h => hδC (h ▸ hγ)⟩
  · push_neg at h
    have hsub : D ⊆ C := h
    rw [union_eq_left.2 hsub] at hCD
    obtain ⟨δ, hδ⟩ := hD
    obtain ⟨γ, hγ⟩ : (C.erase δ).Nonempty := by
      rw [← card_pos, card_erase_of_mem (hsub hδ)]; omega
    exact ⟨γ, mem_of_mem_erase hγ, δ, hδ, ne_of_mem_erase hγ⟩

/-- Choose `α ∈ A`, `β ∈ B` distinct with `{α, β} ≠ X`; possible unless `B = X` is a pair. -/
lemma pick_pair {A B X : Finset (Fin 10)} (hA : A.Nonempty) (hB : 2 ≤ B.card)
    (hBX : B.card ≤ 2 → B ≠ X) :
    ∃ α ∈ A, ∃ β ∈ B, α ≠ β ∧ ({α, β} : Finset (Fin 10)) ≠ X := by
  obtain ⟨α, hα⟩ := hA
  have hBe : 1 ≤ (B.erase α).card := by
    have := pred_card_le_card_erase (s := B) (a := α); omega
  by_cases h : ∃ β ∈ B.erase α, β ∉ X
  · obtain ⟨β, hβ, hβX⟩ := h
    refine ⟨α, hα, β, mem_of_mem_erase hβ, (ne_of_mem_erase hβ).symm, fun hX => hβX ?_⟩
    rw [← hX]; simp
  · push_neg at h
    obtain ⟨β, hβ⟩ : (B.erase α).Nonempty := card_pos.1 hBe
    refine ⟨α, hα, β, mem_of_mem_erase hβ, (ne_of_mem_erase hβ).symm, fun hX => ?_⟩
    by_cases h2 : 2 ≤ (B.erase α).card
    · have hsub : B.erase α ⊆ {β} := by
        intro x hx
        have hxX := h x hx
        rw [← hX, mem_insert, mem_singleton] at hxX
        rcases hxX with rfl | rfl
        · exact absurd hx (notMem_erase x B)
        · exact mem_singleton_self _
      have := card_le_card hsub
      simp at this; omega
    · push_neg at h2
      have hαB : α ∈ B := by
        by_contra hαB
        rw [erase_eq_of_notMem hαB] at h2; omega
      have hcard : B.card = 2 := by
        rw [card_erase_of_mem hαB] at h2 hBe; omega
      apply hBX (by omega)
      rw [← hX]
      have h1 : B.erase α = {β} := by
        apply eq_singleton_iff_unique_mem.2 ⟨hβ, fun x hx => ?_⟩
        have : (B.erase α).card = 1 := by rw [card_erase_of_mem hαB, hcard]
        exact card_le_one.1 this.le x hx β hβ
      rw [← insert_erase hαB, h1]

/-- The first-column version: `|A ∪ B| ≥ 3` suffices (HHT's base case `n = 3`). -/
lemma pick_pair' {A B X : Finset (Fin 10)} (hA : A.Nonempty) (hB : 2 ≤ B.card)
    (hab : 3 ≤ (A ∪ B).card) :
    ∃ α ∈ A, ∃ β ∈ B, α ≠ β ∧ ({α, β} : Finset (Fin 10)) ≠ X := by
  have hpair : ∀ α β : Fin 10, ({α, β} : Finset (Fin 10)).card ≤ 2 := fun α β => card_le_two
  by_cases hX : 3 ≤ X.card
  · obtain ⟨α, hα⟩ := hA
    obtain ⟨β, hβ⟩ : (B.erase α).Nonempty := by
      rw [← card_pos]; have := pred_card_le_card_erase (s := B) (a := α); omega
    exact ⟨α, hα, β, mem_of_mem_erase hβ, (ne_of_mem_erase hβ).symm,
      fun h => by have := hpair α β; rw [h] at this; omega⟩
  · by_cases h : ∃ α ∈ A, α ∉ X
    · obtain ⟨α, hα, hαX⟩ := h
      obtain ⟨β, hβ⟩ : (B.erase α).Nonempty := by
        rw [← card_pos]; have := pred_card_le_card_erase (s := B) (a := α); omega
      exact ⟨α, hα, β, mem_of_mem_erase hβ, (ne_of_mem_erase hβ).symm,
        fun h => hαX (h ▸ mem_insert_self α {β})⟩
    · push_neg at h
      obtain ⟨β, hβ, hβX⟩ : ∃ β ∈ B, β ∉ X := by
        by_contra h'
        push_neg at h'
        have := card_le_card (union_subset h h'); omega
      obtain ⟨α, hα⟩ := hA
      refine ⟨α, hα, β, hβ, fun hαβ => hβX (hαβ ▸ h α hα), fun h' => hβX ?_⟩
      rw [← h']; simp

/-- The invariant behind HHT Lemma 2 (5b): on the caterpillar `Tₖ` with lists `a i` (`eᵢ`),
`b i` (`fᵢ`) of sizes `≥ 1, 2 | 3, 4 | 5, 4 | … | 5, 4` and `|a 1 ∪ b 1| ≥ 3`, there is a proper
list colouring whose last column `{ψ(eₖ), ψ(fₖ)}` avoids any prescribed set `X`. Induction on
`k`, removing the *last* column: the forbidden set passed down is `b (k+1) \ X`. -/
theorem lemma2_core (k : ℕ) (hk : 1 ≤ k) (a b : ℕ → Finset (Fin 10))
    (ha1 : 1 ≤ (a 1).card) (hb1 : 2 ≤ (b 1).card) (ha2 : 3 ≤ (a 2).card)
    (ha : ∀ i, 3 ≤ i → i ≤ k → 5 ≤ (a i).card)
    (hb : ∀ i, 2 ≤ i → i ≤ k → 4 ≤ (b i).card)
    (hab : 3 ≤ (a 1 ∪ b 1).card) (X : Finset (Fin 10)) :
    ∃ φ χ : ℕ → Fin 10, (∀ i, 1 ≤ i → i ≤ k → φ i ∈ a i ∧ χ i ∈ b i) ∧
      (∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → i ≤ j + 2 → j ≤ i + 2 → φ i ≠ φ j) ∧
      (∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≤ j + 2 → j ≤ i + 1 → φ i ≠ χ j) ∧
      (∀ i, 1 ≤ i → i < k → χ i ≠ χ (i + 1)) ∧
      ({φ k, χ k} : Finset (Fin 10)) ≠ X := by
  induction k, hk using Nat.le_induction generalizing X with
  | base =>
    obtain ⟨α, hα, β, hβ, hαβ, hX⟩ := pick_pair' (X := X) (card_pos.1 ha1) hb1 hab
    refine ⟨fun _ => α, fun _ => β, ?_, ?_, ?_, ?_, hX⟩
    · intro i h1 hi
      obtain rfl : i = 1 := by omega
      exact ⟨hα, hβ⟩
    · intro i j h1i hi h1j hj hij; omega
    · intro i j _ _ _ _ _ _; exact hαβ
    · intro i h1 hi; omega
  | succ k hk ih =>
    obtain ⟨φ, χ, hmem, hφφ, hφχ, hχχ, hlast⟩ := ih (fun i h3 hik => ha i h3 (by omega))
      (fun i h2 hik => hb i h2 (by omega)) (b (k+1) \ X)
    obtain ⟨R, hRdef⟩ : ∃ R : Finset (Fin 10),
        R = {φ k, χ k} ∪ (if 2 ≤ k then {φ (k-1), χ (k-1)} else ∅) := ⟨_, rfl⟩
    have hRcard : R.card ≤ 4 ∧ (k = 1 → R.card ≤ 2) := by
      rw [hRdef]
      split_ifs with h2
      · refine ⟨?_, fun h => by omega⟩
        have := card_union_le ({φ k, χ k} : Finset (Fin 10)) {φ (k-1), χ (k-1)}
        have := card_le_two (a := φ k) (b := χ k)
        have := card_le_two (a := φ (k-1)) (b := χ (k-1))
        omega
      · rw [union_empty]
        exact ⟨(card_le_two).trans (by norm_num), fun _ => card_le_two⟩
    have hA : (a (k+1) \ R).Nonempty := by
      rw [← card_pos]
      have := le_card_sdiff R (a (k+1))
      rcases Nat.lt_or_ge k 2 with h | h
      · obtain rfl : k = 1 := by omega
        have := hRcard.2 rfl
        have h3 : 3 ≤ (a (1 + 1)).card := ha2
        omega
      · have := ha (k+1) (by omega) le_rfl
        omega
    obtain ⟨B, hBdef⟩ : ∃ B : Finset (Fin 10), B = ((b (k+1)).erase (φ k)).erase (χ k) :=
      ⟨_, rfl⟩
    have h4 := hb (k+1) (by omega) le_rfl
    have hB : 2 ≤ B.card := by
      rw [hBdef]
      have := pred_card_le_card_erase (s := b (k+1)) (a := φ k)
      have := pred_card_le_card_erase (s := (b (k+1)).erase (φ k)) (a := χ k)
      omega
    have hBX : B.card ≤ 2 → B ≠ X := by
      intro hc hBX
      have e1 := card_erase_eq_ite (s := b (k+1)) (a := φ k)
      have e2 := card_erase_eq_ite (s := (b (k+1)).erase (φ k)) (a := χ k)
      rw [← hBdef] at e2
      have hφ : φ k ∈ b (k+1) := by
        by_contra h; rw [if_neg h] at e1; split_ifs at e2 <;> omega
      have hχ : χ k ∈ (b (k+1)).erase (φ k) := by
        by_contra h; rw [if_neg h] at e2; rw [if_pos hφ] at e1; omega
      apply hlast
      rw [← hBX, hBdef, sdiff_erase (mem_of_mem_erase hχ), sdiff_erase_self hφ, pair_comm]
    obtain ⟨α, hαA, β, hβB, hαβ, hX⟩ := pick_pair hA hB hBX
    have hαa : α ∈ a (k+1) := (mem_sdiff.1 hαA).1
    have hαR : α ∉ R := (mem_sdiff.1 hαA).2
    have hαφk : α ≠ φ k := fun h => hαR (by rw [hRdef]; simp [h])
    have hαχk : α ≠ χ k := fun h => hαR (by rw [hRdef]; simp [h])
    have hαφk1 : 2 ≤ k → α ≠ φ (k-1) := fun h2 h => hαR (by rw [hRdef, if_pos h2]; simp [h])
    have hαχk1 : 2 ≤ k → α ≠ χ (k-1) := fun h2 h => hαR (by rw [hRdef, if_pos h2]; simp [h])
    rw [hBdef, mem_erase, mem_erase] at hβB
    obtain ⟨hβχ, hβφ, hβb⟩ := hβB
    refine ⟨fun i => if i = k+1 then α else φ i, fun i => if i = k+1 then β else χ i,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i h1 hi
      by_cases hik : i = k+1
      · subst hik; simp only [if_pos rfl]; exact ⟨hαa, hβb⟩
      · simp only [if_neg hik]; exact hmem i h1 (by omega)
    · intro i j h1i hi h1j hj hij hij2 hji2
      dsimp only
      split_ifs with hik hjk hjk
      · omega
      · rcases (by omega : j = k ∨ (j = k - 1 ∧ 2 ≤ k)) with rfl | ⟨rfl, h2⟩
        · exact hαφk
        · exact hαφk1 h2
      · rcases (by omega : i = k ∨ (i = k - 1 ∧ 2 ≤ k)) with rfl | ⟨rfl, h2⟩
        · exact hαφk.symm
        · exact (hαφk1 h2).symm
      · exact hφφ i j h1i (by omega) h1j (by omega) hij hij2 hji2
    · intro i j h1i hi h1j hj hij2 hji1
      dsimp only
      split_ifs with hik hjk hjk
      · exact hαβ
      · rcases (by omega : j = k ∨ (j = k - 1 ∧ 2 ≤ k)) with rfl | ⟨rfl, h2⟩
        · exact hαχk
        · exact hαχk1 h2
      · obtain rfl : i = k := by omega
        exact hβφ.symm
      · exact hφχ i j h1i (by omega) h1j (by omega) hij2 hji1
    · intro i h1 hi
      dsimp only
      split_ifs with hik hjk hjk
      · omega
      · omega
      · obtain rfl : i = k := by omega
        exact hβχ.symm
      · exact hχχ i h1 (by omega)
    · simpa using hX

/-- HHT Lemma 2, case (5b) (p. 154), on the caterpillar `Tₘ` with edges `eᵢ = vᵢ₋₁vᵢ` (list
`a i`) and `fᵢ = vᵢuᵢ` (list `b i`), `1 ≤ i ≤ m`: `|S(e₁)| ≥ 1`, `|S(e₂)| ≥ 3`, `|S(eᵢ)| ≥ 5`
(`i ≥ 3`), `|S(f₁)| ≥ 2`, `|S(fᵢ)| ≥ 4` (`2 ≤ i < m`), `|S(fₘ)| ≥ 3`, `|S(e₁) ∪ S(f₁)| ≥ 3`.
Conflicts: `eᵢ ~ eⱼ` (`0 < |i - j| ≤ 2`), `eᵢ ~ fⱼ` (`i - 2 ≤ j ≤ i + 1`), `fᵢ ~ fᵢ₊₁`.
HHT's induction step does not go through as written; instead `lemma2_core` colours the
columns `1..m-2` with `{ψ(eₘ₋₂), ψ(fₘ₋₂)} ≠ S(eₘ) ∖ S(fₘ)`, which is exactly what makes the last
two columns colourable (the only Hall obstruction for `eₘ₋₁, fₘ₋₁, eₘ, fₘ` is
`S'(eₘ) = S(fₘ)`, a 3-set). -/
theorem lemma2_5b (m : ℕ) (hm : 3 ≤ m) (a b : ℕ → Finset (Fin 10))
    (ha1 : 1 ≤ (a 1).card) (hb1 : 2 ≤ (b 1).card) (ha2 : 3 ≤ (a 2).card)
    (hb2 : 4 ≤ (b 2).card) (ha : ∀ i, 3 ≤ i → i ≤ m → 5 ≤ (a i).card)
    (hb : ∀ i, 2 ≤ i → i < m → 4 ≤ (b i).card) (hbm : 3 ≤ (b m).card)
    (hab : 3 ≤ (a 1 ∪ b 1).card) :
    ∃ φ χ : ℕ → Fin 10, (∀ i, 1 ≤ i → i ≤ m → φ i ∈ a i ∧ χ i ∈ b i) ∧
      (∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → i ≠ j → i ≤ j + 2 → j ≤ i + 2 → φ i ≠ φ j) ∧
      (∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → i ≤ j + 2 → j ≤ i + 1 → φ i ≠ χ j) ∧
      (∀ i, 1 ≤ i → i < m → χ i ≠ χ (i + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk : 1 ≤ k := by omega
  obtain ⟨φ, χ, hmem, hφφ, hφχ, hχχ, hlast⟩ := lemma2_core k hk a b ha1 hb1 ha2
    (fun i h3 hik => ha i h3 (by omega)) (fun i h2 hik => hb i h2 (by omega)) hab
    (a (k+2) \ b (k+2))
  -- residual lists of the last two columns
  obtain ⟨R, hRdef⟩ : ∃ R : Finset (Fin 10),
      R = {φ k, χ k} ∪ (if 2 ≤ k then {φ (k-1), χ (k-1)} else ∅) := ⟨_, rfl⟩
  have hRcard : R.card ≤ 4 ∧ (k = 1 → R.card ≤ 2) := by
    rw [hRdef]
    split_ifs with h2
    · refine ⟨?_, fun h => by omega⟩
      have := card_union_le ({φ k, χ k} : Finset (Fin 10)) {φ (k-1), χ (k-1)}
      have := card_le_two (a := φ k) (b := χ k)
      have := card_le_two (a := φ (k-1)) (b := χ (k-1))
      omega
    · rw [union_empty]
      exact ⟨(card_le_two).trans (by norm_num), fun _ => card_le_two⟩
  have hA : (a (k+1) \ R).Nonempty := by
    rw [← card_pos]
    have := le_card_sdiff R (a (k+1))
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      have := hRcard.2 rfl
      have h3 : 3 ≤ (a (1 + 1)).card := ha2
      omega
    · have := ha (k+1) (by omega) (by omega)
      omega
  obtain ⟨B, hBdef⟩ : ∃ B : Finset (Fin 10), B = ((b (k+1)).erase (φ k)).erase (χ k) :=
    ⟨_, rfl⟩
  have h4 := hb (k+1) (by omega) (by omega)
  have hB : 2 ≤ B.card := by
    rw [hBdef]
    have := pred_card_le_card_erase (s := b (k+1)) (a := φ k)
    have := pred_card_le_card_erase (s := (b (k+1)).erase (φ k)) (a := χ k)
    omega
  obtain ⟨C, hCdef⟩ : ∃ C : Finset (Fin 10), C = ((a (k+2)).erase (φ k)).erase (χ k) :=
    ⟨_, rfl⟩
  have h5 := ha (k+2) (by omega) le_rfl
  have hC : 3 ≤ C.card := by
    rw [hCdef]
    have := pred_card_le_card_erase (s := a (k+2)) (a := φ k)
    have := pred_card_le_card_erase (s := (a (k+2)).erase (φ k)) (a := χ k)
    omega
  -- the key consequence of `hlast`: the two last lists are not the same 3-set
  have hCD : 4 ≤ (C ∪ b (k+2)).card := by
    by_contra h
    push_neg at h
    have hC' : C = C ∪ b (k+2) := eq_of_subset_of_card_le subset_union_left (by omega)
    have hD' : b (k+2) = C ∪ b (k+2) := eq_of_subset_of_card_le subset_union_right (by omega)
    have hCD' : C = b (k+2) := hC'.trans hD'.symm
    have hCle : C.card ≤ (C ∪ b (k+2)).card := card_le_card subset_union_left
    have e1 := card_erase_eq_ite (s := a (k+2)) (a := φ k)
    have e2 := card_erase_eq_ite (s := (a (k+2)).erase (φ k)) (a := χ k)
    rw [← hCdef] at e2
    have hφ : φ k ∈ a (k+2) := by
      by_contra h; rw [if_neg h] at e1; split_ifs at e2 <;> omega
    have hχ : χ k ∈ (a (k+2)).erase (φ k) := by
      by_contra h; rw [if_neg h] at e2; rw [if_pos hφ] at e1; omega
    apply hlast
    rw [← hCD', hCdef, sdiff_erase (mem_of_mem_erase hχ), sdiff_erase_self hφ, pair_comm]
  obtain ⟨α, hαA⟩ := hA
  obtain ⟨β, hβ⟩ : (B.erase α).Nonempty := by
    rw [← card_pos]; have := pred_card_le_card_erase (s := B) (a := α); omega
  have hβα : β ≠ α := ne_of_mem_erase hβ
  have hβB := mem_of_mem_erase hβ
  rw [hBdef, mem_erase, mem_erase] at hβB
  obtain ⟨hβχ, hβφ, hβb⟩ := hβB
  have hC'ne : ((C.erase α).erase β).Nonempty := by
    rw [← card_pos]
    have := pred_card_le_card_erase (s := C) (a := α)
    have := pred_card_le_card_erase (s := C.erase α) (a := β)
    omega
  have hD'ne : (((b (k+2)).erase α).erase β).Nonempty := by
    rw [← card_pos]
    have := pred_card_le_card_erase (s := b (k+2)) (a := α)
    have := pred_card_le_card_erase (s := (b (k+2)).erase α) (a := β)
    omega
  have hCD' : 2 ≤ ((C.erase α).erase β ∪ ((b (k+2)).erase α).erase β).card := by
    have hsub : (C ∪ b (k+2)) \ {α, β} ⊆
        (C.erase α).erase β ∪ ((b (k+2)).erase α).erase β := by
      intro x hx
      simp only [mem_sdiff, mem_union, mem_erase, mem_insert, mem_singleton, not_or] at hx ⊢
      tauto
    have := card_le_card hsub
    have := le_card_sdiff ({α, β} : Finset (Fin 10)) (C ∪ b (k+2))
    have := card_le_two (a := α) (b := β)
    omega
  obtain ⟨γ, hγ, δ, hδ, hγδ⟩ := sdr2 hC'ne hD'ne hCD'
  rw [mem_erase, mem_erase, hCdef, mem_erase, mem_erase] at hγ
  obtain ⟨hγβ, hγα, hγχ, hγφ, hγa⟩ := hγ
  rw [mem_erase, mem_erase] at hδ
  obtain ⟨hδβ, hδα, hδb⟩ := hδ
  have hαa : α ∈ a (k+1) := (mem_sdiff.1 hαA).1
  have hαR : α ∉ R := (mem_sdiff.1 hαA).2
  have hαφk : α ≠ φ k := fun h => hαR (by rw [hRdef]; simp [h])
  have hαχk : α ≠ χ k := fun h => hαR (by rw [hRdef]; simp [h])
  have hαφk1 : 2 ≤ k → α ≠ φ (k-1) := fun h2 h => hαR (by rw [hRdef, if_pos h2]; simp [h])
  have hαχk1 : 2 ≤ k → α ≠ χ (k-1) := fun h2 h => hαR (by rw [hRdef, if_pos h2]; simp [h])
  refine ⟨fun i => if i = k+2 then γ else if i = k+1 then α else φ i,
    fun i => if i = k+2 then δ else if i = k+1 then β else χ i, ?_, ?_, ?_, ?_⟩
  · intro i h1 hi
    by_cases hi2 : i = k+2
    · subst hi2; simp only [if_pos rfl]; exact ⟨hγa, hδb⟩
    by_cases hi1 : i = k+1
    · subst hi1; simp only [if_neg hi2, if_pos rfl]; exact ⟨hαa, hβb⟩
    simp only [if_neg hi2, if_neg hi1]
    exact hmem i h1 (by omega)
  · intro i j h1i hi h1j hj hij hij2 hji2
    dsimp only
    split_ifs with hi2 hj2 hj1 hi1 hj2 hj1 hj2 hj1
    · omega
    · exact hγα
    · obtain rfl : j = k := by omega
      exact hγφ
    · exact hγα.symm
    · omega
    · rcases (by omega : j = k ∨ (j = k - 1 ∧ 2 ≤ k)) with rfl | ⟨rfl, h2⟩
      · exact hαφk
      · exact hαφk1 h2
    · obtain rfl : i = k := by omega
      exact hγφ.symm
    · rcases (by omega : i = k ∨ (i = k - 1 ∧ 2 ≤ k)) with rfl | ⟨rfl, h2⟩
      · exact hαφk.symm
      · exact (hαφk1 h2).symm
    · exact hφφ i j h1i (by omega) h1j (by omega) hij hij2 hji2
  · intro i j h1i hi h1j hj hij2 hji1
    dsimp only
    split_ifs with hi2 hj2 hj1 hi1 hj2 hj1 hj2 hj1
    · exact hγδ
    · exact hγβ
    · obtain rfl : j = k := by omega
      exact hγχ
    · exact hδα.symm
    · exact hβα.symm
    · rcases (by omega : j = k ∨ (j = k - 1 ∧ 2 ≤ k)) with rfl | ⟨rfl, h2⟩
      · exact hαχk
      · exact hαχk1 h2
    · omega
    · obtain rfl : i = k := by omega
      exact hβφ.symm
    · exact hφχ i j h1i (by omega) h1j (by omega) hij2 hji1
  · intro i h1 hi
    dsimp only
    split_ifs with hi2 hj2 hj1 hi1 hj2 hj1 hj2 hj1
    · omega
    · omega
    · omega
    · exact hδβ.symm
    · omega
    · omega
    · omega
    · obtain rfl : i = k := by omega
      exact hβχ.symm
    · exact hχχ i h1 (by omega)

/-- HHT Lemma 2, case (5a) (p. 154): lists of sizes `≥ 1, 2 | 3, 4 | 5, 4 | … | 5, 4` (the last
pendant list also `≥ 4`), no condition on `a 1 ∪ b 1`. First Fit column by column: `eₖ₊₁` has
at most four coloured neighbours (`eₖ, eₖ₋₁, fₖ, fₖ₋₁`; two when `k = 1`) and `fₖ₊₁` three
(`eₖ₊₁, eₖ, fₖ`). Same output format as `lemma2_5b`. -/
theorem lemma2_5a (m : ℕ) (hm : 1 ≤ m) (a b : ℕ → Finset (Fin 10))
    (ha1 : 1 ≤ (a 1).card) (hb1 : 2 ≤ (b 1).card) (ha2 : 2 ≤ m → 3 ≤ (a 2).card)
    (ha : ∀ i, 3 ≤ i → i ≤ m → 5 ≤ (a i).card)
    (hb : ∀ i, 2 ≤ i → i ≤ m → 4 ≤ (b i).card) :
    ∃ φ χ : ℕ → Fin 10, (∀ i, 1 ≤ i → i ≤ m → φ i ∈ a i ∧ χ i ∈ b i) ∧
      (∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → i ≠ j → i ≤ j + 2 → j ≤ i + 2 → φ i ≠ φ j) ∧
      (∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → i ≤ j + 2 → j ≤ i + 1 → φ i ≠ χ j) ∧
      (∀ i, 1 ≤ i → i < m → χ i ≠ χ (i + 1)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨α, hα⟩ := card_pos.1 ha1
    obtain ⟨β, hβ⟩ : ((b 1).erase α).Nonempty := by
      rw [← card_pos]; have := pred_card_le_card_erase (s := b 1) (a := α); omega
    refine ⟨fun _ => α, fun _ => β, ?_, ?_, ?_, ?_⟩
    · intro i h1 hi
      obtain rfl : i = 1 := by omega
      exact ⟨hα, mem_of_mem_erase hβ⟩
    · intro i j h1i hi h1j hj hij; omega
    · intro i j _ _ _ _ _ _; exact (ne_of_mem_erase hβ).symm
    · intro i h1 hi; omega
  | succ k hk ih =>
    obtain ⟨φ, χ, hmem, hφφ, hφχ, hχχ⟩ := ih (fun h => ha2 (by omega))
      (fun i h3 hik => ha i h3 (by omega)) (fun i h2 hik => hb i h2 (by omega))
    obtain ⟨R, hRdef⟩ : ∃ R : Finset (Fin 10),
        R = {φ k, χ k} ∪ (if 2 ≤ k then {φ (k-1), χ (k-1)} else ∅) := ⟨_, rfl⟩
    have hRcard : R.card ≤ 4 ∧ (k = 1 → R.card ≤ 2) := by
      rw [hRdef]
      split_ifs with h2
      · refine ⟨?_, fun h => by omega⟩
        have := card_union_le ({φ k, χ k} : Finset (Fin 10)) {φ (k-1), χ (k-1)}
        have := card_le_two (a := φ k) (b := χ k)
        have := card_le_two (a := φ (k-1)) (b := χ (k-1))
        omega
      · rw [union_empty]
        exact ⟨(card_le_two).trans (by norm_num), fun _ => card_le_two⟩
    have hA : (a (k+1) \ R).Nonempty := by
      rw [← card_pos]
      have := le_card_sdiff R (a (k+1))
      rcases Nat.lt_or_ge k 2 with h | h
      · obtain rfl : k = 1 := by omega
        have := hRcard.2 rfl
        have h3 : 3 ≤ (a (1 + 1)).card := ha2 (by omega)
        omega
      · have := ha (k+1) (by omega) le_rfl
        omega
    obtain ⟨α, hαA⟩ := hA
    have hαa : α ∈ a (k+1) := (mem_sdiff.1 hαA).1
    have hαR : α ∉ R := (mem_sdiff.1 hαA).2
    have hαφk : α ≠ φ k := fun h => hαR (by rw [hRdef]; simp [h])
    have hαχk : α ≠ χ k := fun h => hαR (by rw [hRdef]; simp [h])
    have hαφk1 : 2 ≤ k → α ≠ φ (k-1) := fun h2 h => hαR (by rw [hRdef, if_pos h2]; simp [h])
    have hαχk1 : 2 ≤ k → α ≠ χ (k-1) := fun h2 h => hαR (by rw [hRdef, if_pos h2]; simp [h])
    obtain ⟨β, hβ⟩ : ((((b (k+1)).erase α).erase (φ k)).erase (χ k)).Nonempty := by
      rw [← card_pos]
      have := hb (k+1) (by omega) le_rfl
      have := pred_card_le_card_erase (s := b (k+1)) (a := α)
      have := pred_card_le_card_erase (s := (b (k+1)).erase α) (a := φ k)
      have := pred_card_le_card_erase (s := ((b (k+1)).erase α).erase (φ k)) (a := χ k)
      omega
    rw [mem_erase, mem_erase, mem_erase] at hβ
    obtain ⟨hβχ, hβφ, hβα, hβb⟩ := hβ
    refine ⟨fun i => if i = k+1 then α else φ i, fun i => if i = k+1 then β else χ i,
      ?_, ?_, ?_, ?_⟩
    · intro i h1 hi
      by_cases hi1 : i = k+1
      · subst hi1; exact ⟨by simpa using hαa, by simpa using hβb⟩
      simp only [if_neg hi1]
      exact hmem i h1 (by omega)
    · intro i j h1i hi h1j hj hij hij2 hji2
      dsimp only
      split_ifs with hi1 hj1 hj1
      · omega
      · rcases (by omega : j = k ∨ (j = k - 1 ∧ 2 ≤ k)) with rfl | ⟨rfl, h2⟩
        · exact hαφk
        · exact hαφk1 h2
      · rcases (by omega : i = k ∨ (i = k - 1 ∧ 2 ≤ k)) with rfl | ⟨rfl, h2⟩
        · exact hαφk.symm
        · exact (hαφk1 h2).symm
      · exact hφφ i j h1i (by omega) h1j (by omega) hij hij2 hji2
    · intro i j h1i hi h1j hj hij2 hji1
      dsimp only
      split_ifs with hi1 hj1 hj1
      · exact hβα.symm
      · rcases (by omega : j = k ∨ (j = k - 1 ∧ 2 ≤ k)) with rfl | ⟨rfl, h2⟩
        · exact hαχk
        · exact hαχk1 h2
      · obtain rfl : i = k := by omega
        exact hβφ.symm
      · exact hφχ i j h1i (by omega) h1j (by omega) hij2 hji1
    · intro i h1 hi
      dsimp only
      split_ifs with hi1 hj1 hj1
      · omega
      · omega
      · obtain rfl : i = k := by omega
        exact hβχ.symm
      · exact hχχ i h1 (by omega)

end Lemma2

/- ### Transfer of Lemma 2 to an arc of the cycle `H` -/

section Arc

/-- Two positions `x, y < n` on an arc starting at `s` with the same `ZMod n` index coincide. -/
lemma zmod_arc {n s x y : ℕ} (hx : x < n) (hy : y < n)
    (h : ((s + x : ℕ) : ZMod n) = ((s + y : ℕ) : ZMod n)) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  exact (Nat.ModEq.add_left_cancel' s h).eq_of_lt_of_lt hx hy

/-- Lemma 2 (5b) applied to the arc of `H` with edges `eₛ₊ₚ` (list `a p`) and `fₛ₊ₚ₊₁`
(list `b p`), `1 ≤ p ≤ m`, which is a copy of the caterpillar `Tₘ` (`eₛ₊ₚ = vₛ₊ₚvₛ₊ₚ₊₁` is
HHT's `eₚ`, `fₛ₊ₚ₊₁` is HHT's `fₚ`). The conflicts of `H` between arc edges are exactly those
of `Tₘ` as long as `m + 3 ≤ n` (no wrap-around, and no diameter conflict `fᵢ ~ fᵢ₊₃` for
`n = 6`). The lists `a p`, `b p` are the lists of `H` with the colours of previously coloured
neighbours removed; the caller supplies the size bounds of Lemma 2. -/
theorem arc_colouring {n : ℕ} (R : HEdge n → HEdge n → Prop)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6))
    (s m : ℕ) (hm : 3 ≤ m) (hmn : m + 3 ≤ n) (a b : ℕ → Finset (Fin 10))
    (ha1 : 1 ≤ (a 1).card) (hb1 : 2 ≤ (b 1).card) (ha2 : 3 ≤ (a 2).card)
    (hb2 : 4 ≤ (b 2).card) (ha : ∀ i, 3 ≤ i → i ≤ m → 5 ≤ (a i).card)
    (hb : ∀ i, 2 ≤ i → i < m → 4 ≤ (b i).card) (hbm : 3 ≤ (b m).card)
    (hab : 3 ≤ (a 1 ∪ b 1).card) :
    ∃ φ χ : ℕ → Fin 10, (∀ p, 1 ≤ p → p ≤ m → φ p ∈ a p ∧ χ p ∈ b p) ∧
      (∀ p q, 1 ≤ p → p ≤ m → 1 ≤ q → q ≤ m →
        R (Sum.inl ((s + p : ℕ) : ZMod n)) (Sum.inl ((s + q : ℕ) : ZMod n)) → φ p ≠ φ q) ∧
      (∀ p q, 1 ≤ p → p ≤ m → 1 ≤ q → q ≤ m →
        R (Sum.inl ((s + p : ℕ) : ZMod n)) (Sum.inr ((s + q + 1 : ℕ) : ZMod n)) → φ p ≠ χ q) ∧
      (∀ p q, 1 ≤ p → p ≤ m → 1 ≤ q → q ≤ m →
        R (Sum.inr ((s + p + 1 : ℕ) : ZMod n)) (Sum.inr ((s + q + 1 : ℕ) : ZMod n)) →
          χ p ≠ χ q) := by
  obtain ⟨φ, χ, hmem, hφφ, hφχ, hχχ⟩ := lemma2_5b m hm a b ha1 hb1 ha2 hb2 ha hb hbm hab
  refine ⟨φ, χ, hmem, ?_, ?_, ?_⟩
  · intro p q h1p hp h1q hq hR
    rcases hEE _ _ hR with h | h | h | h
    · have h' : ((s + q : ℕ) : ZMod n) = ((s + (p + 1) : ℕ) : ZMod n) := by
        push_cast at h ⊢; linear_combination h
      have := zmod_arc (by omega) (by omega) h'
      exact hφφ p q h1p hp h1q hq (by omega) (by omega) (by omega)
    · have h' : ((s + (q + 1) : ℕ) : ZMod n) = ((s + p : ℕ) : ZMod n) := by
        push_cast at h ⊢; linear_combination h
      have := zmod_arc (by omega) (by omega) h'
      exact hφφ p q h1p hp h1q hq (by omega) (by omega) (by omega)
    · have h' : ((s + q : ℕ) : ZMod n) = ((s + (p + 2) : ℕ) : ZMod n) := by
        push_cast at h ⊢; linear_combination h
      have := zmod_arc (by omega) (by omega) h'
      exact hφφ p q h1p hp h1q hq (by omega) (by omega) (by omega)
    · have h' : ((s + (q + 2) : ℕ) : ZMod n) = ((s + p : ℕ) : ZMod n) := by
        push_cast at h ⊢; linear_combination h
      have := zmod_arc (by omega) (by omega) h'
      exact hφφ p q h1p hp h1q hq (by omega) (by omega) (by omega)
  · intro p q h1p hp h1q hq hR
    rcases hEP _ _ hR with h | h | h | h
    · have h' : ((s + (q + 2) : ℕ) : ZMod n) = ((s + p : ℕ) : ZMod n) := by
        push_cast at h ⊢; linear_combination h
      have := zmod_arc (by omega) (by omega) h'
      exact hφχ p q h1p hp h1q hq (by omega) (by omega)
    · have h' : ((s + (q + 1) : ℕ) : ZMod n) = ((s + p : ℕ) : ZMod n) := by
        push_cast at h ⊢; linear_combination h
      have := zmod_arc (by omega) (by omega) h'
      exact hφχ p q h1p hp h1q hq (by omega) (by omega)
    · have h' : ((s + q : ℕ) : ZMod n) = ((s + p : ℕ) : ZMod n) := by
        push_cast at h ⊢; linear_combination h
      have := zmod_arc (by omega) (by omega) h'
      exact hφχ p q h1p hp h1q hq (by omega) (by omega)
    · have h' : ((s + q : ℕ) : ZMod n) = ((s + (p + 1) : ℕ) : ZMod n) := by
        push_cast at h ⊢; linear_combination h
      have := zmod_arc (by omega) (by omega) h'
      exact hφχ p q h1p hp h1q hq (by omega) (by omega)
  · intro p q h1p hp h1q hq hR
    rcases hPP _ _ hR with h | h | ⟨h, rfl⟩
    · have h' : ((s + q : ℕ) : ZMod n) = ((s + (p + 1) : ℕ) : ZMod n) := by
        push_cast at h ⊢; linear_combination h
      have := zmod_arc (by omega) (by omega) h'
      obtain rfl : q = p + 1 := this
      exact (hχχ p h1p (by omega)).symm.symm
    · have h' : ((s + (q + 1) : ℕ) : ZMod n) = ((s + p : ℕ) : ZMod n) := by
        push_cast at h ⊢; linear_combination h
      have := zmod_arc (by omega) (by omega) h'
      obtain rfl : p = q + 1 := this.symm
      exact (hχχ q h1q (by omega)).symm
    · have h' : ((s + (q + 1) : ℕ) : ZMod 6) = ((s + (p + 4) : ℕ) : ZMod 6) := by
        push_cast at h ⊢; linear_combination h
      rw [ZMod.natCast_eq_natCast_iff'] at h'
      omega

end Arc

/- ### Staged colouring of `H`: lists reduced by the edges already coloured -/

section Staged

variable {n : ℕ} (L : HEdge n → Finset (Fin 10)) (R : HEdge n → HEdge n → Prop)

/-- `ψ` is a proper list colouring on the edge set `D`. -/
def GoodOn (D : Finset (HEdge n)) (ψ : HEdge n → Fin 10) : Prop :=
  (∀ x ∈ D, ψ x ∈ L x) ∧ ∀ x ∈ D, ∀ y ∈ D, R x y → ψ x ≠ ψ y

/-- The list of `x` once the edges of `D` are coloured by `ψ`: HHT's `S''(e)`. -/
noncomputable def red (D : Finset (HEdge n)) (ψ : HEdge n → Fin 10) (x : HEdge n) :
    Finset (Fin 10) :=
  L x \ (D.filter fun y => R x y).image ψ

variable {L R}

lemma red_subset (D : Finset (HEdge n)) (ψ : HEdge n → Fin 10) (x : HEdge n) :
    red L R D ψ x ⊆ L x := sdiff_subset

lemma ne_of_mem_red {D : Finset (HEdge n)} {ψ : HEdge n → Fin 10} {x y : HEdge n} {c : Fin 10}
    (hc : c ∈ red L R D ψ x) (hy : y ∈ D) (hxy : R x y) : c ≠ ψ y := by
  intro h
  exact (mem_sdiff.1 hc).2 (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hxy⟩, h.symm⟩)

/-- Lower bound for a reduced list from an explicit superset `T` of the colours removed. -/
lemma card_red_ge {D : Finset (HEdge n)} {ψ : HEdge n → Fin 10} {x : HEdge n}
    {T : Finset (Fin 10)} (hT : ∀ y ∈ D, R x y → ψ y ∈ T) :
    (L x).card - T.card ≤ (red L R D ψ x).card := by
  refine (Nat.sub_le_sub_left (card_le_card ?_) _).trans (le_card_sdiff _ _)
  intro c hc
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
  exact hT y (mem_filter.1 hy).1 (mem_filter.1 hy).2

lemma GoodOn.empty (ψ : HEdge n → Fin 10) : GoodOn L R ∅ ψ :=
  ⟨fun x hx => absurd hx (notMem_empty _), fun x hx => absurd hx (notMem_empty _)⟩

/-- Extending a good partial colouring by a colouring of further edges that is proper on
them and takes its colours from the reduced lists. -/
lemma GoodOn.extend (hR : ∀ x y, R x y → R y x) {D D' : Finset (HEdge n)}
    {ψ ψ' : HEdge n → Fin 10} (h : GoodOn L R D ψ)
    (h' : ∀ x ∈ D', ∀ y ∈ D', R x y → ψ' x ≠ ψ' y)
    (hmem : ∀ x ∈ D', ψ' x ∈ red L R D ψ x) :
    GoodOn L R (D ∪ D') (fun x => if x ∈ D' then ψ' x else ψ x) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    dsimp only
    split_ifs with hx'
    · exact red_subset _ _ _ (hmem x hx')
    · exact h.1 x ((mem_union.1 hx).resolve_right hx')
  · intro x hx y hy hxy
    dsimp only
    split_ifs with hx' hy' hy'
    · exact h' x hx' y hy' hxy
    · exact ne_of_mem_red (hmem x hx') ((mem_union.1 hy).resolve_right hy') hxy
    · exact (ne_of_mem_red (hmem y hy') ((mem_union.1 hx).resolve_right hx') (hR _ _ hxy)).symm
    · exact h.2 x ((mem_union.1 hx).resolve_right hx') y ((mem_union.1 hy).resolve_right hy') hxy

/-- Colouring one more edge from its reduced list. -/
lemma GoodOn.single (hR : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    {D : Finset (HEdge n)} {ψ : HEdge n → Fin 10} (h : GoodOn L R D ψ) {x : HEdge n}
    {c : Fin 10} (hc : c ∈ red L R D ψ x) :
    GoodOn L R (insert x D) (fun y => if y = x then c else ψ y) := by
  have hfun : (fun y => if y = x then c else ψ y) =
      fun y => if y ∈ ({x} : Finset (HEdge n)) then c else ψ y := by
    funext y; simp only [mem_singleton]
  rw [hfun, insert_eq, union_comm]
  refine h.extend hR (ψ' := fun _ => c) ?_ ?_
  · intro y hy z hz hyz
    rw [mem_singleton] at hy hz
    subst hy; subst hz
    exact absurd hyz (hirr _)
  · intro y hy
    rw [mem_singleton] at hy
    subst hy
    exact hc

/-- A good colouring of all edges is a list colouring of `H`. -/
lemma GoodOn.univ_elim [Fintype (HEdge n)] {ψ : HEdge n → Fin 10} (h : GoodOn L R univ ψ) :
    (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y :=
  ⟨fun x => h.1 x (mem_univ _), fun x y => h.2 x (mem_univ _) y (mem_univ _)⟩

/-- `x < n`, `y < 2n` with the same residue mod `n`: `y = x` or `y = x + n`. -/
lemma zmod_nat_eq {n x y : ℕ} (hx : x < n) (hy : y < 2 * n)
    (h : (x : ZMod n) = (y : ZMod n)) : y = x ∨ y = x + n := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx] at h
  rcases Nat.lt_or_ge y n with hyn | hyn
  · rw [Nat.mod_eq_of_lt hyn] at h; omega
  · rw [Nat.mod_eq_sub_mod hyn, Nat.mod_eq_of_lt (by omega)] at h; omega

end Staged

section ArcStage

variable {n : ℕ} {L : HEdge n → Finset (Fin 10)} {R : HEdge n → HEdge n → Prop}

/-- The arc `eₛ₊₁, …, eₛ₊ₘ, fₛ₊₂, …, fₛ₊ₘ₊₁` of `H` as a finset of edges. -/
def arcSet (n s m : ℕ) : Finset (HEdge n) :=
  (Finset.Icc 1 m).image (fun p => Sum.inl ((s + p : ℕ) : ZMod n)) ∪
    (Finset.Icc 1 m).image (fun p => Sum.inr ((s + p + 1 : ℕ) : ZMod n))

lemma mem_arcSet {s m : ℕ} {x : HEdge n} : x ∈ arcSet n s m ↔
    (∃ p, 1 ≤ p ∧ p ≤ m ∧ x = Sum.inl ((s + p : ℕ) : ZMod n)) ∨
    (∃ p, 1 ≤ p ∧ p ≤ m ∧ x = Sum.inr ((s + p + 1 : ℕ) : ZMod n)) := by
  simp only [arcSet, mem_union, mem_image, Finset.mem_Icc]
  constructor
  · rintro (⟨p, ⟨h1, h2⟩, rfl⟩ | ⟨p, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl ⟨p, h1, h2, rfl⟩
    · exact Or.inr ⟨p, h1, h2, rfl⟩
  · rintro (⟨p, h1, h2, rfl⟩ | ⟨p, h1, h2, rfl⟩)
    · exact Or.inl ⟨p, ⟨h1, h2⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨h1, h2⟩, rfl⟩

lemma inl_mem_arcSet {s m p : ℕ} (h1 : 1 ≤ p) (hp : p ≤ m) :
    Sum.inl ((s + p : ℕ) : ZMod n) ∈ arcSet n s m :=
  mem_arcSet.2 (Or.inl ⟨p, h1, hp, rfl⟩)

lemma inr_mem_arcSet {s m p : ℕ} (h1 : 1 ≤ p) (hp : p ≤ m) :
    Sum.inr ((s + p + 1 : ℕ) : ZMod n) ∈ arcSet n s m :=
  mem_arcSet.2 (Or.inr ⟨p, h1, hp, rfl⟩)

lemma val_sub_natCast [NeZero n] {s p : ℕ} (hp : p < n) :
    (((s + p : ℕ) : ZMod n) - (s : ZMod n)).val = p := by
  rw [show ((s + p : ℕ) : ZMod n) - (s : ZMod n) = ((p : ℕ) : ZMod n) by push_cast; ring,
    ZMod.val_natCast, Nat.mod_eq_of_lt hp]

/-- The arc stage: Lemma 2 (5b) on the arc `eₛ₊₁, …, eₛ₊ₘ, fₛ₊₂, …, fₛ₊ₘ₊₁` (`m + 3 ≤ n`), with
lists `a p ⊆ red(eₛ₊ₚ)`, `b p ⊆ red(fₛ₊ₚ₊₁)` contained in the reduced lists after the stage
`D, ψ`, extends a good colouring to `D ∪ arcSet n s m`; outside the arc nothing changes, and
the arc colours lie in the given lists. -/
theorem GoodOn.arc [NeZero n] (hR : ∀ x y, R x y → R y x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6))
    {D : Finset (HEdge n)} {ψ : HEdge n → Fin 10} (h : GoodOn L R D ψ)
    (s m : ℕ) (hm : 3 ≤ m) (hmn : m + 3 ≤ n) (a b : ℕ → Finset (Fin 10))
    (haL : ∀ p, 1 ≤ p → p ≤ m → a p ⊆ red L R D ψ (Sum.inl ((s + p : ℕ) : ZMod n)))
    (hbL : ∀ p, 1 ≤ p → p ≤ m → b p ⊆ red L R D ψ (Sum.inr ((s + p + 1 : ℕ) : ZMod n)))
    (ha1 : 1 ≤ (a 1).card) (hb1 : 2 ≤ (b 1).card) (ha2 : 3 ≤ (a 2).card)
    (hb2 : 4 ≤ (b 2).card) (ha : ∀ i, 3 ≤ i → i ≤ m → 5 ≤ (a i).card)
    (hb : ∀ i, 2 ≤ i → i < m → 4 ≤ (b i).card) (hbm : 3 ≤ (b m).card)
    (hab : 3 ≤ (a 1 ∪ b 1).card) :
    ∃ ψ' : HEdge n → Fin 10, GoodOn L R (D ∪ arcSet n s m) ψ' ∧
      (∀ x, x ∉ arcSet n s m → ψ' x = ψ x) ∧
      ∀ p, 1 ≤ p → p ≤ m → ψ' (Sum.inl ((s + p : ℕ) : ZMod n)) ∈ a p ∧
        ψ' (Sum.inr ((s + p + 1 : ℕ) : ZMod n)) ∈ b p := by
  obtain ⟨φ, χ, hmem, hφφ, hφχ, hχχ⟩ :=
    arc_colouring R hEE hEP hPP s m hm hmn a b ha1 hb1 ha2 hb2 ha hb hbm hab
  let ψ₁ : HEdge n → Fin 10 :=
    Sum.elim (fun i => φ (i - (s : ZMod n)).val) (fun i => χ (i - ((s + 1 : ℕ) : ZMod n)).val)
  have hψe : ∀ p, p ≤ m → ψ₁ (Sum.inl ((s + p : ℕ) : ZMod n)) = φ p := by
    intro p hp
    simp only [ψ₁, Sum.elim_inl]
    rw [val_sub_natCast (by omega)]
  have hψf : ∀ p, p ≤ m → ψ₁ (Sum.inr ((s + p + 1 : ℕ) : ZMod n)) = χ p := by
    intro p hp
    simp only [ψ₁, Sum.elim_inr]
    rw [show (s + p + 1 : ℕ) = (s + 1) + p by ring, val_sub_natCast (by omega)]
  have hprop : ∀ x ∈ arcSet n s m, ∀ y ∈ arcSet n s m, R x y → ψ₁ x ≠ ψ₁ y := by
    intro x hx y hy hxy
    rcases mem_arcSet.1 hx with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩ <;>
      rcases mem_arcSet.1 hy with ⟨q, h1q, hq, rfl⟩ | ⟨q, h1q, hq, rfl⟩
    · rw [hψe p hp, hψe q hq]; exact hφφ p q h1p hp h1q hq hxy
    · rw [hψe p hp, hψf q hq]; exact hφχ p q h1p hp h1q hq hxy
    · rw [hψf p hp, hψe q hq]; exact (hφχ q p h1q hq h1p hp (hR _ _ hxy)).symm
    · rw [hψf p hp, hψf q hq]; exact hχχ p q h1p hp h1q hq hxy
  have hmem' : ∀ x ∈ arcSet n s m, ψ₁ x ∈ red L R D ψ x := by
    intro x hx
    rcases mem_arcSet.1 hx with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · rw [hψe p hp]; exact haL p h1p hp (hmem p h1p hp).1
    · rw [hψf p hp]; exact hbL p h1p hp (hmem p h1p hp).2
  refine ⟨_, h.extend hR hprop hmem', ?_, ?_⟩
  · intro x hx
    simp only [if_neg hx]
  · intro p h1p hp
    simp only [if_pos (inl_mem_arcSet h1p hp), if_pos (inr_mem_arcSet h1p hp), hψe p hp,
      hψf p hp]
    exact hmem p h1p hp

end ArcStage

section ArcOf

variable {n : ℕ} {L : HEdge n → Finset (Fin 10)} {R : HEdge n → HEdge n → Prop}

/-- Positions `x < n`, `y < 2n` on an arc starting at `s` with the same `ZMod n` index. -/
lemma zmod_arc' {n s x y : ℕ} (hx : x < n) (hy : y < 2 * n)
    (h : ((s + x : ℕ) : ZMod n) = ((s + y : ℕ) : ZMod n)) : y = x ∨ y = x + n := by
  have h' : ((x : ℕ) : ZMod n) = ((y : ℕ) : ZMod n) := by
    push_cast at h ⊢; linear_combination h
  exact zmod_nat_eq hx hy h'

/-- The arc stage from an abstract caterpillar colouring `φ, χ` of `Tₘ` (the output format of
`lemma2_5b` / `lemma2_5a`), for any `m + 2 ≤ n`: the arc `eₛ₊₁, …, eₛ₊ₘ, fₛ₊₂, …, fₛ₊ₘ₊₁` has no
wrap-around conflicts, and the only extra conflict of `H` inside it is the diameter pair
`fₛ₊ₚ₊₁ ~ fₛ₊ₚ₊₄` for `n = 6`, excluded by `hdiam`. -/
theorem GoodOn.arc_of [NeZero n] (hR : ∀ x y, R x y → R y x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6))
    {D : Finset (HEdge n)} {ψ : HEdge n → Fin 10} (h : GoodOn L R D ψ)
    (s m : ℕ) (hmn : m + 2 ≤ n) (a b : ℕ → Finset (Fin 10))
    (haL : ∀ p, 1 ≤ p → p ≤ m → a p ⊆ red L R D ψ (Sum.inl ((s + p : ℕ) : ZMod n)))
    (hbL : ∀ p, 1 ≤ p → p ≤ m → b p ⊆ red L R D ψ (Sum.inr ((s + p + 1 : ℕ) : ZMod n)))
    (φ χ : ℕ → Fin 10) (hmem : ∀ p, 1 ≤ p → p ≤ m → φ p ∈ a p ∧ χ p ∈ b p)
    (hφφ : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → i ≠ j → i ≤ j + 2 → j ≤ i + 2 → φ i ≠ φ j)
    (hφχ : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → i ≤ j + 2 → j ≤ i + 1 → φ i ≠ χ j)
    (hχχ : ∀ i, 1 ≤ i → i < m → χ i ≠ χ (i + 1))
    (hdiam : n = 6 → ∀ p, 1 ≤ p → p + 3 ≤ m → χ p ≠ χ (p + 3)) :
    ∃ ψ' : HEdge n → Fin 10, GoodOn L R (D ∪ arcSet n s m) ψ' ∧
      (∀ x, x ∉ arcSet n s m → ψ' x = ψ x) ∧
      (∀ p, 1 ≤ p → p ≤ m → ψ' (Sum.inl ((s + p : ℕ) : ZMod n)) ∈ a p ∧
        ψ' (Sum.inr ((s + p + 1 : ℕ) : ZMod n)) ∈ b p) ∧
      ∀ p, 1 ≤ p → p ≤ m → ψ' (Sum.inl ((s + p : ℕ) : ZMod n)) = φ p ∧
        ψ' (Sum.inr ((s + p + 1 : ℕ) : ZMod n)) = χ p := by
  -- conflicts between arc edges in terms of positions
  have hee : ∀ p q, 1 ≤ p → p ≤ m → 1 ≤ q → q ≤ m →
      R (Sum.inl ((s + p : ℕ) : ZMod n)) (Sum.inl ((s + q : ℕ) : ZMod n)) → φ p ≠ φ q := by
    intro p q h1p hp h1q hq hR'
    rcases hEE _ _ hR' with h' | h' | h' | h'
    · have h'' : ((s + q : ℕ) : ZMod n) = ((s + (p + 1) : ℕ) : ZMod n) := by
        push_cast at h' ⊢; linear_combination h'
      have := zmod_arc' (by omega) (by omega) h''
      exact hφφ p q h1p hp h1q hq (by omega) (by omega) (by omega)
    · have h'' : ((s + p : ℕ) : ZMod n) = ((s + (q + 1) : ℕ) : ZMod n) := by
        push_cast at h' ⊢; linear_combination -h'
      have := zmod_arc' (by omega) (by omega) h''
      exact hφφ p q h1p hp h1q hq (by omega) (by omega) (by omega)
    · have h'' : ((s + q : ℕ) : ZMod n) = ((s + (p + 2) : ℕ) : ZMod n) := by
        push_cast at h' ⊢; linear_combination h'
      have := zmod_arc' (by omega) (by omega) h''
      exact hφφ p q h1p hp h1q hq (by omega) (by omega) (by omega)
    · have h'' : ((s + p : ℕ) : ZMod n) = ((s + (q + 2) : ℕ) : ZMod n) := by
        push_cast at h' ⊢; linear_combination -h'
      have := zmod_arc' (by omega) (by omega) h''
      exact hφφ p q h1p hp h1q hq (by omega) (by omega) (by omega)
  have hep : ∀ p q, 1 ≤ p → p ≤ m → 1 ≤ q → q ≤ m →
      R (Sum.inl ((s + p : ℕ) : ZMod n)) (Sum.inr ((s + q + 1 : ℕ) : ZMod n)) → φ p ≠ χ q := by
    intro p q h1p hp h1q hq hR'
    rcases hEP _ _ hR' with h' | h' | h' | h'
    · have h'' : ((s + p : ℕ) : ZMod n) = ((s + (q + 2) : ℕ) : ZMod n) := by
        push_cast at h' ⊢; linear_combination -h'
      have := zmod_arc' (by omega) (by omega) h''
      exact hφχ p q h1p hp h1q hq (by omega) (by omega)
    · have h'' : ((s + p : ℕ) : ZMod n) = ((s + (q + 1) : ℕ) : ZMod n) := by
        push_cast at h' ⊢; linear_combination -h'
      have := zmod_arc' (by omega) (by omega) h''
      exact hφχ p q h1p hp h1q hq (by omega) (by omega)
    · have h'' : ((s + q : ℕ) : ZMod n) = ((s + p : ℕ) : ZMod n) := by
        push_cast at h' ⊢; linear_combination h'
      have := zmod_arc' (by omega) (by omega) h''
      exact hφχ p q h1p hp h1q hq (by omega) (by omega)
    · have h'' : ((s + q : ℕ) : ZMod n) = ((s + (p + 1) : ℕ) : ZMod n) := by
        push_cast at h' ⊢; linear_combination h'
      have := zmod_arc' (by omega) (by omega) h''
      exact hφχ p q h1p hp h1q hq (by omega) (by omega)
  have hpp : ∀ p q, 1 ≤ p → p ≤ m → 1 ≤ q → q ≤ m →
      R (Sum.inr ((s + p + 1 : ℕ) : ZMod n)) (Sum.inr ((s + q + 1 : ℕ) : ZMod n)) →
        χ p ≠ χ q := by
    intro p q h1p hp h1q hq hR'
    rcases hPP _ _ hR' with h' | h' | ⟨h', h6⟩
    · have h'' : ((s + q : ℕ) : ZMod n) = ((s + (p + 1) : ℕ) : ZMod n) := by
        push_cast at h' ⊢; linear_combination h'
      have := zmod_arc' (by omega) (by omega) h''
      obtain rfl : q = p + 1 := by omega
      exact hχχ p h1p (by omega)
    · have h'' : ((s + p : ℕ) : ZMod n) = ((s + (q + 1) : ℕ) : ZMod n) := by
        push_cast at h' ⊢; linear_combination -h'
      have := zmod_arc' (by omega) (by omega) h''
      obtain rfl : p = q + 1 := by omega
      exact (hχχ q h1q (by omega)).symm
    · have h'' : ((s + q : ℕ) : ZMod n) = ((s + (p + 3) : ℕ) : ZMod n) := by
        push_cast at h' ⊢; linear_combination h'
      rcases zmod_arc' (by omega) (by omega) h'' with h | h
      · obtain rfl : q = p + 3 := h.symm
        exact hdiam h6 p h1p hq
      · obtain rfl : p = q + 3 := by omega
        exact (hdiam h6 q h1q hp).symm
  let ψ₁ : HEdge n → Fin 10 :=
    Sum.elim (fun i => φ (i - (s : ZMod n)).val) (fun i => χ (i - ((s + 1 : ℕ) : ZMod n)).val)
  have hψe : ∀ p, p ≤ m → ψ₁ (Sum.inl ((s + p : ℕ) : ZMod n)) = φ p := by
    intro p hp
    simp only [ψ₁, Sum.elim_inl]
    rw [val_sub_natCast (by omega)]
  have hψf : ∀ p, p ≤ m → ψ₁ (Sum.inr ((s + p + 1 : ℕ) : ZMod n)) = χ p := by
    intro p hp
    simp only [ψ₁, Sum.elim_inr]
    rw [show (s + p + 1 : ℕ) = (s + 1) + p by ring, val_sub_natCast (by omega)]
  have hprop : ∀ x ∈ arcSet n s m, ∀ y ∈ arcSet n s m, R x y → ψ₁ x ≠ ψ₁ y := by
    intro x hx y hy hxy
    rcases mem_arcSet.1 hx with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩ <;>
      rcases mem_arcSet.1 hy with ⟨q, h1q, hq, rfl⟩ | ⟨q, h1q, hq, rfl⟩
    · rw [hψe p hp, hψe q hq]; exact hee p q h1p hp h1q hq hxy
    · rw [hψe p hp, hψf q hq]; exact hep p q h1p hp h1q hq hxy
    · rw [hψf p hp, hψe q hq]; exact (hep q p h1q hq h1p hp (hR _ _ hxy)).symm
    · rw [hψf p hp, hψf q hq]; exact hpp p q h1p hp h1q hq hxy
  have hmem' : ∀ x ∈ arcSet n s m, ψ₁ x ∈ red L R D ψ x := by
    intro x hx
    rcases mem_arcSet.1 hx with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · rw [hψe p hp]; exact haL p h1p hp (hmem p h1p hp).1
    · rw [hψf p hp]; exact hbL p h1p hp (hmem p h1p hp).2
  refine ⟨_, h.extend hR hprop hmem', ?_, ?_, ?_⟩
  · intro x hx
    simp only [if_neg hx]
  · intro p h1p hp
    simp only [if_pos (inl_mem_arcSet h1p hp), if_pos (inr_mem_arcSet h1p hp), hψe p hp,
      hψf p hp]
    exact hmem p h1p hp
  · intro p h1p hp
    exact ⟨by simp only [if_pos (inl_mem_arcSet h1p hp), hψe p hp],
      by simp only [if_pos (inr_mem_arcSet h1p hp), hψf p hp]⟩

/-- The arc stage by Lemma 2 (5a) (First Fit), `m + 2 ≤ n`, no diameter pair inside the arc. -/
theorem GoodOn.arc5a [NeZero n] (hR : ∀ x y, R x y → R y x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6))
    {D : Finset (HEdge n)} {ψ : HEdge n → Fin 10} (h : GoodOn L R D ψ)
    (s m : ℕ) (hm : 1 ≤ m) (hmn : m + 2 ≤ n) (hm6 : n = 6 → m ≤ 3) (a b : ℕ → Finset (Fin 10))
    (haL : ∀ p, 1 ≤ p → p ≤ m → a p ⊆ red L R D ψ (Sum.inl ((s + p : ℕ) : ZMod n)))
    (hbL : ∀ p, 1 ≤ p → p ≤ m → b p ⊆ red L R D ψ (Sum.inr ((s + p + 1 : ℕ) : ZMod n)))
    (ha1 : 1 ≤ (a 1).card) (hb1 : 2 ≤ (b 1).card) (ha2 : 2 ≤ m → 3 ≤ (a 2).card)
    (ha : ∀ i, 3 ≤ i → i ≤ m → 5 ≤ (a i).card)
    (hb : ∀ i, 2 ≤ i → i ≤ m → 4 ≤ (b i).card) :
    ∃ ψ' : HEdge n → Fin 10, GoodOn L R (D ∪ arcSet n s m) ψ' ∧
      (∀ x, x ∉ arcSet n s m → ψ' x = ψ x) ∧
      ∀ p, 1 ≤ p → p ≤ m → ψ' (Sum.inl ((s + p : ℕ) : ZMod n)) ∈ a p ∧
        ψ' (Sum.inr ((s + p + 1 : ℕ) : ZMod n)) ∈ b p := by
  obtain ⟨φ, χ, hmem, hφφ, hφχ, hχχ⟩ := lemma2_5a m hm a b ha1 hb1 ha2 ha hb
  obtain ⟨ψ', h', hout, hmem', -⟩ := h.arc_of hR hEE hEP hPP s m hmn a b haL hbL φ χ hmem hφφ
    hφχ hχχ (fun h6 p _ hp => absurd (hm6 h6) (by omega))
  exact ⟨ψ', h', hout, hmem'⟩

/-- The arc stage by Lemma 2 (5b) for `m + 2 ≤ n`, no diameter pair inside the arc. -/
theorem GoodOn.arc5b [NeZero n] (hR : ∀ x y, R x y → R y x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6))
    {D : Finset (HEdge n)} {ψ : HEdge n → Fin 10} (h : GoodOn L R D ψ)
    (s m : ℕ) (hm : 3 ≤ m) (hmn : m + 2 ≤ n) (hm6 : n = 6 → m ≤ 3) (a b : ℕ → Finset (Fin 10))
    (haL : ∀ p, 1 ≤ p → p ≤ m → a p ⊆ red L R D ψ (Sum.inl ((s + p : ℕ) : ZMod n)))
    (hbL : ∀ p, 1 ≤ p → p ≤ m → b p ⊆ red L R D ψ (Sum.inr ((s + p + 1 : ℕ) : ZMod n)))
    (ha1 : 1 ≤ (a 1).card) (hb1 : 2 ≤ (b 1).card) (ha2 : 3 ≤ (a 2).card)
    (hb2 : 4 ≤ (b 2).card) (ha : ∀ i, 3 ≤ i → i ≤ m → 5 ≤ (a i).card)
    (hb : ∀ i, 2 ≤ i → i < m → 4 ≤ (b i).card) (hbm : 3 ≤ (b m).card)
    (hab : 3 ≤ (a 1 ∪ b 1).card) :
    ∃ ψ' : HEdge n → Fin 10, GoodOn L R (D ∪ arcSet n s m) ψ' ∧
      (∀ x, x ∉ arcSet n s m → ψ' x = ψ x) ∧
      ∀ p, 1 ≤ p → p ≤ m → ψ' (Sum.inl ((s + p : ℕ) : ZMod n)) ∈ a p ∧
        ψ' (Sum.inr ((s + p + 1 : ℕ) : ZMod n)) ∈ b p := by
  obtain ⟨φ, χ, hmem, hφφ, hφχ, hχχ⟩ := lemma2_5b m hm a b ha1 hb1 ha2 hb2 ha hb hbm hab
  obtain ⟨ψ', h', hout, hmem', -⟩ := h.arc_of hR hEE hEP hPP s m hmn a b haL hbL φ χ hmem hφφ
    hφχ hχχ (fun h6 p _ hp => absurd (hm6 h6) (by omega))
  exact ⟨ψ', h', hout, hmem'⟩

end ArcOf

/- ### Conflicts of `H` between edges given by natural-number indices -/

section Idx

variable {n : ℕ} {R : HEdge n → HEdge n → Prop}

/-- `x, y < 2n` with the same residue mod `n`. -/
lemma zmod_nat_eq2 {x y : ℕ} (hx : x < 2 * n) (hy : y < 2 * n)
    (h : (x : ZMod n) = (y : ZMod n)) : x = y ∨ x = y + n ∨ y = x + n := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rcases Nat.lt_or_ge x n with hxn | hxn <;> rcases Nat.lt_or_ge y n with hyn | hyn
  · rw [Nat.mod_eq_of_lt hxn, Nat.mod_eq_of_lt hyn] at h; omega
  · rw [Nat.mod_eq_of_lt hxn, Nat.mod_eq_sub_mod hyn, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod hxn, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hyn] at h; omega
  · rw [Nat.mod_eq_sub_mod hxn, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod hyn,
      Nat.mod_eq_of_lt (by omega)] at h; omega

lemma conf_EE_nat
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    {x y : ℕ} (hx : x + 2 < 2 * n) (hy : y + 2 < 2 * n)
    (h : R (Sum.inl (x : ZMod n)) (Sum.inl (y : ZMod n))) :
    ∃ d, 1 ≤ d ∧ d ≤ 2 ∧ (y = x + d ∨ y = x + d + n ∨ y + n = x + d ∨
      x = y + d ∨ x = y + d + n ∨ x + n = y + d) := by
  rcases hEE _ _ h with h | h | h | h
  · have h' : ((y : ℕ) : ZMod n) = ((x + 1 : ℕ) : ZMod n) := by push_cast; linear_combination h
    exact ⟨1, le_rfl, by norm_num, by rcases zmod_nat_eq2 (by omega) (by omega) h' with h | h | h <;> omega⟩
  · have h' : ((y + 1 : ℕ) : ZMod n) = ((x : ℕ) : ZMod n) := by push_cast; linear_combination h
    exact ⟨1, le_rfl, by norm_num, by rcases zmod_nat_eq2 (by omega) (by omega) h' with h | h | h <;> omega⟩
  · have h' : ((y : ℕ) : ZMod n) = ((x + 2 : ℕ) : ZMod n) := by push_cast; linear_combination h
    exact ⟨2, by norm_num, le_rfl, by rcases zmod_nat_eq2 (by omega) (by omega) h' with h | h | h <;> omega⟩
  · have h' : ((y + 2 : ℕ) : ZMod n) = ((x : ℕ) : ZMod n) := by push_cast; linear_combination h
    exact ⟨2, by norm_num, le_rfl, by rcases zmod_nat_eq2 (by omega) (by omega) h' with h | h | h <;> omega⟩

lemma conf_EP_nat
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    {x y : ℕ} (hx : x + 3 < 2 * n) (hy : y + 1 < 2 * n)
    (h : R (Sum.inl (x : ZMod n)) (Sum.inr (y : ZMod n))) :
    ∃ d, d ≤ 3 ∧ (y + 1 = x + d ∨ y + 1 = x + d + n ∨ y + 1 + n = x + d) := by
  rcases hEP _ _ h with h | h | h | h
  · have h' : ((y + 1 : ℕ) : ZMod n) = ((x + 0 : ℕ) : ZMod n) := by push_cast; linear_combination h
    exact ⟨0, by norm_num, by rcases zmod_nat_eq2 (by omega) (by omega) h' with h | h | h <;> omega⟩
  · have h' : ((y + 1 : ℕ) : ZMod n) = ((x + 1 : ℕ) : ZMod n) := by push_cast; linear_combination h
    exact ⟨1, by norm_num, by rcases zmod_nat_eq2 (by omega) (by omega) h' with h | h | h <;> omega⟩
  · have h' : ((y + 1 : ℕ) : ZMod n) = ((x + 2 : ℕ) : ZMod n) := by push_cast; linear_combination h
    exact ⟨2, by norm_num, by rcases zmod_nat_eq2 (by omega) (by omega) h' with h | h | h <;> omega⟩
  · have h' : ((y + 1 : ℕ) : ZMod n) = ((x + 3 : ℕ) : ZMod n) := by push_cast; linear_combination h
    exact ⟨3, le_rfl, by rcases zmod_nat_eq2 (by omega) (by omega) h' with h | h | h <;> omega⟩

lemma conf_PP_nat {L : HEdge n → Finset (Fin 10)}
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨
      (j = i + 3 ∧ n = 6 ∧ 5 ≤ (L (Sum.inr i)).card ∧ 5 ≤ (L (Sum.inr j)).card))
    {x y : ℕ} (hx : x + 3 < 2 * n) (hy : y + 1 < 2 * n)
    (h : R (Sum.inr (x : ZMod n)) (Sum.inr (y : ZMod n))) :
    (y = x + 1 ∨ y = x + 1 + n ∨ y + n = x + 1) ∨ (y + 1 = x ∨ y + 1 = x + n ∨ y + 1 + n = x) ∨
      (n = 6 ∧ 5 ≤ (L (Sum.inr (x : ZMod n))).card ∧ 5 ≤ (L (Sum.inr (y : ZMod n))).card ∧
        (y = x + 3 ∨ y = x + 3 + n ∨ y + n = x + 3)) := by
  rcases hPP _ _ h with h | h | ⟨h, h6, h5x, h5y⟩
  · have h' : ((y : ℕ) : ZMod n) = ((x + 1 : ℕ) : ZMod n) := by push_cast; linear_combination h
    exact Or.inl (by rcases zmod_nat_eq2 (by omega) (by omega) h' with h | h | h <;> omega)
  · have h' : ((y + 1 : ℕ) : ZMod n) = ((x : ℕ) : ZMod n) := by push_cast; linear_combination h
    exact Or.inr (Or.inl (by rcases zmod_nat_eq2 (by omega) (by omega) h' with h | h | h <;> omega))
  · have h' : ((y : ℕ) : ZMod n) = ((x + 3 : ℕ) : ZMod n) := by push_cast; linear_combination h
    exact Or.inr (Or.inr ⟨h6, h5x, h5y,
      by rcases zmod_nat_eq2 (by omega) (by omega) h' with h | h | h <;> omega⟩)

/-- Two natural indices `< n` give the same edge only if they are equal. -/
lemma inl_natCast_inj {x y : ℕ} (hx : x < n) (hy : y < n)
    (h : (Sum.inl (x : ZMod n) : HEdge n) = Sum.inl (y : ZMod n)) : x = y := by
  rw [Sum.inl.injEq] at h
  rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega

lemma inr_natCast_inj {x y : ℕ} (hx : x < n) (hy : y < n)
    (h : (Sum.inr (x : ZMod n) : HEdge n) = Sum.inr (y : ZMod n)) : x = y := by
  rw [Sum.inr.injEq] at h
  rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega

end Idx

/- ### Scheme A: HHT Subcase 4a, `|C₁ ∪ C₂| ≤ 2` -/

section CaseA

variable {n : ℕ} {L : HEdge n → Finset (Fin 10)} {R : HEdge n → HEdge n → Prop}

lemma GoodOn.single' (hR : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    {D : Finset (HEdge n)} {ψ : HEdge n → Fin 10} (h : GoodOn L R D ψ) {x : HEdge n}
    {c : Fin 10} (hc : c ∈ red L R D ψ x) :
    ∃ ψ' : HEdge n → Fin 10, GoodOn L R (insert x D) ψ' ∧ ψ' x = c ∧ ∀ y, y ≠ x → ψ' y = ψ y :=
  ⟨_, h.single hR hirr hc, if_pos rfl, fun y hy => if_neg hy⟩

/-- HHT Subcase 4a in our indexing: `|C₁ ∪ C₂| ≤ 2`, i.e. `|L(e₁)| ≥ 8`. Colour
`f₁, f₃` with `γ₁`, the arc `e₃, …, eₙ₋₁, f₄, …, fₙ` by Lemma 2 (with a 3- or 4-subset
`T₀ ⊆ L(f₂) ∖ {γ₁}` also removed from `L(e₃)`), then `eₙ, e₂, f₂, e₁` greedily. -/
theorem core_case_A (hn : 6 ≤ n) (C : ZMod n → Finset (Fin 10)) (hR : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨
      (j = i + 3 ∧ n = 6 ∧ 5 ≤ (L (Sum.inr i)).card ∧ 5 ≤ (L (Sum.inr j)).card))
    (hC : ∀ i, (C i).card ≤ 2) (hLE : ∀ i, L (Sum.inl i) = univ \ (C i ∪ C (i + 1)))
    (hLP : ∀ i, 4 ≤ (L (Sum.inr i)).card)
    (hγ₁ : ∃ γ, γ ∈ L (Sum.inr 1) ∧ γ ∈ L (Sum.inr 3)) (hA : (C 1 ∪ C 2).card ≤ 2) :
    ∃ ψ : HEdge n → Fin 10, (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁₁, hγ₁₃⟩ := hγ₁
  have hPPw : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6) :=
    fun i j h => (hPP i j h).imp_right (Or.imp_right fun h => ⟨h.1, h.2.1⟩)
  have c1 : ((1 : ℕ) : ZMod n) = 1 := Nat.cast_one
  have c2 : ((2 : ℕ) : ZMod n) = 2 := Nat.cast_ofNat
  have c3 : ((3 : ℕ) : ZMod n) = 3 := Nat.cast_ofNat
  -- sizes of the lists
  have hLEcard : ∀ i, 6 ≤ (L (Sum.inl i)).card := by
    intro i
    rw [hLE, card_univ_diff, Fintype.card_fin]
    have := card_union_le (C i) (C (i + 1))
    have := hC i
    have := hC (i + 1)
    omega
  have hLE1 : 8 ≤ (L (Sum.inl ((1 : ℕ) : ZMod n))).card := by
    rw [c1, hLE, card_univ_diff, Fintype.card_fin, one_add_one_eq_two]
    omega
  -- Stage 0: `f₁, f₃ ↦ γ₁`
  set D₀ : Finset (HEdge n) := {Sum.inr ((1 : ℕ) : ZMod n), Sum.inr ((3 : ℕ) : ZMod n)} with hD₀
  have h₀ : GoodOn L R D₀ (fun _ => γ₁) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [hD₀, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [c1]; exact hγ₁₁
      · rw [c3]; exact hγ₁₃
    · intro x hx y hy hxy
      exfalso
      simp only [hD₀, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hirr _ hxy
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · exact hirr _ hxy
  -- reduced lists after stage 0
  have hred_e : ∀ i, 5 ≤ (red L R D₀ (fun _ => γ₁) (Sum.inl i)).card := by
    intro i
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := fun _ => γ₁) (x := Sum.inl i)
      (T := {γ₁}) (fun y _ _ => mem_singleton_self _)
    rw [card_singleton] at this
    have := hLEcard i
    omega
  have hred_f : ∀ i, 3 ≤ (red L R D₀ (fun _ => γ₁) (Sum.inr i)).card := by
    intro i
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := fun _ => γ₁) (x := Sum.inr i)
      (T := {γ₁}) (fun y _ _ => mem_singleton_self _)
    rw [card_singleton] at this
    have := hLP i
    omega
  set m := n - 3 with hm
  have hred_f4 : ∀ p, 2 ≤ p → p < m →
      4 ≤ (red L R D₀ (fun _ => γ₁) (Sum.inr ((2 + p + 1 : ℕ) : ZMod n))).card := by
    intro p h2 hp
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := fun _ => γ₁)
      (x := Sum.inr ((2 + p + 1 : ℕ) : ZMod n)) (T := ∅) ?_
    · rw [card_empty] at this
      have := hLP ((2 + p + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      exfalso
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
  -- the set `T₀`
  obtain ⟨T₀, hT₀sub, hT₀card⟩ : ∃ T₀ ⊆ L (Sum.inr ((2 : ℕ) : ZMod n)) \ {γ₁},
      T₀.card = min 4 (L (Sum.inr ((2 : ℕ) : ZMod n)) \ {γ₁}).card :=
    exists_subset_card_eq (min_le_right _ _)
  have hLf2 : 3 ≤ (L (Sum.inr ((2 : ℕ) : ZMod n)) \ {γ₁}).card := by
    have := le_card_sdiff {γ₁} (L (Sum.inr ((2 : ℕ) : ZMod n)))
    rw [card_singleton] at this
    have := hLP ((2 : ℕ) : ZMod n)
    omega
  have hT₀le : T₀.card ≤ 4 := by rw [hT₀card]; omega
  -- Stage 1: the arc `e₃, …, eₙ₋₁, f₄, …, fₙ`
  let a : ℕ → Finset (Fin 10) := fun p =>
    if p = 1 then red L R D₀ (fun _ => γ₁) (Sum.inl ((2 + p : ℕ) : ZMod n)) \ T₀
    else red L R D₀ (fun _ => γ₁) (Sum.inl ((2 + p : ℕ) : ZMod n))
  let b : ℕ → Finset (Fin 10) := fun p => red L R D₀ (fun _ => γ₁) (Sum.inr ((2 + p + 1 : ℕ) : ZMod n))
  have haL : ∀ p, 1 ≤ p → p ≤ m →
      a p ⊆ red L R D₀ (fun _ => γ₁) (Sum.inl ((2 + p : ℕ) : ZMod n)) := by
    intro p _ _
    simp only [a]
    split_ifs
    · exact sdiff_subset
    · exact subset_refl _
  have hbL : ∀ p, 1 ≤ p → p ≤ m →
      b p ⊆ red L R D₀ (fun _ => γ₁) (Sum.inr ((2 + p + 1 : ℕ) : ZMod n)) :=
    fun p _ _ => subset_refl _
  have ha1 : 1 ≤ (a 1).card := by
    simp only [a, if_pos rfl]
    have := le_card_sdiff T₀ (red L R D₀ (fun _ => γ₁) (Sum.inl ((2 + 1 : ℕ) : ZMod n)))
    have := hred_e ((2 + 1 : ℕ) : ZMod n)
    omega
  have hb1 : 3 ≤ (b 1).card := hred_f _
  have ha2 : 3 ≤ (a 2).card := by
    simp only [a, if_neg (by norm_num : (2 : ℕ) ≠ 1)]
    have := hred_e ((2 + 2 : ℕ) : ZMod n)
    omega
  have hb2 : 4 ≤ (b 2).card := hred_f4 2 le_rfl (by omega)
  have ha : ∀ i, 3 ≤ i → i ≤ m → 5 ≤ (a i).card := by
    intro i h3 _
    simp only [a, if_neg (by omega : i ≠ 1)]
    exact hred_e _
  have hb : ∀ i, 2 ≤ i → i < m → 4 ≤ (b i).card := fun i h2 hi => hred_f4 i h2 hi
  have hbm : 3 ≤ (b m).card := hred_f _
  have hab : 3 ≤ (a 1 ∪ b 1).card := hb1.trans (card_le_card subset_union_right)
  obtain ⟨ψ₁, h₁, hψ₁out, hψ₁arc⟩ := h₀.arc hR hEE hEP hPPw 2 m (by omega) (by omega) a b
    haL hbL ha1 (by omega) ha2 hb2 ha hb hbm hab
  have notarc_inr : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → Sum.inr ((k : ℕ) : ZMod n) ∉ arcSet n 2 m := by
    intro k hk1 hk3 h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · exact Sum.inr_ne_inl h
    · rw [Sum.inr.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
  have hf1 : ψ₁ (Sum.inr ((1 : ℕ) : ZMod n)) = γ₁ := hψ₁out _ (notarc_inr 1 le_rfl (by norm_num))
  have hf3 : ψ₁ (Sum.inr ((3 : ℕ) : ZMod n)) = γ₁ := hψ₁out _ (notarc_inr 3 (by norm_num) le_rfl)
  have hD₀col₁ : ∀ y ∈ D₀, ψ₁ y = γ₁ := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hf1
    · exact hf3
  -- Stage 2: `eₙ = e₀`
  have hen : 1 ≤ (red L R (D₀ ∪ arcSet n 2 m) ψ₁ (Sum.inl ((0 : ℕ) : ZMod n))).card := by
    have key := card_red_ge (L := L) (R := R) (D := D₀ ∪ arcSet n 2 m) (ψ := ψ₁)
      (x := Sum.inl ((0 : ℕ) : ZMod n))
      (T := {ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 4) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((2 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n)),
        γ₁}) ?_
    · have h5 : ({ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 4) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((2 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n)),
        γ₁} : Finset (Fin 10)).card ≤ 5 := card_le_five
      have := hLEcard ((0 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      rcases mem_union.1 hy with hy | hy
      · rw [hD₀col₁ y hy]; simp
      · rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
        · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
          rcases (by omega : p = n - 3 ∨ p = n - 4) with rfl | rfl <;> simp
        · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
          rcases (by omega : p = n - 3 ∨ p = n - 4) with rfl | rfl <;> simp
  obtain ⟨c₀, hc₀⟩ := card_pos.1 hen
  obtain ⟨ψ₂, h₂, hψ₂x, hψ₂o⟩ := h₁.single' hR hirr hc₀
  have hD₀col₂ : ∀ y ∈ D₀, ψ₂ y = γ₁ := by
    intro y hy
    rw [hψ₂o y ?_, hD₀col₁ y hy]
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp
  -- Stage 3: `e₂`
  have he2 : 1 ≤ (red L R (insert (Sum.inl ((0 : ℕ) : ZMod n)) (D₀ ∪ arcSet n 2 m)) ψ₂
      (Sum.inl ((2 : ℕ) : ZMod n))).card := by
    have key := card_red_ge (L := L) (R := R)
      (D := insert (Sum.inl ((0 : ℕ) : ZMod n)) (D₀ ∪ arcSet n 2 m)) (ψ := ψ₂)
      (x := Sum.inl ((2 : ℕ) : ZMod n))
      (T := {ψ₂ (Sum.inl ((0 : ℕ) : ZMod n)), ψ₂ (Sum.inl ((2 + 1 : ℕ) : ZMod n)),
        ψ₂ (Sum.inl ((2 + 2 : ℕ) : ZMod n)), ψ₂ (Sum.inr ((2 + 1 + 1 : ℕ) : ZMod n)), γ₁}) ?_
    · have h5 : ({ψ₂ (Sum.inl ((0 : ℕ) : ZMod n)), ψ₂ (Sum.inl ((2 + 1 : ℕ) : ZMod n)),
        ψ₂ (Sum.inl ((2 + 2 : ℕ) : ZMod n)), ψ₂ (Sum.inr ((2 + 1 + 1 : ℕ) : ZMod n)), γ₁} :
          Finset (Fin 10)).card ≤ 5 := card_le_five
      have := hLEcard ((2 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      rcases mem_insert.1 hy with rfl | hy
      · simp
      rcases mem_union.1 hy with hy | hy
      · rw [hD₀col₂ y hy]; simp
      · rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
        · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
          rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl <;> simp
        · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
          obtain rfl : p = 1 := by omega
          simp
  obtain ⟨c₂, hc₂⟩ := card_pos.1 he2
  obtain ⟨ψ₃, h₃, hψ₃x, hψ₃o⟩ := h₂.single' hR hirr hc₂
  have hD₀col₃ : ∀ y ∈ D₀, ψ₃ y = γ₁ := by
    intro y hy
    rw [hψ₃o y ?_, hD₀col₂ y hy]
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp
  -- Stage 4: `f₂`, from `T₀`
  set D₃ : Finset (HEdge n) := insert (Sum.inl ((2 : ℕ) : ZMod n))
    (insert (Sum.inl ((0 : ℕ) : ZMod n)) (D₀ ∪ arcSet n 2 m)) with hD₃
  have hψ₃e3 : ψ₃ (Sum.inl ((2 + 1 : ℕ) : ZMod n)) ∉ T₀ := by
    have e31 : ψ₃ (Sum.inl ((2 + 1 : ℕ) : ZMod n)) = ψ₁ (Sum.inl ((2 + 1 : ℕ) : ZMod n)) := by
      rw [hψ₃o _ (fun h => by have := inl_natCast_inj (by omega) (by omega) h; omega),
        hψ₂o _ (fun h => by have := inl_natCast_inj (by omega) (by omega) h; omega)]
    rw [e31]
    have := (hψ₁arc 1 le_rfl (by omega)).1
    simp only [a, if_pos rfl] at this
    exact (mem_sdiff.1 this).2
  have key : ∀ y ∈ D₃, R (Sum.inr ((2 : ℕ) : ZMod n)) y →
      ψ₃ y = γ₁ ∨ ψ₃ y = ψ₃ (Sum.inl ((2 : ℕ) : ZMod n)) ∨ ψ₃ y = ψ₃ (Sum.inl ((0 : ℕ) : ZMod n)) ∨
      ψ₃ y = ψ₃ (Sum.inl ((2 + 1 : ℕ) : ZMod n)) ∨
      (5 ≤ (L (Sum.inr ((2 : ℕ) : ZMod n))).card ∧ ψ₃ y = ψ₃ (Sum.inr ((2 + 2 + 1 : ℕ) : ZMod n))) := by
    intro y hy hxy
    rcases mem_insert.1 hy with rfl | hy
    · exact Or.inr (Or.inl rfl)
    rcases mem_insert.1 hy with rfl | hy
    · exact Or.inr (Or.inr (Or.inl rfl))
    rcases mem_union.1 hy with hy | hy
    · exact Or.inl (hD₀col₃ y hy)
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
      obtain rfl : p = 1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | ⟨h6, h5, -, h⟩
      · omega
      · omega
      · obtain rfl : p = 2 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, rfl⟩)))
  have hsub : ∀ c ∈ T₀, c ≠ ψ₃ (Sum.inl ((2 : ℕ) : ZMod n)) → c ≠ ψ₃ (Sum.inl ((0 : ℕ) : ZMod n)) →
      (5 ≤ (L (Sum.inr ((2 : ℕ) : ZMod n))).card → c ≠ ψ₃ (Sum.inr ((2 + 2 + 1 : ℕ) : ZMod n))) →
      c ∈ red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n)) := by
    intro c hc h1 h2 h3
    have hcL := mem_sdiff.1 (hT₀sub hc)
    rw [mem_singleton] at hcL
    refine mem_sdiff.2 ⟨hcL.1, fun hc' => ?_⟩
    obtain ⟨y, hy, hyc⟩ := mem_image.1 hc'
    have hy' := mem_filter.1 hy
    rcases key y hy'.1 hy'.2 with h | h | h | h | ⟨h5, h⟩
    · exact hcL.2 (by rw [← hyc, h])
    · exact h1 (by rw [← hyc, h])
    · exact h2 (by rw [← hyc, h])
    · exact hψ₃e3 (by rw [← h, hyc]; exact hc)
    · exact h3 h5 (by rw [← hyc, h])
  have hf2 : 1 ≤ (red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n))).card := by
    by_cases h4 : 4 ≤ (L (Sum.inr ((2 : ℕ) : ZMod n)) \ {γ₁}).card
    · have hT4 : T₀.card = 4 := by rw [hT₀card]; omega
      have hsub' : T₀ \ {ψ₃ (Sum.inl ((2 : ℕ) : ZMod n)), ψ₃ (Sum.inl ((0 : ℕ) : ZMod n)),
          ψ₃ (Sum.inr ((2 + 2 + 1 : ℕ) : ZMod n))} ⊆ red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n)) := by
        intro c hc
        rw [mem_sdiff, mem_insert, mem_insert, mem_singleton, not_or, not_or] at hc
        exact hsub c hc.1 hc.2.1 hc.2.2.1 (fun _ => hc.2.2.2)
      have := card_le_card hsub'
      have := le_card_sdiff {ψ₃ (Sum.inl ((2 : ℕ) : ZMod n)), ψ₃ (Sum.inl ((0 : ℕ) : ZMod n)),
          ψ₃ (Sum.inr ((2 + 2 + 1 : ℕ) : ZMod n))} T₀
      have h3 : ({ψ₃ (Sum.inl ((2 : ℕ) : ZMod n)), ψ₃ (Sum.inl ((0 : ℕ) : ZMod n)),
          ψ₃ (Sum.inr ((2 + 2 + 1 : ℕ) : ZMod n))} : Finset (Fin 10)).card ≤ 3 := card_le_three
      omega
    · push_neg at h4
      have hL4 : (L (Sum.inr ((2 : ℕ) : ZMod n))).card ≤ 4 := by
        have := le_card_sdiff {γ₁} (L (Sum.inr ((2 : ℕ) : ZMod n)))
        rw [card_singleton] at this
        omega
      have hsub' : T₀ \ {ψ₃ (Sum.inl ((2 : ℕ) : ZMod n)), ψ₃ (Sum.inl ((0 : ℕ) : ZMod n))} ⊆
          red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n)) := by
        intro c hc
        rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hc
        exact hsub c hc.1 hc.2.1 hc.2.2 (fun h5 => absurd h5 (by omega))
      have := card_le_card hsub'
      have := le_card_sdiff {ψ₃ (Sum.inl ((2 : ℕ) : ZMod n)), ψ₃ (Sum.inl ((0 : ℕ) : ZMod n))} T₀
      have h2 : ({ψ₃ (Sum.inl ((2 : ℕ) : ZMod n)), ψ₃ (Sum.inl ((0 : ℕ) : ZMod n))} :
          Finset (Fin 10)).card ≤ 2 := card_le_two
      omega
  obtain ⟨c₃, hc₃⟩ := card_pos.1 hf2
  obtain ⟨ψ₄, h₄, hψ₄x, hψ₄o⟩ := h₃.single' hR hirr hc₃
  have hD₀col₄ : ∀ y ∈ D₀, ψ₄ y = γ₁ := by
    intro y hy
    rw [hψ₄o y ?_, hD₀col₃ y hy]
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · intro h; have := inr_natCast_inj (by omega) (by omega) h; omega
    · intro h; have := inr_natCast_inj (by omega) (by omega) h; omega
  -- Stage 5: `e₁`
  set D₄ : Finset (HEdge n) := insert (Sum.inr ((2 : ℕ) : ZMod n)) D₃ with hD₄
  have he1 : 1 ≤ (red L R D₄ ψ₄ (Sum.inl ((1 : ℕ) : ZMod n))).card := by
    have key := card_red_ge (L := L) (R := R) (D := D₄) (ψ := ψ₄)
      (x := Sum.inl ((1 : ℕ) : ZMod n))
      (T := insert (ψ₄ (Sum.inr ((2 : ℕ) : ZMod n)))
        {ψ₄ (Sum.inl ((0 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((2 : ℕ) : ZMod n)),
        ψ₄ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₄ (Sum.inl ((2 + 1 : ℕ) : ZMod n)),
        ψ₄ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n)), γ₁}) ?_
    · have h6 : ({ψ₄ (Sum.inl ((0 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((2 : ℕ) : ZMod n)),
        ψ₄ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₄ (Sum.inl ((2 + 1 : ℕ) : ZMod n)),
        ψ₄ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n)), γ₁} : Finset (Fin 10)).card ≤ 6 :=
        card_le_six
      have h7 := card_insert_le (ψ₄ (Sum.inr ((2 : ℕ) : ZMod n)))
        ({ψ₄ (Sum.inl ((0 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((2 : ℕ) : ZMod n)),
        ψ₄ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₄ (Sum.inl ((2 + 1 : ℕ) : ZMod n)),
        ψ₄ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n)), γ₁} : Finset (Fin 10))
      omega
    · intro y hy hxy
      rcases mem_insert.1 hy with rfl | hy
      · simp
      rcases mem_insert.1 hy with rfl | hy
      · simp
      rcases mem_insert.1 hy with rfl | hy
      · simp
      rcases mem_union.1 hy with hy | hy
      · rw [hD₀col₄ y hy]; simp
      · rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
        · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
          rcases (by omega : p = 1 ∨ p = n - 3) with rfl | rfl <;> simp
        · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
          obtain rfl : p = n - 3 := by omega
          simp
  obtain ⟨c₄, hc₄⟩ := card_pos.1 he1
  obtain ⟨ψ₅, h₅, -, -⟩ := h₄.single' hR hirr hc₄
  -- all edges are coloured
  have huniv : insert (Sum.inl ((1 : ℕ) : ZMod n)) D₄ = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases x with i | i
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
        ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      · have := inl_mem_arcSet (n := n) (s := 2) (m := m) (p := k - 2) (by omega) (by omega)
        rw [show (2 + (k - 2) : ℕ) = k by omega] at this
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_right _ this))))
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
        ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | hk4
      · have := inr_mem_arcSet (n := n) (s := 2) (m := m) (p := m) (by omega) le_rfl
        have e : ((2 + m + 1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
          rw [show (2 + m + 1 : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
        rw [e] at this
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_right _ this))))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left _ (mem_insert_self _ _)))))
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))))))
      · have := inr_mem_arcSet (n := n) (s := 2) (m := m) (p := k - 3) (by omega) (by omega)
        rw [show (2 + (k - 3) + 1 : ℕ) = k by omega] at this
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_right _ this))))
  rw [huniv] at h₅
  exact ⟨ψ₅, h₅.univ_elim⟩

end CaseA

/- ### Scheme B: `|C₂ ∪ C₃| ≤ 2` or `|C₃ ∪ C₄| ≤ 2` -/

section CaseB

variable {n : ℕ} {L : HEdge n → Finset (Fin 10)} {R : HEdge n → HEdge n → Prop}

/-- Scheme B: `ψ(f₂) = ψ(f₄) = γ₂`, the arc `e₄, …, eₙ, f₅, …, f₁` by Lemma 2 (with
`T₀ ⊆ L(f₃) ∖ {γ₂}` also removed from `L(e₄)`), then `e₁` and either `e₃, f₃, e₂` (when
`|L(e₂)| ≥ 8`) or `e₂, f₃, e₃` (when `|L(e₃)| ≥ 8`) greedily. -/
theorem core_case_B (hn : 6 ≤ n) (C : ZMod n → Finset (Fin 10)) (hR : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨
      (j = i + 3 ∧ n = 6 ∧ 5 ≤ (L (Sum.inr i)).card ∧ 5 ≤ (L (Sum.inr j)).card))
    (hC : ∀ i, (C i).card ≤ 2) (hLE : ∀ i, L (Sum.inl i) = univ \ (C i ∪ C (i + 1)))
    (hLP : ∀ i, 4 ≤ (L (Sum.inr i)).card)
    (hγ₂ : ∃ γ, γ ∈ L (Sum.inr 2) ∧ γ ∈ L (Sum.inr 4))
    (hB : (C 2 ∪ C 3).card ≤ 2 ∨ (C 3 ∪ C 4).card ≤ 2) :
    ∃ ψ : HEdge n → Fin 10, (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨γ₂, hγ₂₂, hγ₂₄⟩ := hγ₂
  have hPPw : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6) :=
    fun i j h => (hPP i j h).imp_right (Or.imp_right fun h => ⟨h.1, h.2.1⟩)
  have c2 : ((2 : ℕ) : ZMod n) = 2 := Nat.cast_ofNat
  have c3 : ((3 : ℕ) : ZMod n) = 3 := Nat.cast_ofNat
  have c4 : ((4 : ℕ) : ZMod n) = 4 := Nat.cast_ofNat
  have hLEcard : ∀ i, 6 ≤ (L (Sum.inl i)).card := by
    intro i
    rw [hLE, card_univ_diff, Fintype.card_fin]
    have := card_union_le (C i) (C (i + 1))
    have := hC i
    have := hC (i + 1)
    omega
  have hLE2 : (C 2 ∪ C 3).card ≤ 2 → 8 ≤ (L (Sum.inl ((2 : ℕ) : ZMod n))).card := by
    intro h
    rw [c2, hLE, card_univ_diff, Fintype.card_fin, show (2 : ZMod n) + 1 = 3 by norm_num]
    omega
  have hLE3 : (C 3 ∪ C 4).card ≤ 2 → 8 ≤ (L (Sum.inl ((3 : ℕ) : ZMod n))).card := by
    intro h
    rw [c3, hLE, card_univ_diff, Fintype.card_fin, show (3 : ZMod n) + 1 = 4 by norm_num]
    omega
  -- Stage 0: `f₂, f₄ ↦ γ₂`
  set D₀ : Finset (HEdge n) := {Sum.inr ((2 : ℕ) : ZMod n), Sum.inr ((4 : ℕ) : ZMod n)} with hD₀
  have h₀ : GoodOn L R D₀ (fun _ => γ₂) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [hD₀, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [c2]; exact hγ₂₂
      · rw [c4]; exact hγ₂₄
    · intro x hx y hy hxy
      exfalso
      simp only [hD₀, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hirr _ hxy
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · exact hirr _ hxy
  have hred_e : ∀ i, 5 ≤ (red L R D₀ (fun _ => γ₂) (Sum.inl i)).card := by
    intro i
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := fun _ => γ₂) (x := Sum.inl i)
      (T := {γ₂}) (fun y _ _ => mem_singleton_self _)
    rw [card_singleton] at this
    have := hLEcard i
    omega
  have hred_f : ∀ i, 3 ≤ (red L R D₀ (fun _ => γ₂) (Sum.inr i)).card := by
    intro i
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := fun _ => γ₂) (x := Sum.inr i)
      (T := {γ₂}) (fun y _ _ => mem_singleton_self _)
    rw [card_singleton] at this
    have := hLP i
    omega
  set m := n - 3 with hm
  have hred_f4 : ∀ p, 2 ≤ p → p < m →
      4 ≤ (red L R D₀ (fun _ => γ₂) (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))).card := by
    intro p h2 hp
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := fun _ => γ₂)
      (x := Sum.inr ((3 + p + 1 : ℕ) : ZMod n)) (T := ∅) ?_
    · rw [card_empty] at this
      have := hLP ((3 + p + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      exfalso
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
  obtain ⟨T₀, hT₀sub, hT₀card⟩ : ∃ T₀ ⊆ L (Sum.inr ((3 : ℕ) : ZMod n)) \ {γ₂},
      T₀.card = min 4 (L (Sum.inr ((3 : ℕ) : ZMod n)) \ {γ₂}).card :=
    exists_subset_card_eq (min_le_right _ _)
  have hLf3 : 3 ≤ (L (Sum.inr ((3 : ℕ) : ZMod n)) \ {γ₂}).card := by
    have := le_card_sdiff {γ₂} (L (Sum.inr ((3 : ℕ) : ZMod n)))
    rw [card_singleton] at this
    have := hLP ((3 : ℕ) : ZMod n)
    omega
  have hT₀le : T₀.card ≤ 4 := by rw [hT₀card]; omega
  -- Stage 1: the arc `e₄, …, eₙ, f₅, …, f₁`
  let a : ℕ → Finset (Fin 10) := fun p =>
    if p = 1 then red L R D₀ (fun _ => γ₂) (Sum.inl ((3 + p : ℕ) : ZMod n)) \ T₀
    else red L R D₀ (fun _ => γ₂) (Sum.inl ((3 + p : ℕ) : ZMod n))
  let b : ℕ → Finset (Fin 10) := fun p => red L R D₀ (fun _ => γ₂) (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))
  have haL : ∀ p, 1 ≤ p → p ≤ m →
      a p ⊆ red L R D₀ (fun _ => γ₂) (Sum.inl ((3 + p : ℕ) : ZMod n)) := by
    intro p _ _
    simp only [a]
    split_ifs
    · exact sdiff_subset
    · exact subset_refl _
  have hbL : ∀ p, 1 ≤ p → p ≤ m →
      b p ⊆ red L R D₀ (fun _ => γ₂) (Sum.inr ((3 + p + 1 : ℕ) : ZMod n)) :=
    fun p _ _ => subset_refl _
  have ha1 : 1 ≤ (a 1).card := by
    simp only [a, if_pos rfl]
    have := le_card_sdiff T₀ (red L R D₀ (fun _ => γ₂) (Sum.inl ((3 + 1 : ℕ) : ZMod n)))
    have := hred_e ((3 + 1 : ℕ) : ZMod n)
    omega
  have hb1 : 3 ≤ (b 1).card := hred_f _
  have ha2 : 3 ≤ (a 2).card := by
    simp only [a, if_neg (by norm_num : (2 : ℕ) ≠ 1)]
    have := hred_e ((3 + 2 : ℕ) : ZMod n)
    omega
  have hb2 : 4 ≤ (b 2).card := hred_f4 2 le_rfl (by omega)
  have ha : ∀ i, 3 ≤ i → i ≤ m → 5 ≤ (a i).card := by
    intro i h3 _
    simp only [a, if_neg (by omega : i ≠ 1)]
    exact hred_e _
  have hb : ∀ i, 2 ≤ i → i < m → 4 ≤ (b i).card := fun i h2 hi => hred_f4 i h2 hi
  have hbm : 3 ≤ (b m).card := hred_f _
  have hab : 3 ≤ (a 1 ∪ b 1).card := hb1.trans (card_le_card subset_union_right)
  obtain ⟨ψ₁, h₁, hψ₁out, hψ₁arc⟩ := h₀.arc hR hEE hEP hPPw 3 m (by omega) (by omega) a b
    haL hbL ha1 (by omega) ha2 hb2 ha hb hbm hab
  have notarc_inr : ∀ k : ℕ, 2 ≤ k → k ≤ 4 → Sum.inr ((k : ℕ) : ZMod n) ∉ arcSet n 3 m := by
    intro k hk1 hk3 h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · exact Sum.inr_ne_inl h
    · rw [Sum.inr.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
  have hD₀col₁ : ∀ y ∈ D₀, ψ₁ y = γ₂ := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hψ₁out _ (notarc_inr 2 le_rfl (by norm_num))
    · exact hψ₁out _ (notarc_inr 4 (by norm_num) le_rfl)
  -- Stage 2: `e₁`
  have he1 : 1 ≤ (red L R (D₀ ∪ arcSet n 3 m) ψ₁ (Sum.inl ((1 : ℕ) : ZMod n))).card := by
    have key := card_red_ge (L := L) (R := R) (D := D₀ ∪ arcSet n 3 m) (ψ := ψ₁)
      (x := Sum.inl ((1 : ℕ) : ZMod n))
      (T := {ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)),
        γ₂}) ?_
    · have h5 : ({ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)),
        γ₂} : Finset (Fin 10)).card ≤ 5 := card_le_five
      have := hLEcard ((1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      rcases mem_union.1 hy with hy | hy
      · rw [hD₀col₁ y hy]; simp
      · rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
        · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
          rcases (by omega : p = n - 3 ∨ p = n - 4) with rfl | rfl <;> simp
        · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
          rcases (by omega : p = n - 3 ∨ p = n - 4) with rfl | rfl <;> simp
  obtain ⟨c₁, hc₁⟩ := card_pos.1 he1
  obtain ⟨ψ₂, h₂, hψ₂x, hψ₂o⟩ := h₁.single' hR hirr hc₁
  have hD₀col₂ : ∀ y ∈ D₀, ψ₂ y = γ₂ := by
    intro y hy
    rw [hψ₂o y ?_, hD₀col₁ y hy]
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp
  set D₂ : Finset (HEdge n) := insert (Sum.inl ((1 : ℕ) : ZMod n)) (D₀ ∪ arcSet n 3 m) with hD₂
  -- `e₄`'s colour avoids `T₀`, at every later stage
  have hψ₂e4 : ψ₂ (Sum.inl ((3 + 1 : ℕ) : ZMod n)) ∉ T₀ := by
    rw [hψ₂o _ (fun h => by have := inl_natCast_inj (by omega) (by omega) h; omega)]
    have := (hψ₁arc 1 le_rfl (by omega)).1
    simp only [a, if_pos rfl] at this
    exact (mem_sdiff.1 this).2
  -- the arc edges conflicting with `f₃`: `e₄`, and for `n = 6` the diameter `f₀`
  have keyarc : ∀ y ∈ arcSet n 3 m, R (Sum.inr ((3 : ℕ) : ZMod n)) y →
      y = Sum.inl ((3 + 1 : ℕ) : ZMod n) ∨
      (5 ≤ (L (Sum.inr ((3 : ℕ) : ZMod n))).card ∧ y = Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n)) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
      obtain rfl : p = 1 := by omega
      exact Or.inl rfl
    · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | ⟨h6, h5, -, h⟩
      · omega
      · omega
      · obtain rfl : p = 2 := by omega
        exact Or.inr ⟨h5, rfl⟩
  -- the `T₀` argument for `f₃`, for any good stage `D ⊇ D₂` whose colouring agrees with `ψ₂`
  -- on `D₂`, given the colours of the two other seam edges already coloured
  have hf3 : ∀ (D : Finset (HEdge n)) (ψ : HEdge n → Fin 10) (u : HEdge n),
      D = insert u D₂ → (∀ y ∈ D₂, ψ y = ψ₂ y) →
      1 ≤ (red L R D ψ (Sum.inr ((3 : ℕ) : ZMod n))).card := by
    intro D ψ u hD hψ
    have key : ∀ y ∈ D, R (Sum.inr ((3 : ℕ) : ZMod n)) y →
        ψ y = γ₂ ∨ ψ y = ψ u ∨ ψ y = ψ (Sum.inl ((1 : ℕ) : ZMod n)) ∨
        ψ y = ψ₂ (Sum.inl ((3 + 1 : ℕ) : ZMod n)) ∨
        (5 ≤ (L (Sum.inr ((3 : ℕ) : ZMod n))).card ∧ ψ y = ψ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))) := by
      intro y hy hxy
      rw [hD] at hy
      rcases mem_insert.1 hy with rfl | hy
      · exact Or.inr (Or.inl rfl)
      have hy₂ := hy
      rcases mem_insert.1 hy with rfl | hy
      · exact Or.inr (Or.inr (Or.inl rfl))
      rcases mem_union.1 hy with hy | hy
      · rw [hψ y hy₂]; exact Or.inl (hD₀col₂ y hy)
      · rcases keyarc y hy hxy with rfl | ⟨h5, rfl⟩
        · rw [hψ _ hy₂]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, rfl⟩)))
    have hsub : ∀ c ∈ T₀, c ≠ ψ u → c ≠ ψ (Sum.inl ((1 : ℕ) : ZMod n)) →
        (5 ≤ (L (Sum.inr ((3 : ℕ) : ZMod n))).card → c ≠ ψ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))) →
        c ∈ red L R D ψ (Sum.inr ((3 : ℕ) : ZMod n)) := by
      intro c hc h1 h2 h3
      have hcL := mem_sdiff.1 (hT₀sub hc)
      rw [mem_singleton] at hcL
      refine mem_sdiff.2 ⟨hcL.1, fun hc' => ?_⟩
      obtain ⟨y, hy, hyc⟩ := mem_image.1 hc'
      have hy' := mem_filter.1 hy
      rcases key y hy'.1 hy'.2 with h | h | h | h | ⟨h5, h⟩
      · exact hcL.2 (by rw [← hyc, h])
      · exact h1 (by rw [← hyc, h])
      · exact h2 (by rw [← hyc, h])
      · exact hψ₂e4 (by rw [← h, hyc]; exact hc)
      · exact h3 h5 (by rw [← hyc, h])
    by_cases h4 : 4 ≤ (L (Sum.inr ((3 : ℕ) : ZMod n)) \ {γ₂}).card
    · have hT4 : T₀.card = 4 := by rw [hT₀card]; omega
      have hsub' : T₀ \ {ψ u, ψ (Sum.inl ((1 : ℕ) : ZMod n)), ψ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} ⊆
          red L R D ψ (Sum.inr ((3 : ℕ) : ZMod n)) := by
        intro c hc
        rw [mem_sdiff, mem_insert, mem_insert, mem_singleton, not_or, not_or] at hc
        exact hsub c hc.1 hc.2.1 hc.2.2.1 (fun _ => hc.2.2.2)
      have := card_le_card hsub'
      have := le_card_sdiff {ψ u, ψ (Sum.inl ((1 : ℕ) : ZMod n)), ψ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} T₀
      have h3 : ({ψ u, ψ (Sum.inl ((1 : ℕ) : ZMod n)), ψ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} :
          Finset (Fin 10)).card ≤ 3 :=
        card_le_three
      omega
    · push_neg at h4
      have hL4 : (L (Sum.inr ((3 : ℕ) : ZMod n))).card ≤ 4 := by
        have := le_card_sdiff {γ₂} (L (Sum.inr ((3 : ℕ) : ZMod n)))
        rw [card_singleton] at this
        omega
      have hsub' : T₀ \ {ψ u, ψ (Sum.inl ((1 : ℕ) : ZMod n))} ⊆ red L R D ψ (Sum.inr ((3 : ℕ) : ZMod n)) := by
        intro c hc
        rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hc
        exact hsub c hc.1 hc.2.1 hc.2.2 (fun h5 => absurd h5 (by omega))
      have := card_le_card hsub'
      have := le_card_sdiff {ψ u, ψ (Sum.inl ((1 : ℕ) : ZMod n))} T₀
      have h2 : ({ψ u, ψ (Sum.inl ((1 : ℕ) : ZMod n))} : Finset (Fin 10)).card ≤ 2 := card_le_two
      omega
  -- everything is coloured once `e₂, e₃, f₃` are added to `D₂`
  have huniv : ∀ D : Finset (HEdge n), D₂ ⊆ D → Sum.inl ((2 : ℕ) : ZMod n) ∈ D →
      Sum.inl ((3 : ℕ) : ZMod n) ∈ D → Sum.inr ((3 : ℕ) : ZMod n) ∈ D → D = univ := by
    intro D hD h2 h3 h3'
    have hD₀D : D₀ ⊆ D := fun y hy => hD (mem_insert_of_mem (mem_union_left _ hy))
    have harc : arcSet n 3 m ⊆ D := fun y hy => hD (mem_insert_of_mem (mem_union_right _ hy))
    refine eq_univ_of_forall fun x => ?_
    rcases x with i | i
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
        ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | hk4
      · have := inl_mem_arcSet (n := n) (s := 3) (m := m) (p := m) (by omega) le_rfl
        have e : ((3 + m : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
          rw [show (3 + m : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
        rw [e] at this
        exact harc this
      · exact hD (mem_insert_self _ _)
      · exact h2
      · exact h3
      · have := inl_mem_arcSet (n := n) (s := 3) (m := m) (p := k - 3) (by omega) (by omega)
        rw [show (3 + (k - 3) : ℕ) = k by omega] at this
        exact harc this
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
        ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
        rfl | rfl | rfl | rfl | rfl | hk5
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := n - 4) (by omega) (by omega)
        have e : ((3 + (n - 4) + 1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
          rw [show (3 + (n - 4) + 1 : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
        rw [e] at this
        exact harc this
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := m) (by omega) le_rfl
        have e : ((3 + m + 1 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
          rw [show (3 + m + 1 : ℕ) = n + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add]
        rw [e] at this
        exact harc this
      · exact hD₀D (mem_insert_self _ _)
      · exact h3'
      · exact hD₀D (mem_insert_of_mem (mem_singleton_self _))
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := k - 4) (by omega) (by omega)
        rw [show (3 + (k - 4) + 1 : ℕ) = k by omega] at this
        exact harc this
  -- the arc edges conflicting with `e₂` and with `e₃`
  have keyE2 : ∀ y ∈ arcSet n 3 m, R (Sum.inl ((2 : ℕ) : ZMod n)) y →
      y = Sum.inl ((3 + 1 : ℕ) : ZMod n) ∨ y = Sum.inl ((3 + (n - 3) : ℕ) : ZMod n) ∨
      y = Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
      rcases (by omega : p = 1 ∨ p = n - 3) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
      obtain rfl : p = n - 3 := by omega
      exact Or.inr (Or.inr rfl)
  have keyE3 : ∀ y ∈ arcSet n 3 m, R (Sum.inl ((3 : ℕ) : ZMod n)) y →
      y = Sum.inl ((3 + 1 : ℕ) : ZMod n) ∨ y = Sum.inl ((3 + 2 : ℕ) : ZMod n) ∨
      y = Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
      rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
      obtain rfl : p = 1 := by omega
      exact Or.inr (Or.inr rfl)
  have hne23 : (Sum.inl ((2 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inl ((3 : ℕ) : ZMod n) :=
    fun h => by have := inl_natCast_inj (by omega) (by omega) h; omega
  have hne21 : (Sum.inl ((2 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inl ((1 : ℕ) : ZMod n) :=
    fun h => by have := inl_natCast_inj (by omega) (by omega) h; omega
  have hne31 : (Sum.inl ((3 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inl ((1 : ℕ) : ZMod n) :=
    fun h => by have := inl_natCast_inj (by omega) (by omega) h; omega
  have hD₂ne : ∀ y ∈ D₂, y ≠ Sum.inl ((2 : ℕ) : ZMod n) ∧ y ≠ Sum.inl ((3 : ℕ) : ZMod n) ∧
      y ≠ Sum.inr ((3 : ℕ) : ZMod n) := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact ⟨hne21.symm, hne31.symm, by simp⟩
    rcases mem_union.1 hy with hy | hy
    · simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ⟨by simp, by simp, fun h => by have := inr_natCast_inj (by omega) (by omega) h; omega⟩
      · exact ⟨by simp, by simp, fun h => by have := inr_natCast_inj (by omega) (by omega) h; omega⟩
    · rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
      · refine ⟨fun h => ?_, fun h => ?_, by simp⟩
        · rw [Sum.inl.injEq] at h
          rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
        · rw [Sum.inl.injEq] at h
          rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
      · refine ⟨by simp, by simp, fun h => ?_⟩
        rw [Sum.inr.injEq] at h
        rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
  rcases hB with hB | hB
  · -- Variant B1: `e₃, f₃, e₂`
    have he3 : 1 ≤ (red L R D₂ ψ₂ (Sum.inl ((3 : ℕ) : ZMod n))).card := by
      have key := card_red_ge (L := L) (R := R) (D := D₂) (ψ := ψ₂)
        (x := Sum.inl ((3 : ℕ) : ZMod n))
        (T := {ψ₂ (Sum.inl ((1 : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + 1 : ℕ) : ZMod n)),
          ψ₂ (Sum.inl ((3 + 2 : ℕ) : ZMod n)), ψ₂ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)), γ₂}) ?_
      · have h5 : ({ψ₂ (Sum.inl ((1 : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + 1 : ℕ) : ZMod n)),
          ψ₂ (Sum.inl ((3 + 2 : ℕ) : ZMod n)), ψ₂ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)), γ₂} :
            Finset (Fin 10)).card ≤ 5 := card_le_five
        have := hLEcard ((3 : ℕ) : ZMod n)
        omega
      · intro y hy hxy
        rcases mem_insert.1 hy with rfl | hy
        · simp
        rcases mem_union.1 hy with hy | hy
        · rw [hD₀col₂ y hy]; simp
        · rcases keyE3 y hy hxy with rfl | rfl | rfl <;> simp
    obtain ⟨c₃, hc₃⟩ := card_pos.1 he3
    obtain ⟨ψ₃, h₃, hψ₃x, hψ₃o⟩ := h₂.single' hR hirr hc₃
    have hψ₃₂ : ∀ y ∈ D₂, ψ₃ y = ψ₂ y := fun y hy => hψ₃o y (hD₂ne y hy).2.1
    have hf3'' := hf3 (insert (Sum.inl ((3 : ℕ) : ZMod n)) D₂) ψ₃ (Sum.inl ((3 : ℕ) : ZMod n)) rfl hψ₃₂
    obtain ⟨c₃', hc₃'⟩ := card_pos.1 hf3''
    obtain ⟨ψ₄, h₄, hψ₄x, hψ₄o⟩ := h₃.single' hR hirr hc₃'
    have hψ₄₂ : ∀ y ∈ D₂, ψ₄ y = ψ₂ y := fun y hy => by
      rw [hψ₄o y (hD₂ne y hy).2.2, hψ₃₂ y hy]
    have hD₀col₄ : ∀ y ∈ D₀, ψ₄ y = γ₂ := fun y hy => by
      rw [hψ₄₂ y (mem_insert_of_mem (mem_union_left _ hy))]; exact hD₀col₂ y hy
    have he2 : 1 ≤ (red L R (insert (Sum.inr ((3 : ℕ) : ZMod n))
        (insert (Sum.inl ((3 : ℕ) : ZMod n)) D₂)) ψ₄ (Sum.inl ((2 : ℕ) : ZMod n))).card := by
      have key := card_red_ge (L := L) (R := R)
        (D := insert (Sum.inr ((3 : ℕ) : ZMod n)) (insert (Sum.inl ((3 : ℕ) : ZMod n)) D₂)) (ψ := ψ₄)
        (x := Sum.inl ((2 : ℕ) : ZMod n))
        (T := insert (ψ₄ (Sum.inr ((3 : ℕ) : ZMod n)))
          {ψ₄ (Sum.inl ((3 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((1 : ℕ) : ZMod n)),
          ψ₄ (Sum.inl ((3 + 1 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)),
          ψ₄ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)), γ₂}) ?_
      · have h6 : ({ψ₄ (Sum.inl ((3 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((1 : ℕ) : ZMod n)),
          ψ₄ (Sum.inl ((3 + 1 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)),
          ψ₄ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)), γ₂} : Finset (Fin 10)).card ≤ 6 :=
          card_le_six
        have h7 := card_insert_le (ψ₄ (Sum.inr ((3 : ℕ) : ZMod n)))
          ({ψ₄ (Sum.inl ((3 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((1 : ℕ) : ZMod n)),
          ψ₄ (Sum.inl ((3 + 1 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)),
          ψ₄ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)), γ₂} : Finset (Fin 10))
        have := hLE2 hB
        omega
      · intro y hy hxy
        rcases mem_insert.1 hy with rfl | hy
        · simp
        rcases mem_insert.1 hy with rfl | hy
        · simp
        rcases mem_insert.1 hy with rfl | hy
        · simp
        rcases mem_union.1 hy with hy | hy
        · rw [hD₀col₄ y hy]; simp
        · rcases keyE2 y hy hxy with rfl | rfl | rfl <;> simp
    obtain ⟨c₂, hc₂⟩ := card_pos.1 he2
    obtain ⟨ψ₅, h₅, -, -⟩ := h₄.single' hR hirr hc₂
    rw [huniv _ (fun y hy => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hy)))
      (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
      (mem_insert_of_mem (mem_insert_self _ _))] at h₅
    exact ⟨ψ₅, h₅.univ_elim⟩
  · -- Variant B2: `e₂, f₃, e₃`
    have he2 : 1 ≤ (red L R D₂ ψ₂ (Sum.inl ((2 : ℕ) : ZMod n))).card := by
      have key := card_red_ge (L := L) (R := R) (D := D₂) (ψ := ψ₂)
        (x := Sum.inl ((2 : ℕ) : ZMod n))
        (T := {ψ₂ (Sum.inl ((1 : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + 1 : ℕ) : ZMod n)),
          ψ₂ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₂ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)),
          γ₂}) ?_
      · have h5 : ({ψ₂ (Sum.inl ((1 : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + 1 : ℕ) : ZMod n)),
          ψ₂ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₂ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)),
          γ₂} : Finset (Fin 10)).card ≤ 5 := card_le_five
        have := hLEcard ((2 : ℕ) : ZMod n)
        omega
      · intro y hy hxy
        rcases mem_insert.1 hy with rfl | hy
        · simp
        rcases mem_union.1 hy with hy | hy
        · rw [hD₀col₂ y hy]; simp
        · rcases keyE2 y hy hxy with rfl | rfl | rfl <;> simp
    obtain ⟨c₂, hc₂⟩ := card_pos.1 he2
    obtain ⟨ψ₃, h₃, hψ₃x, hψ₃o⟩ := h₂.single' hR hirr hc₂
    have hψ₃₂ : ∀ y ∈ D₂, ψ₃ y = ψ₂ y := fun y hy => hψ₃o y (hD₂ne y hy).1
    have hf3'' := hf3 (insert (Sum.inl ((2 : ℕ) : ZMod n)) D₂) ψ₃ (Sum.inl ((2 : ℕ) : ZMod n)) rfl hψ₃₂
    obtain ⟨c₃', hc₃'⟩ := card_pos.1 hf3''
    obtain ⟨ψ₄, h₄, hψ₄x, hψ₄o⟩ := h₃.single' hR hirr hc₃'
    have hψ₄₂ : ∀ y ∈ D₂, ψ₄ y = ψ₂ y := fun y hy => by
      rw [hψ₄o y (hD₂ne y hy).2.2, hψ₃₂ y hy]
    have hD₀col₄ : ∀ y ∈ D₀, ψ₄ y = γ₂ := fun y hy => by
      rw [hψ₄₂ y (mem_insert_of_mem (mem_union_left _ hy))]; exact hD₀col₂ y hy
    have he3 : 1 ≤ (red L R (insert (Sum.inr ((3 : ℕ) : ZMod n))
        (insert (Sum.inl ((2 : ℕ) : ZMod n)) D₂)) ψ₄ (Sum.inl ((3 : ℕ) : ZMod n))).card := by
      have key := card_red_ge (L := L) (R := R)
        (D := insert (Sum.inr ((3 : ℕ) : ZMod n)) (insert (Sum.inl ((2 : ℕ) : ZMod n)) D₂)) (ψ := ψ₄)
        (x := Sum.inl ((3 : ℕ) : ZMod n))
        (T := insert (ψ₄ (Sum.inr ((3 : ℕ) : ZMod n)))
          {ψ₄ (Sum.inl ((2 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((1 : ℕ) : ZMod n)),
          ψ₄ (Sum.inl ((3 + 1 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((3 + 2 : ℕ) : ZMod n)),
          ψ₄ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)), γ₂}) ?_
      · have h6 : ({ψ₄ (Sum.inl ((2 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((1 : ℕ) : ZMod n)),
          ψ₄ (Sum.inl ((3 + 1 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((3 + 2 : ℕ) : ZMod n)),
          ψ₄ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)), γ₂} : Finset (Fin 10)).card ≤ 6 :=
          card_le_six
        have h7 := card_insert_le (ψ₄ (Sum.inr ((3 : ℕ) : ZMod n)))
          ({ψ₄ (Sum.inl ((2 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((1 : ℕ) : ZMod n)),
          ψ₄ (Sum.inl ((3 + 1 : ℕ) : ZMod n)), ψ₄ (Sum.inl ((3 + 2 : ℕ) : ZMod n)),
          ψ₄ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)), γ₂} : Finset (Fin 10))
        have := hLE3 hB
        omega
      · intro y hy hxy
        rcases mem_insert.1 hy with rfl | hy
        · simp
        rcases mem_insert.1 hy with rfl | hy
        · simp
        rcases mem_insert.1 hy with rfl | hy
        · simp
        rcases mem_union.1 hy with hy | hy
        · rw [hD₀col₄ y hy]; simp
        · rcases keyE3 y hy hxy with rfl | rfl | rfl <;> simp
    obtain ⟨c₃, hc₃⟩ := card_pos.1 he3
    obtain ⟨ψ₅, h₅, -, -⟩ := h₄.single' hR hirr hc₃
    rw [huniv _ (fun y hy => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hy)))
      (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_self _ _))] at h₅
    exact ⟨ψ₅, h₅.univ_elim⟩

end CaseB

/- ### HHT Subcase 4b, by a different route: `C₁ ∩ C₂ = {α₁}`, `|C₁ ∪ C₂| = 3` -/

section Case4b

variable {n : ℕ} {L : HEdge n → Finset (Fin 10)} {R : HEdge n → HEdge n → Prop}

/-- The reduced list contains `L x ∖ T` when `T` covers the colours of the coloured neighbours
of `x` that lie in `L x`. -/
lemma sdiff_subset_red {D : Finset (HEdge n)} {ψ : HEdge n → Fin 10} {x : HEdge n}
    {T : Finset (Fin 10)} (hT : ∀ y ∈ D, R x y → ψ y ∈ T ∨ ψ y ∉ L x) :
    L x \ T ⊆ red L R D ψ x := by
  intro c hc
  rw [mem_sdiff] at hc
  refine mem_sdiff.2 ⟨hc.1, fun hc' => ?_⟩
  obtain ⟨y, hy, hyc⟩ := mem_image.1 hc'
  have hy' := mem_filter.1 hy
  rcases hT y hy'.1 hy'.2 with h | h
  · exact hc.2 (by rw [← hyc]; exact h)
  · exact h (by rw [hyc]; exact hc.1)

/-- `card_red_ge` with colours outside `L x` ignored. -/
lemma card_red_ge' {D : Finset (HEdge n)} {ψ : HEdge n → Fin 10} {x : HEdge n}
    {T : Finset (Fin 10)} (hT : ∀ y ∈ D, R x y → ψ y ∈ T ∨ ψ y ∉ L x) :
    (L x).card - T.card ≤ (red L R D ψ x).card := by
  have hsub : L x \ T ⊆ red L R D ψ x := by
    intro c hc
    rw [mem_sdiff] at hc
    refine mem_sdiff.2 ⟨hc.1, fun hc' => ?_⟩
    obtain ⟨y, hy, hyc⟩ := mem_image.1 hc'
    have hy' := mem_filter.1 hy
    rcases hT y hy'.1 hy'.2 with h | h
    · exact hc.2 (by rw [← hyc]; exact h)
    · exact h (by rw [hyc]; exact hc.1)
  exact (le_card_sdiff T (L x)).trans (card_le_card hsub)

/-- HHT Subcase 4b (p. 158) in our indexing, by a different route:
`α₁ ∈ C₁ ∩ C₂` goes on `e₃`, `γ₂` on `f₂, f₄`; the arc `e₄, …, eₙ, f₅, …, f₁` by Lemma 2 with
the other colour `β₁` of `C₁` removed from `L(e₄)` (this step is not in HHT's text;
without it `e₁, e₂` can be
left with the same single colour); then `f₃`, and `e₁, e₂` from lists `A, B` with
`|A ∪ B| ≥ 2` (`β₁ ∈ B ∖ A`, or `|A| ≥ 2` when `β₁ ∈ {γ₂, ψ(f₃)}`). -/
theorem core_case_4b (hn : 6 ≤ n) (C : ZMod n → Finset (Fin 10)) (hR : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨
      (j = i + 3 ∧ n = 6 ∧ 5 ≤ (L (Sum.inr i)).card ∧ 5 ≤ (L (Sum.inr j)).card))
    (hC : ∀ i, (C i).card ≤ 2) (hLE : ∀ i, L (Sum.inl i) = univ \ (C i ∪ C (i + 1)))
    (hLP : ∀ i, 4 ≤ (L (Sum.inr i)).card) (hCP : ∀ i, Disjoint (C i) (L (Sum.inr i)))
    (h13 : Disjoint (C 1) (C 3)) (h24 : Disjoint (C 2) (C 4))
    (hγ₂ : ∃ γ, γ ∈ L (Sum.inr 2) ∧ γ ∈ L (Sum.inr 4))
    (α₁ β₁ : Fin 10) (hα₁ : α₁ ∈ C 1) (hα₂ : α₁ ∈ C 2) (hβ₁ : β₁ ∈ C 1) (hαβ : α₁ ≠ β₁)
    (hβ₂ : β₁ ∉ C 2) :
    ∃ ψ : HEdge n → Fin 10, (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨γ₂, hγ₂₂, hγ₂₄⟩ := hγ₂
  have hPPw : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6) :=
    fun i j h => (hPP i j h).imp_right (Or.imp_right fun h => ⟨h.1, h.2.1⟩)
  have c0 : ((0 : ℕ) : ZMod n) = 0 := Nat.cast_zero
  have c1 : ((1 : ℕ) : ZMod n) = 1 := Nat.cast_one
  have c2 : ((2 : ℕ) : ZMod n) = 2 := Nat.cast_ofNat
  have c3 : ((3 : ℕ) : ZMod n) = 3 := Nat.cast_ofNat
  have c4 : ((4 : ℕ) : ZMod n) = 4 := Nat.cast_ofNat
  have hLEcard : ∀ i, 6 ≤ (L (Sum.inl i)).card := by
    intro i
    rw [hLE, card_univ_diff, Fintype.card_fin]
    have := card_union_le (C i) (C (i + 1))
    have := hC i
    have := hC (i + 1)
    omega
  -- `|C₁ ∪ C₂| ≤ 3`, so `|L(e₁)| ≥ 7`
  have hLE1 : 7 ≤ (L (Sum.inl ((1 : ℕ) : ZMod n))).card := by
    rw [c1, hLE, card_univ_diff, Fintype.card_fin, one_add_one_eq_two]
    have hsub : C 1 ∪ C 2 ⊆ C 1 ∪ (C 2).erase α₁ := by
      intro c hc
      rcases mem_union.1 hc with hc | hc
      · exact mem_union_left _ hc
      · by_cases hcα : c = α₁
        · subst hcα; exact mem_union_left _ hα₁
        · exact mem_union_right _ (mem_erase.2 ⟨hcα, hc⟩)
    have h1 := card_le_card hsub
    have h3 := card_union_le (C 1) ((C 2).erase α₁)
    have h4 := card_erase_of_mem hα₂
    have := hC 1
    have := hC 2
    omega
  have hγα : γ₂ ≠ α₁ := fun h => disjoint_left.1 (hCP 2) hα₂ (h ▸ hγ₂₂)
  have hα₁L : α₁ ∈ L (Sum.inl ((3 : ℕ) : ZMod n)) := by
    rw [c3, hLE, mem_sdiff, mem_union, show (3 : ZMod n) + 1 = 4 by norm_num]
    exact ⟨mem_univ _, fun h => h.elim (fun h => disjoint_left.1 h13 hα₁ h)
      (fun h => disjoint_left.1 h24 hα₂ h)⟩
  have hβ₁e1 : β₁ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    rw [c1, hLE, mem_sdiff, mem_union]; exact fun h => h.2 (Or.inl hβ₁)
  have hα₁e1 : α₁ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    rw [c1, hLE, mem_sdiff, mem_union]; exact fun h => h.2 (Or.inl hα₁)
  have hα₁e2 : α₁ ∉ L (Sum.inl ((2 : ℕ) : ZMod n)) := by
    rw [c2, hLE, mem_sdiff, mem_union]; exact fun h => h.2 (Or.inl hα₂)
  have hβ₁e2 : β₁ ∈ L (Sum.inl ((2 : ℕ) : ZMod n)) := by
    rw [c2, hLE, mem_sdiff, mem_union, show (2 : ZMod n) + 1 = 3 by norm_num]
    exact ⟨mem_univ _, fun h => h.elim hβ₂ (fun h => disjoint_left.1 h13 hβ₁ h)⟩
  -- Stage 0: `e₃ ↦ α₁`, `f₂, f₄ ↦ γ₂`
  set D₀ : Finset (HEdge n) :=
    {Sum.inl ((3 : ℕ) : ZMod n), Sum.inr ((2 : ℕ) : ZMod n), Sum.inr ((4 : ℕ) : ZMod n)} with hD₀
  let ψ₀ : HEdge n → Fin 10 := fun y => if y = Sum.inl ((3 : ℕ) : ZMod n) then α₁ else γ₂
  have hψ₀e : ψ₀ (Sum.inl ((3 : ℕ) : ZMod n)) = α₁ := if_pos rfl
  have hψ₀f : ∀ k, ψ₀ (Sum.inr k) = γ₂ := fun k => if_neg (by simp)
  have h₀ : GoodOn L R D₀ ψ₀ := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [hD₀, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hψ₀e]; exact hα₁L
      · rw [hψ₀f, c2]; exact hγ₂₂
      · rw [hψ₀f, c4]; exact hγ₂₄
    · intro x hx y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd hxy (hirr _)
      · rw [hψ₀e, hψ₀f]; exact hγα.symm
      · rw [hψ₀e, hψ₀f]; exact hγα.symm
      · rw [hψ₀e, hψ₀f]; exact hγα
      · exact absurd hxy (hirr _)
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rw [hψ₀e, hψ₀f]; exact hγα
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · exact absurd hxy (hirr _)
  -- reduced lists after stage 0
  have hψ₀T : ∀ y ∈ D₀, ψ₀ y ∈ ({α₁, γ₂} : Finset (Fin 10)) := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [hψ₀e]; simp
    · rw [hψ₀f]; simp
    · rw [hψ₀f]; simp
  have hred_e : ∀ i, 4 ≤ (red L R D₀ ψ₀ (Sum.inl i)).card := by
    intro i
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀) (x := Sum.inl i)
      (T := {α₁, γ₂}) (fun y hy _ => hψ₀T y hy)
    have h2 : ({α₁, γ₂} : Finset (Fin 10)).card ≤ 2 := card_le_two
    have := hLEcard i
    omega
  have hred_f : ∀ i, 2 ≤ (red L R D₀ ψ₀ (Sum.inr i)).card := by
    intro i
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀) (x := Sum.inr i)
      (T := {α₁, γ₂}) (fun y hy _ => hψ₀T y hy)
    have h2 : ({α₁, γ₂} : Finset (Fin 10)).card ≤ 2 := card_le_two
    have := hLP i
    omega
  set m := n - 3 with hm
  -- `e₃` conflicts with no arc edge beyond `e₄, e₅, f₅`
  have hred_e5 : ∀ p, 3 ≤ p → p ≤ m → 5 ≤ (red L R D₀ ψ₀ (Sum.inl ((3 + p : ℕ) : ZMod n))).card := by
    intro p h3 hp
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((3 + p : ℕ) : ZMod n)) (T := {γ₂}) ?_
    · rw [card_singleton] at this
      have := hLEcard ((3 + p : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        omega
      · rw [hψ₀f]; simp
      · rw [hψ₀f]; simp
  have hred_f4 : ∀ p, 2 ≤ p → p < m →
      4 ≤ (red L R D₀ ψ₀ (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))).card := by
    intro p h2 hp
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((3 + p + 1 : ℕ) : ZMod n)) (T := ∅) ?_
    · rw [card_empty] at this
      have := hLP ((3 + p + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      exfalso
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
  have hred_f1 : 3 ≤ (red L R D₀ ψ₀ (Sum.inr ((3 + m + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((3 + m + 1 : ℕ) : ZMod n)) (T := {γ₂}) ?_
    · rw [card_singleton] at this
      have := hLP ((3 + m + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · rw [hψ₀f]; simp
      · rw [hψ₀f]; simp
  -- Stage 1: the arc, with `β₁` removed from `e₄`
  let a : ℕ → Finset (Fin 10) := fun p =>
    if p = 1 then (red L R D₀ ψ₀ (Sum.inl ((3 + p : ℕ) : ZMod n))).erase β₁
    else red L R D₀ ψ₀ (Sum.inl ((3 + p : ℕ) : ZMod n))
  let b : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))
  have haL : ∀ p, 1 ≤ p → p ≤ m → a p ⊆ red L R D₀ ψ₀ (Sum.inl ((3 + p : ℕ) : ZMod n)) := by
    intro p _ _
    simp only [a]
    split_ifs
    · exact erase_subset _ _
    · exact subset_refl _
  have hbL : ∀ p, 1 ≤ p → p ≤ m → b p ⊆ red L R D₀ ψ₀ (Sum.inr ((3 + p + 1 : ℕ) : ZMod n)) :=
    fun p _ _ => subset_refl _
  have ha1 : 3 ≤ (a 1).card := by
    simp only [a, if_pos rfl]
    have := pred_card_le_card_erase (s := red L R D₀ ψ₀ (Sum.inl ((3 + 1 : ℕ) : ZMod n))) (a := β₁)
    have := hred_e ((3 + 1 : ℕ) : ZMod n)
    omega
  have ha2 : 3 ≤ (a 2).card := by
    simp only [a, if_neg (by norm_num : (2 : ℕ) ≠ 1)]
    have := hred_e ((3 + 2 : ℕ) : ZMod n)
    omega
  have ha : ∀ i, 3 ≤ i → i ≤ m → 5 ≤ (a i).card := by
    intro i h3 hi
    simp only [a, if_neg (by omega : i ≠ 1)]
    exact hred_e5 i h3 hi
  have hb : ∀ i, 2 ≤ i → i < m → 4 ≤ (b i).card := fun i h2 hi => hred_f4 i h2 hi
  have hab : 3 ≤ (a 1 ∪ b 1).card := ha1.trans (card_le_card subset_union_left)
  obtain ⟨ψ₁, h₁, hψ₁out, hψ₁arc⟩ := h₀.arc hR hEE hEP hPPw 3 m (by omega) (by omega) a b
    haL hbL (by omega) (hred_f _) ha2 (hred_f4 2 le_rfl (by omega)) ha hb hred_f1 hab
  have notarc_inr : ∀ k : ℕ, 2 ≤ k → k ≤ 4 → Sum.inr ((k : ℕ) : ZMod n) ∉ arcSet n 3 m := by
    intro k hk1 hk3 h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · exact Sum.inr_ne_inl h
    · rw [Sum.inr.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
  have notarc_e3 : Sum.inl ((3 : ℕ) : ZMod n) ∉ arcSet n 3 m := by
    intro h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · rw [Sum.inl.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
    · exact Sum.inl_ne_inr h
  have hD₀col₁ : ∀ y ∈ D₀, ψ₁ y = ψ₀ y := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hψ₁out _ notarc_e3
    · exact hψ₁out _ (notarc_inr 2 le_rfl (by norm_num))
    · exact hψ₁out _ (notarc_inr 4 (by norm_num) le_rfl)
  -- the arc edges conflicting with `f₃`, `e₁`, `e₂`
  have keyF3 : ∀ y ∈ arcSet n 3 m, R (Sum.inr ((3 : ℕ) : ZMod n)) y →
      y = Sum.inl ((3 + 1 : ℕ) : ZMod n) ∨
      (5 ≤ (L (Sum.inr ((3 : ℕ) : ZMod n))).card ∧ y = Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n)) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
      obtain rfl : p = 1 := by omega
      exact Or.inl rfl
    · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | ⟨h6, h5, -, h⟩
      · omega
      · omega
      · obtain rfl : p = 2 := by omega
        exact Or.inr ⟨h5, rfl⟩
  have keyE1 : ∀ y ∈ arcSet n 3 m, R (Sum.inl ((1 : ℕ) : ZMod n)) y →
      y = Sum.inl ((3 + (n - 3) : ℕ) : ZMod n) ∨ y = Sum.inl ((3 + (n - 4) : ℕ) : ZMod n) ∨
      y = Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n) ∨ y = Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
      rcases (by omega : p = n - 3 ∨ p = n - 4) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
      rcases (by omega : p = n - 4 ∨ p = n - 3) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have keyE2 : ∀ y ∈ arcSet n 3 m, R (Sum.inl ((2 : ℕ) : ZMod n)) y →
      y = Sum.inl ((3 + 1 : ℕ) : ZMod n) ∨ y = Sum.inl ((3 + (n - 3) : ℕ) : ZMod n) ∨
      y = Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
      rcases (by omega : p = 1 ∨ p = n - 3) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
      obtain rfl : p = n - 3 := by omega
      exact Or.inr (Or.inr rfl)
  -- Stage 2: `f₃`
  have hf3 : 1 ≤ (red L R (D₀ ∪ arcSet n 3 m) ψ₁ (Sum.inr ((3 : ℕ) : ZMod n))).card := by
    by_cases h5 : 5 ≤ (L (Sum.inr ((3 : ℕ) : ZMod n))).card
    · have key := card_red_ge (L := L) (R := R) (D := D₀ ∪ arcSet n 3 m) (ψ := ψ₁)
        (x := Sum.inr ((3 : ℕ) : ZMod n))
        (T := {α₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))}) ?_
      · have h4 : ({α₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} : Finset (Fin 10)).card ≤ 4 := card_le_four
        omega
      · intro y hy hxy
        rcases mem_union.1 hy with hy | hy
        · rw [hD₀col₁ y hy]
          have := hψ₀T y hy
          simp only [mem_insert, mem_singleton] at this ⊢
          tauto
        · rcases keyF3 y hy hxy with rfl | ⟨-, rfl⟩ <;> simp
    · have key := card_red_ge (L := L) (R := R) (D := D₀ ∪ arcSet n 3 m) (ψ := ψ₁)
        (x := Sum.inr ((3 : ℕ) : ZMod n))
        (T := {α₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n))}) ?_
      · have h3 : ({α₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n))} : Finset (Fin 10)).card ≤ 3 :=
          card_le_three
        have := hLP ((3 : ℕ) : ZMod n)
        omega
      · intro y hy hxy
        rcases mem_union.1 hy with hy | hy
        · rw [hD₀col₁ y hy]
          have := hψ₀T y hy
          simp only [mem_insert, mem_singleton] at this ⊢
          tauto
        · rcases keyF3 y hy hxy with rfl | ⟨h5', -⟩
          · simp
          · exact absurd h5' h5
  obtain ⟨c₃, hc₃⟩ := card_pos.1 hf3
  obtain ⟨ψ₂, h₂, hψ₂x, hψ₂o⟩ := h₁.single' hR hirr hc₃
  set D₂ : Finset (HEdge n) := insert (Sum.inr ((3 : ℕ) : ZMod n)) (D₀ ∪ arcSet n 3 m) with hD₂
  have hD₀col₂ : ∀ y ∈ D₀, ψ₂ y = ψ₀ y := by
    intro y hy
    rw [hψ₂o y ?_, hD₀col₁ y hy]
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · simp
    · intro h; have := inr_natCast_inj (by omega) (by omega) h; omega
    · intro h; have := inr_natCast_inj (by omega) (by omega) h; omega
  have hψ₂arc : ∀ y ∈ arcSet n 3 m, ψ₂ y = ψ₁ y := by
    intro y hy
    refine hψ₂o y fun h => ?_
    subst h
    exact notarc_inr 3 (by norm_num) (by norm_num) hy
  -- Stage 3: `e₁, e₂` from `(red L R D₂ ψ₂ (Sum.inl ((1 : ℕ) : ZMod n))), (red L R D₂ ψ₂ (Sum.inl ((2 : ℕ) : ZMod n)))`
  -- colours of neighbours of `e₁` in `D₂`: six colours, plus `α₁ ∉ L(e₁)`
  have hA_T : ∀ y ∈ D₂, R (Sum.inl ((1 : ℕ) : ZMod n)) y →
      ψ₂ y ∈ ({ψ₂ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
        ψ₂ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₂ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)),
        γ₂} : Finset (Fin 10)) ∨ ψ₂ y = α₁ ∨ ψ₂ y = ψ₂ (Sum.inr ((3 : ℕ) : ZMod n)) := by
    intro y hy hxy
    rcases mem_insert.1 hy with rfl | hy
    · exact Or.inr (Or.inr rfl)
    rcases mem_union.1 hy with hy | hy
    · rw [hD₀col₂ y hy]
      have := hψ₀T y hy
      simp only [mem_insert, mem_singleton] at this ⊢
      tauto
    · rcases keyE1 y hy hxy with rfl | rfl | rfl | rfl <;> simp
  have hA1 : 1 ≤ (red L R D₂ ψ₂ (Sum.inl ((1 : ℕ) : ZMod n))).card := by
    have key := card_red_ge' (L := L) (R := R) (D := D₂) (ψ := ψ₂)
      (x := Sum.inl ((1 : ℕ) : ZMod n))
      (T := insert (ψ₂ (Sum.inr ((3 : ℕ) : ZMod n)))
        {ψ₂ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
        ψ₂ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₂ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)),
        γ₂}) ?_
    · have h5 : ({ψ₂ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
        ψ₂ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₂ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)),
        γ₂} : Finset (Fin 10)).card ≤ 5 := card_le_five
      have h6 := card_insert_le (ψ₂ (Sum.inr ((3 : ℕ) : ZMod n)))
        ({ψ₂ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
        ψ₂ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₂ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)),
        γ₂} : Finset (Fin 10))
      omega
    · intro y hy hxy
      rcases hA_T y hy hxy with h | h | h
      · exact Or.inl (mem_insert_of_mem h)
      · exact Or.inr (h ▸ hα₁e1)
      · exact Or.inl (h ▸ mem_insert_self _ _)
  -- `|(red L R D₂ ψ₂ (Sum.inl ((1 : ℕ) : ZMod n)))| ≥ 2` when `ψ₂(f₃) ∉ L(e₁)` or `γ₂ ∉ L(e₁)`
  have hA2 : ψ₂ (Sum.inr ((3 : ℕ) : ZMod n)) ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) ∨
      γ₂ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) → 2 ≤ (red L R D₂ ψ₂ (Sum.inl ((1 : ℕ) : ZMod n))).card := by
    intro hcase
    rcases hcase with hcase | hcase
    · have key := card_red_ge' (L := L) (R := R) (D := D₂) (ψ := ψ₂)
        (x := Sum.inl ((1 : ℕ) : ZMod n))
        (T := {ψ₂ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
          ψ₂ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₂ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)),
          γ₂}) ?_
      · have h5 : ({ψ₂ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
          ψ₂ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₂ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)),
          γ₂} : Finset (Fin 10)).card ≤ 5 := card_le_five
        omega
      · intro y hy hxy
        rcases hA_T y hy hxy with h | h | h
        · exact Or.inl h
        · exact Or.inr (h ▸ hα₁e1)
        · exact Or.inr (h ▸ hcase)
    · have key := card_red_ge' (L := L) (R := R) (D := D₂) (ψ := ψ₂)
        (x := Sum.inl ((1 : ℕ) : ZMod n))
        (T := {ψ₂ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
          ψ₂ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₂ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)),
          ψ₂ (Sum.inr ((3 : ℕ) : ZMod n))}) ?_
      · have h5 : ({ψ₂ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
          ψ₂ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₂ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)),
          ψ₂ (Sum.inr ((3 : ℕ) : ZMod n))} : Finset (Fin 10)).card ≤ 5 := card_le_five
        omega
      · intro y hy hxy
        rcases hA_T y hy hxy with h | h | h
        · simp only [mem_insert, mem_singleton] at h
          rcases h with h | h | h | h | h
          · exact Or.inl (by rw [h]; simp)
          · exact Or.inl (by rw [h]; simp)
          · exact Or.inl (by rw [h]; simp)
          · exact Or.inl (by rw [h]; simp)
          · exact Or.inr (h ▸ hcase)
        · exact Or.inr (h ▸ hα₁e1)
        · exact Or.inl (by rw [h]; simp)
  have hB1 : 1 ≤ (red L R D₂ ψ₂ (Sum.inl ((2 : ℕ) : ZMod n))).card := by
    have key := card_red_ge' (L := L) (R := R) (D := D₂) (ψ := ψ₂)
      (x := Sum.inl ((2 : ℕ) : ZMod n))
      (T := {ψ₂ (Sum.inl ((3 + 1 : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)),
        ψ₂ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)), γ₂, ψ₂ (Sum.inr ((3 : ℕ) : ZMod n))}) ?_
    · have h5 : ({ψ₂ (Sum.inl ((3 + 1 : ℕ) : ZMod n)), ψ₂ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)),
        ψ₂ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)), γ₂, ψ₂ (Sum.inr ((3 : ℕ) : ZMod n))} :
          Finset (Fin 10)).card ≤ 5 := card_le_five
      have := hLEcard ((2 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      rcases mem_insert.1 hy with rfl | hy
      · exact Or.inl (by simp)
      rcases mem_union.1 hy with hy | hy
      · rw [hD₀col₂ y hy]
        simp only [hD₀, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · rw [hψ₀e]; exact Or.inr hα₁e2
        · rw [hψ₀f]; exact Or.inl (by simp)
        · rw [hψ₀f]; exact Or.inl (by simp)
      · rcases keyE2 y hy hxy with rfl | rfl | rfl <;> exact Or.inl (by simp)
  -- `|(red L R D₂ ψ₂ (Sum.inl ((1 : ℕ) : ZMod n))) ∪ (red L R D₂ ψ₂ (Sum.inl ((2 : ℕ) : ZMod n)))| ≥ 2`
  have hAB : 2 ≤ ((red L R D₂ ψ₂ (Sum.inl ((1 : ℕ) : ZMod n))) ∪ (red L R D₂ ψ₂ (Sum.inl ((2 : ℕ) : ZMod n)))).card := by
    by_cases hc₃β : ψ₂ (Sum.inr ((3 : ℕ) : ZMod n)) = β₁
    · exact (hA2 (Or.inl (hc₃β ▸ hβ₁e1))).trans (card_le_card subset_union_left)
    by_cases hγβ : γ₂ = β₁
    · exact (hA2 (Or.inr (hγβ ▸ hβ₁e1))).trans (card_le_card subset_union_left)
    -- `β₁ ∈ (red L R D₂ ψ₂ (Sum.inl ((2 : ℕ) : ZMod n))) ∖ (red L R D₂ ψ₂ (Sum.inl ((1 : ℕ) : ZMod n)))`
    have hβB : β₁ ∈ (red L R D₂ ψ₂ (Sum.inl ((2 : ℕ) : ZMod n))) := by
      refine mem_sdiff.2 ⟨hβ₁e2, fun h => ?_⟩
      obtain ⟨y, hy, hyc⟩ := mem_image.1 h
      have hy' := mem_filter.1 hy
      have hy₂ := hy'.1
      rcases mem_insert.1 hy'.1 with rfl | hy
      · exact hc₃β hyc
      rcases mem_union.1 hy with hy | hy
      · rw [hD₀col₂ y hy] at hyc
        simp only [hD₀, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · rw [hψ₀e] at hyc; exact hαβ hyc
        · rw [hψ₀f] at hyc; exact hγβ hyc
        · rw [hψ₀f] at hyc; exact hγβ hyc
      · rw [hψ₂arc y hy] at hyc
        rcases keyE2 y hy hy'.2 with rfl | rfl | rfl
        · -- `e₄`: `β₁` was removed from its list
          have := (hψ₁arc 1 le_rfl (by omega)).1
          simp only [a, if_pos rfl] at this
          exact (ne_of_mem_erase this) hyc
        · -- `eₙ`: `β₁ ∈ C₁` is not in `L(eₙ)`
          have hmem := h₁.1 _ (mem_union_right _ hy)
          rw [hyc] at hmem
          have e0 : ((3 + (n - 3) : ℕ) : ZMod n) = 0 := by
            rw [show (3 + (n - 3) : ℕ) = n by omega, ZMod.natCast_self]
          rw [e0, hLE, mem_sdiff, mem_union, zero_add] at hmem
          exact hmem.2 (Or.inr hβ₁)
        · -- `f₁`: `β₁ ∈ C₁` is not in `L(f₁)`
          have hmem := h₁.1 _ (mem_union_right _ hy)
          rw [hyc] at hmem
          have e1 : ((3 + (n - 3) + 1 : ℕ) : ZMod n) = 1 := by
            rw [show (3 + (n - 3) + 1 : ℕ) = n + 1 by omega, Nat.cast_add, ZMod.natCast_self,
              zero_add, Nat.cast_one]
          rw [e1] at hmem
          exact disjoint_left.1 (hCP 1) hβ₁ hmem
    have hβA : β₁ ∉ (red L R D₂ ψ₂ (Sum.inl ((1 : ℕ) : ZMod n))) := fun h => hβ₁e1 (red_subset _ _ _ h)
    have hsub : insert β₁ (red L R D₂ ψ₂ (Sum.inl ((1 : ℕ) : ZMod n))) ⊆ (red L R D₂ ψ₂ (Sum.inl ((1 : ℕ) : ZMod n))) ∪ (red L R D₂ ψ₂ (Sum.inl ((2 : ℕ) : ZMod n))) := insert_subset (mem_union_right _ hβB) subset_union_left
    have := card_le_card hsub
    rw [card_insert_of_notMem hβA] at this
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := sdr2 (card_pos.1 hA1) (card_pos.1 hB1) hAB
  have hne12 : (Sum.inl ((2 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inl ((1 : ℕ) : ZMod n) :=
    fun h => by have := inl_natCast_inj (by omega) (by omega) h; omega
  have h₃ := h₂.extend hR (D' := {Sum.inl ((1 : ℕ) : ZMod n), Sum.inl ((2 : ℕ) : ZMod n)})
    (ψ' := fun z => if z = Sum.inl ((1 : ℕ) : ZMod n) then x else y) ?_ ?_
  · -- all edges are coloured
    have huniv : D₂ ∪ {Sum.inl ((1 : ℕ) : ZMod n), Sum.inl ((2 : ℕ) : ZMod n)} = univ := by
      refine eq_univ_of_forall fun z => ?_
      have hD₀D : D₀ ⊆ D₂ := fun y hy => mem_insert_of_mem (mem_union_left _ hy)
      have harc : arcSet n 3 m ⊆ D₂ := fun y hy => mem_insert_of_mem (mem_union_right _ hy)
      rcases z with i | i
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
          ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | hk4
        · have := inl_mem_arcSet (n := n) (s := 3) (m := m) (p := m) (by omega) le_rfl
          have e : ((3 + m : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
            rw [show (3 + m : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
          rw [e] at this
          exact mem_union_left _ (harc this)
        · exact mem_union_right _ (mem_insert_self _ _)
        · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
        · exact mem_union_left _ (hD₀D (mem_insert_self _ _))
        · have := inl_mem_arcSet (n := n) (s := 3) (m := m) (p := k - 3) (by omega) (by omega)
          rw [show (3 + (k - 3) : ℕ) = k by omega] at this
          exact mem_union_left _ (harc this)
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
          ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
          rfl | rfl | rfl | rfl | rfl | hk5
        · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := n - 4) (by omega) (by omega)
          have e : ((3 + (n - 4) + 1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
            rw [show (3 + (n - 4) + 1 : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
          rw [e] at this
          exact mem_union_left _ (harc this)
        · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := m) (by omega) le_rfl
          have e : ((3 + m + 1 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
            rw [show (3 + m + 1 : ℕ) = n + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add]
          rw [e] at this
          exact mem_union_left _ (harc this)
        · exact mem_union_left _ (hD₀D (mem_insert_of_mem (mem_insert_self _ _)))
        · exact mem_union_left _ (mem_insert_self _ _)
        · exact mem_union_left _ (hD₀D (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
        · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := k - 4) (by omega) (by omega)
          rw [show (3 + (k - 4) + 1 : ℕ) = k by omega] at this
          exact mem_union_left _ (harc this)
    rw [huniv] at h₃
    exact ⟨_, h₃.univ_elim⟩
  · intro z hz w hw hzw
    simp only [mem_insert, mem_singleton] at hz hw
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd hzw (hirr _)
    · simp only [if_pos rfl, if_neg hne12]; exact hxy
    · simp only [if_pos rfl, if_neg hne12]; exact hxy.symm
    · exact absurd hzw (hirr _)
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp only [if_pos rfl]; exact hx
    · simp only [if_neg hne12]; exact hy

end Case4b

/- ### HHT Subcase 4c: `C₁ ∩ C₂ = ∅`, no two consecutive `Cᵢ` (`i = 1..4`) with union ≤ 2 -/

section Case4c

variable {n : ℕ} {L : HEdge n → Finset (Fin 10)} {R : HEdge n → HEdge n → Prop}

/-- HHT 4c(i) (p. 158) in our indexing, also covering `|C₁| = 1`: `α₁ ∈ C₁ ∩ L(f₂)` goes on `f₂`,
`β₁` (the other colour of `C₁`, or any colour of `L(e₂) ∖ {α₁, γ₁}` when `|C₁| ≤ 1`) on `e₂`,
`γ₁` on `f₁, f₃`; Lemma 2 (5b) on the arc `e₃, …, eₙ₋₁, f₄, …, f₀`; then `e₀` (`≥ 1` colour) and
`e₁` (`≥ 2`, one taken by `e₀`). -/
theorem core_case_4c_i (hn : 6 ≤ n) (C : ZMod n → Finset (Fin 10)) (hR : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨
      (j = i + 3 ∧ n = 6 ∧ 5 ≤ (L (Sum.inr i)).card ∧ 5 ≤ (L (Sum.inr j)).card))
    (hC : ∀ i, (C i).card ≤ 2) (hLE : ∀ i, L (Sum.inl i) = univ \ (C i ∪ C (i + 1)))
    (hLP : ∀ i, 4 ≤ (L (Sum.inr i)).card)
    (α₁ β₁ γ₁ : Fin 10) (hα₁ : α₁ ∈ C 1) (hα₁L : α₁ ∈ L (Sum.inr 2)) (hβ₁L : β₁ ∈ L (Sum.inl 2))
    (hαβ : α₁ ≠ β₁) (hγ₁ : γ₁ ∈ L (Sum.inr 1)) (hγ₃ : γ₁ ∈ L (Sum.inr 3)) (hγβ : γ₁ ≠ β₁)
    (hγα : γ₁ ≠ α₁) (hβ : β₁ ∈ C 1 ∨ (C 1).card ≤ 1) :
    ∃ ψ : HEdge n → Fin 10, (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y := by
  haveI : NeZero n := ⟨by omega⟩
  have hPPw : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6) :=
    fun i j h => (hPP i j h).imp_right (Or.imp_right fun h => ⟨h.1, h.2.1⟩)
  have c0 : ((0 : ℕ) : ZMod n) = 0 := Nat.cast_zero
  have c1 : ((1 : ℕ) : ZMod n) = 1 := Nat.cast_one
  have c2 : ((2 : ℕ) : ZMod n) = 2 := Nat.cast_ofNat
  have c3 : ((3 : ℕ) : ZMod n) = 3 := Nat.cast_ofNat
  have hLEcard : ∀ i, 6 ≤ (L (Sum.inl i)).card := by
    intro i
    rw [hLE, card_univ_diff, Fintype.card_fin]
    have := card_union_le (C i) (C (i + 1))
    have := hC i
    have := hC (i + 1)
    omega
  -- `β₁` is wasted for `e₀, e₁`, or these lists have 7 colours
  have hβe0 : β₁ ∉ L (Sum.inl ((0 : ℕ) : ZMod n)) ∨ 7 ≤ (L (Sum.inl ((0 : ℕ) : ZMod n))).card := by
    rw [c0, hLE, card_univ_diff, Fintype.card_fin, zero_add, mem_sdiff, mem_union]
    rcases hβ with hβ | hβ
    · exact Or.inl fun h => h.2 (Or.inr hβ)
    · right
      have := card_union_le (C 0) (C 1)
      have := hC 0
      omega
  have hβe1 : β₁ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) ∨ 7 ≤ (L (Sum.inl ((1 : ℕ) : ZMod n))).card := by
    rw [c1, hLE, card_univ_diff, Fintype.card_fin, one_add_one_eq_two, mem_sdiff, mem_union]
    rcases hβ with hβ | hβ
    · exact Or.inl fun h => h.2 (Or.inl hβ)
    · right
      have := card_union_le (C 1) (C 2)
      have := hC 2
      omega
  have hα₁e0 : α₁ ∉ L (Sum.inl ((0 : ℕ) : ZMod n)) := by
    rw [c0, hLE, mem_sdiff, mem_union, zero_add]; exact fun h => h.2 (Or.inr hα₁)
  have hα₁e1 : α₁ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    rw [c1, hLE, mem_sdiff, mem_union]; exact fun h => h.2 (Or.inl hα₁)
  -- Stage 0: `f₂ ↦ α₁`, `e₂ ↦ β₁`, `f₁, f₃ ↦ γ₁`
  set D₀ : Finset (HEdge n) :=
    {Sum.inr ((2 : ℕ) : ZMod n), Sum.inl ((2 : ℕ) : ZMod n), Sum.inr ((1 : ℕ) : ZMod n),
      Sum.inr ((3 : ℕ) : ZMod n)} with hD₀
  let ψ₀ : HEdge n → Fin 10 := fun y => if y = Sum.inr ((2 : ℕ) : ZMod n) then α₁
    else if y = Sum.inl ((2 : ℕ) : ZMod n) then β₁ else γ₁
  have hψ₀f2 : ψ₀ (Sum.inr ((2 : ℕ) : ZMod n)) = α₁ := if_pos rfl
  have hψ₀e2 : ψ₀ (Sum.inl ((2 : ℕ) : ZMod n)) = β₁ := by
    simp only [ψ₀, reduceCtorEq, if_false, if_true]
  have hψ₀f1 : ψ₀ (Sum.inr ((1 : ℕ) : ZMod n)) = γ₁ := by
    simp only [ψ₀, reduceCtorEq, if_false]
    rw [if_neg]
    intro h; have := inr_natCast_inj (by omega) (by omega) h; omega
  have hψ₀f3 : ψ₀ (Sum.inr ((3 : ℕ) : ZMod n)) = γ₁ := by
    simp only [ψ₀, reduceCtorEq, if_false]
    rw [if_neg]
    intro h; have := inr_natCast_inj (by omega) (by omega) h; omega
  have h₀ : GoodOn L R D₀ ψ₀ := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [hD₀, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hψ₀f2, c2]; exact hα₁L
      · rw [hψ₀e2]; exact hβ₁L
      · rw [hψ₀f1, c1]; exact hγ₁
      · rw [hψ₀f3, c3]; exact hγ₃
    · intro x hx y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact absurd hxy (hirr _)
      · rw [hψ₀f2, hψ₀e2]; exact hαβ
      · rw [hψ₀f2, hψ₀f1]; exact hγα.symm
      · rw [hψ₀f2, hψ₀f3]; exact hγα.symm
      · rw [hψ₀f2, hψ₀e2]; exact hαβ.symm
      · exact absurd hxy (hirr _)
      · rw [hψ₀e2, hψ₀f1]; exact hγβ.symm
      · rw [hψ₀e2, hψ₀f3]; exact hγβ.symm
      · rw [hψ₀f2, hψ₀f1]; exact hγα
      · rw [hψ₀e2, hψ₀f1]; exact hγβ
      · exact absurd hxy (hirr _)
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rw [hψ₀f2, hψ₀f3]; exact hγα
      · rw [hψ₀e2, hψ₀f3]; exact hγβ
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · exact absurd hxy (hirr _)
  have hψ₀T : ∀ y ∈ D₀, ψ₀ y ∈ ({α₁, β₁, γ₁} : Finset (Fin 10)) := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rw [hψ₀f2]; simp
    · rw [hψ₀e2]; simp
    · rw [hψ₀f1]; simp
    · rw [hψ₀f3]; simp
  set m := n - 3 with hm
  -- reduced lists on the arc `e₃..eₙ₋₁, f₄..f₀` (`s = 2`)
  have hred_e3 : 3 ≤ (red L R D₀ ψ₀ (Sum.inl ((2 + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((2 + 1 : ℕ) : ZMod n)) (T := {α₁, β₁, γ₁}) (fun y hy _ => hψ₀T y hy)
    have h3 : ({α₁, β₁, γ₁} : Finset (Fin 10)).card ≤ 3 := card_le_three
    have := hLEcard ((2 + 1 : ℕ) : ZMod n)
    omega
  have hred_f4 : 2 ≤ (red L R D₀ ψ₀ (Sum.inr ((2 + 1 + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((2 + 1 + 1 : ℕ) : ZMod n)) (T := {β₁, γ₁}) ?_
    · have h2 : ({β₁, γ₁} : Finset (Fin 10)).card ≤ 2 := card_le_two
      have := hLP ((2 + 1 + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rw [hψ₀e2]; simp
      · rw [hψ₀f1]; simp
      · rw [hψ₀f3]; simp
  have hred_e4 : 3 ≤ (red L R D₀ ψ₀ (Sum.inl ((2 + 2 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((2 + 2 : ℕ) : ZMod n)) (T := {β₁, γ₁}) ?_
    · have h2 : ({β₁, γ₁} : Finset (Fin 10)).card ≤ 2 := card_le_two
      have := hLEcard ((2 + 2 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
      · rw [hψ₀e2]; simp
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
      · rw [hψ₀f3]; simp
  have hred_fp : ∀ p, 2 ≤ p → p < m →
      4 ≤ (red L R D₀ ψ₀ (Sum.inr ((2 + p + 1 : ℕ) : ZMod n))).card := by
    intro p h2 hp
    have key : ∀ y ∈ D₀, R (Sum.inr ((2 + p + 1 : ℕ) : ZMod n)) y →
        ψ₀ y = α₁ ∧ 5 ≤ (L (Sum.inr ((2 + p + 1 : ℕ) : ZMod n))).card := by
      intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | ⟨h6, h5, -, h⟩
        · omega
        · omega
        · exact ⟨hψ₀f2, h5⟩
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
    by_cases h5 : 5 ≤ (L (Sum.inr ((2 + p + 1 : ℕ) : ZMod n))).card
    · have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
        (x := Sum.inr ((2 + p + 1 : ℕ) : ZMod n)) (T := {α₁})
        (fun y hy hxy => by rw [(key y hy hxy).1]; simp)
      rw [card_singleton] at this
      omega
    · have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
        (x := Sum.inr ((2 + p + 1 : ℕ) : ZMod n)) (T := ∅)
        (fun y hy hxy => absurd (key y hy hxy).2 h5)
      rw [card_empty] at this
      have := hLP ((2 + p + 1 : ℕ) : ZMod n)
      omega
  have hred_ep : ∀ p, 3 ≤ p → p ≤ m →
      5 ≤ (red L R D₀ ψ₀ (Sum.inl ((2 + p : ℕ) : ZMod n))).card := by
    intro p h3 hp
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((2 + p : ℕ) : ZMod n)) (T := {γ₁}) ?_
    · rw [card_singleton] at this
      have := hLEcard ((2 + p : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
      · exfalso
        obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        omega
      · rw [hψ₀f1]; simp
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
  have hred_f0 : 3 ≤ (red L R D₀ ψ₀ (Sum.inr ((2 + m + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((2 + m + 1 : ℕ) : ZMod n)) (T := {γ₁}) ?_
    · rw [card_singleton] at this
      have := hLP ((2 + m + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · rw [hψ₀f1]; simp
      · rw [hψ₀f3]; simp
  -- Stage 1: the arc
  let a : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inl ((2 + p : ℕ) : ZMod n))
  let b : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inr ((2 + p + 1 : ℕ) : ZMod n))
  have hab : 3 ≤ (a 1 ∪ b 1).card := hred_e3.trans (card_le_card subset_union_left)
  obtain ⟨ψ₁, h₁, hψ₁out, hψ₁arc⟩ := h₀.arc hR hEE hEP hPPw 2 m (by omega) (by omega) a b
    (fun p _ _ => subset_refl _) (fun p _ _ => subset_refl _) (le_trans (by norm_num) hred_e3)
    hred_f4 hred_e4 (hred_fp 2 le_rfl (by omega)) hred_ep hred_fp hred_f0 hab
  have notarc_inr : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → Sum.inr ((k : ℕ) : ZMod n) ∉ arcSet n 2 m := by
    intro k hk1 hk3 h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · exact Sum.inr_ne_inl h
    · rw [Sum.inr.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
  have notarc_inl : ∀ k : ℕ, k ≤ 2 → Sum.inl ((k : ℕ) : ZMod n) ∉ arcSet n 2 m := by
    intro k hk h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · rw [Sum.inl.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
    · exact Sum.inl_ne_inr h
  have hD₀col₁ : ∀ y ∈ D₀, ψ₁ y = ψ₀ y := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hψ₁out _ (notarc_inr 2 (by norm_num) (by norm_num))
    · exact hψ₁out _ (notarc_inl 2 le_rfl)
    · exact hψ₁out _ (notarc_inr 1 le_rfl (by norm_num))
    · exact hψ₁out _ (notarc_inr 3 (by norm_num) le_rfl)
  -- arc neighbours of `e₀` and `e₁`
  have keyE0 : ∀ y ∈ arcSet n 2 m, R (Sum.inl ((0 : ℕ) : ZMod n)) y →
      y = Sum.inl ((2 + (n - 3) : ℕ) : ZMod n) ∨ y = Sum.inl ((2 + (n - 4) : ℕ) : ZMod n) ∨
      y = Sum.inr ((2 + (n - 4) + 1 : ℕ) : ZMod n) ∨ y = Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
      rcases (by omega : p = n - 3 ∨ p = n - 4) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
      rcases (by omega : p = n - 4 ∨ p = n - 3) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have keyE1 : ∀ y ∈ arcSet n 2 m, R (Sum.inl ((1 : ℕ) : ZMod n)) y →
      y = Sum.inl ((2 + 1 : ℕ) : ZMod n) ∨ y = Sum.inl ((2 + (n - 3) : ℕ) : ZMod n) ∨
      y = Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
      rcases (by omega : p = 1 ∨ p = n - 3) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
      obtain rfl : p = n - 3 := by omega
      exact Or.inr (Or.inr rfl)
  -- Stage 2: `e₀`
  set D₁ := D₀ ∪ arcSet n 2 m with hD₁
  have hE0_T : ∀ y ∈ D₁, R (Sum.inl ((0 : ℕ) : ZMod n)) y →
      ψ₁ y ∈ ({γ₁, ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 4) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((2 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))} :
          Finset (Fin 10)) ∨ ψ₁ y = α₁ ∨ ψ₁ y = β₁ := by
    intro y hy hxy
    rcases mem_union.1 hy with hy | hy
    · rw [hD₀col₁ y hy]
      have := hψ₀T y hy
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (by rw [h]; simp)
    · rcases keyE0 y hy hxy with rfl | rfl | rfl | rfl <;> simp
  have hE0 : 1 ≤ (red L R D₁ ψ₁ (Sum.inl ((0 : ℕ) : ZMod n))).card := by
    have h5 : ({γ₁, ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 4) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((2 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))} :
          Finset (Fin 10)).card ≤ 5 := card_le_five
    rcases hβe0 with hβ0 | hβ0
    · have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁)
        (x := Sum.inl ((0 : ℕ) : ZMod n))
        (T := {γ₁, ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 4) : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((2 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))}) ?_
      · have := hLEcard ((0 : ℕ) : ZMod n)
        omega
      · intro y hy hxy
        rcases hE0_T y hy hxy with h | h | h
        · exact Or.inl h
        · exact Or.inr (h ▸ hα₁e0)
        · exact Or.inr (h ▸ hβ0)
    · have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁)
        (x := Sum.inl ((0 : ℕ) : ZMod n))
        (T := insert β₁ {γ₁, ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 4) : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((2 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))}) ?_
      · have h6 := card_insert_le β₁ ({γ₁, ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)),
          ψ₁ (Sum.inl ((2 + (n - 4) : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 4) + 1 : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))} : Finset (Fin 10))
        omega
      · intro y hy hxy
        rcases hE0_T y hy hxy with h | h | h
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inr (h ▸ hα₁e0)
        · exact Or.inl (h ▸ mem_insert_self _ _)
  obtain ⟨c₀, hc₀⟩ := card_pos.1 hE0
  obtain ⟨ψ₂, h₂, hψ₂x, hψ₂o⟩ := h₁.single' hR hirr hc₀
  set D₂ : Finset (HEdge n) := insert (Sum.inl ((0 : ℕ) : ZMod n)) D₁ with hD₂
  have hne01 : (Sum.inl ((1 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inl ((0 : ℕ) : ZMod n) :=
    fun h => by have := inl_natCast_inj (by omega) (by omega) h; omega
  have hψ₂D₁ : ∀ y ∈ D₁, ψ₂ y = ψ₁ y := by
    intro y hy
    refine hψ₂o y fun h => ?_
    subst h
    rcases mem_union.1 hy with hy | hy
    · simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with h | h | h | h
      · exact Sum.inl_ne_inr h
      · have := inl_natCast_inj (by omega) (by omega) h; omega
      · exact Sum.inl_ne_inr h
      · exact Sum.inl_ne_inr h
    · exact notarc_inl 0 (by norm_num) hy
  -- Stage 3: `e₁`
  have hE1_T : ∀ y ∈ D₂, R (Sum.inl ((1 : ℕ) : ZMod n)) y →
      ψ₂ y ∈ ({c₀, γ₁, ψ₁ (Sum.inl ((2 + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))} : Finset (Fin 10)) ∨
        ψ₂ y = α₁ ∨ ψ₂ y = β₁ := by
    intro y hy hxy
    rcases mem_insert.1 hy with rfl | hy
    · rw [hψ₂x]; exact Or.inl (by simp)
    rw [hψ₂D₁ y hy]
    rcases mem_union.1 hy with hy | hy
    · rw [hD₀col₁ y hy]
      have := hψ₀T y hy
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (by rw [h]; simp)
    · rcases keyE1 y hy hxy with rfl | rfl | rfl <;> simp
  have hE1 : 1 ≤ (red L R D₂ ψ₂ (Sum.inl ((1 : ℕ) : ZMod n))).card := by
    have h5 : ({c₀, γ₁, ψ₁ (Sum.inl ((2 + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))} : Finset (Fin 10)).card ≤ 5 := card_le_five
    rcases hβe1 with hβ1 | hβ1
    · have key := card_red_ge' (L := L) (R := R) (D := D₂) (ψ := ψ₂)
        (x := Sum.inl ((1 : ℕ) : ZMod n))
        (T := {c₀, γ₁, ψ₁ (Sum.inl ((2 + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))}) ?_
      · have := hLEcard ((1 : ℕ) : ZMod n)
        omega
      · intro y hy hxy
        rcases hE1_T y hy hxy with h | h | h
        · exact Or.inl h
        · exact Or.inr (h ▸ hα₁e1)
        · exact Or.inr (h ▸ hβ1)
    · have key := card_red_ge' (L := L) (R := R) (D := D₂) (ψ := ψ₂)
        (x := Sum.inl ((1 : ℕ) : ZMod n))
        (T := insert β₁ {c₀, γ₁, ψ₁ (Sum.inl ((2 + 1 : ℕ) : ZMod n)),
          ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))}) ?_
      · have h6 := card_insert_le β₁ ({c₀, γ₁, ψ₁ (Sum.inl ((2 + 1 : ℕ) : ZMod n)),
          ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))} :
            Finset (Fin 10))
        omega
      · intro y hy hxy
        rcases hE1_T y hy hxy with h | h | h
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inr (h ▸ hα₁e1)
        · exact Or.inl (h ▸ mem_insert_self _ _)
  obtain ⟨c₁', hc₁'⟩ := card_pos.1 hE1
  obtain ⟨ψ₃, h₃, -, -⟩ := h₂.single' hR hirr hc₁'
  -- all edges are coloured
  have huniv : insert (Sum.inl ((1 : ℕ) : ZMod n)) D₂ = univ := by
    refine eq_univ_of_forall fun z => ?_
    have hD₀D : D₀ ⊆ D₂ := fun y hy => mem_insert_of_mem (mem_union_left _ hy)
    have harc : arcSet n 2 m ⊆ D₂ := fun y hy => mem_insert_of_mem (mem_union_right _ hy)
    rcases z with i | i
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
        ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hD₀D (mem_insert_of_mem (mem_insert_self _ _)))
      · have := inl_mem_arcSet (n := n) (s := 2) (m := m) (p := k - 2) (by omega) (by omega)
        rw [show (2 + (k - 2) : ℕ) = k by omega] at this
        exact mem_insert_of_mem (harc this)
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
        ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | hk4
      · have := inr_mem_arcSet (n := n) (s := 2) (m := m) (p := m) (by omega) le_rfl
        have e : ((2 + m + 1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
          rw [show (2 + m + 1 : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
        rw [e] at this
        exact mem_insert_of_mem (harc this)
      · exact mem_insert_of_mem (hD₀D (by simp [hD₀]))
      · exact mem_insert_of_mem (hD₀D (mem_insert_self _ _))
      · exact mem_insert_of_mem (hD₀D (by simp [hD₀]))
      · have := inr_mem_arcSet (n := n) (s := 2) (m := m) (p := k - 3) (by omega) (by omega)
        rw [show (2 + (k - 3) + 1 : ℕ) = k by omega] at this
        exact mem_insert_of_mem (harc this)
  rw [huniv] at h₃
  exact ⟨_, h₃.univ_elim⟩

/-- HHT 4c(ii) (p. 158) in our indexing, by a different route
(the bound "`|S''(f₂)| ≥ 2`" is not used;
`f₂` has three tree neighbours): `α₁ ∈ C₁ ∩ L(f₃)` goes on `f₃`, `β₁` on `e₂`, and additionally
`α₂ ∈ C₂ ∖ C₃` on `e₃` and some `c₄` on `f₄`; Lemma 2 (5a) (First Fit, possible since
`|L(f₁) ∖ ∅| ≥ 4`) on `e₄, …, e₀, f₅, …, f₁`; then `f₂` (`≥ 2` colours, as `α₁, β₁, α₂ ∉ L(f₂)`)
and `e₁` (`≥ 2 − 1`, as `α₁, β₁, α₂ ∉ L(e₁)`). -/
theorem core_case_4c_ii (hn : 6 ≤ n) (C : ZMod n → Finset (Fin 10)) (hR : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨
      (j = i + 3 ∧ n = 6 ∧ 5 ≤ (L (Sum.inr i)).card ∧ 5 ≤ (L (Sum.inr j)).card))
    (hC : ∀ i, (C i).card ≤ 2) (hLE : ∀ i, L (Sum.inl i) = univ \ (C i ∪ C (i + 1)))
    (hLP : ∀ i, 4 ≤ (L (Sum.inr i)).card) (hCP : ∀ i, Disjoint (C i) (L (Sum.inr i)))
    (α₁ β₁ α₂ : Fin 10) (hα₁ : α₁ ∈ C 1) (hβ₁ : β₁ ∈ C 1) (hαβ : α₁ ≠ β₁)
    (hα₁f3 : α₁ ∈ L (Sum.inr 3)) (hα₁f2 : α₁ ∉ L (Sum.inr 2)) (hβ₁f2 : β₁ ∉ L (Sum.inr 2))
    (hβ₁e2 : β₁ ∈ L (Sum.inl 2)) (hα₂ : α₂ ∈ C 2) (hα₂e3 : α₂ ∈ L (Sum.inl 3))
    (hα₂α : α₂ ≠ α₁) (hα₂β : α₂ ≠ β₁) :
    ∃ ψ : HEdge n → Fin 10, (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y := by
  haveI : NeZero n := ⟨by omega⟩
  have hPPw : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6) :=
    fun i j h => (hPP i j h).imp_right (Or.imp_right fun h => ⟨h.1, h.2.1⟩)
  have c1 : ((1 : ℕ) : ZMod n) = 1 := Nat.cast_one
  have c2 : ((2 : ℕ) : ZMod n) = 2 := Nat.cast_ofNat
  have c3 : ((3 : ℕ) : ZMod n) = 3 := Nat.cast_ofNat
  have c4 : ((4 : ℕ) : ZMod n) = 4 := Nat.cast_ofNat
  have hLEcard : ∀ i, 6 ≤ (L (Sum.inl i)).card := by
    intro i
    rw [hLE, card_univ_diff, Fintype.card_fin]
    have := card_union_le (C i) (C (i + 1))
    have := hC i
    have := hC (i + 1)
    omega
  have hα₁e1 : α₁ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    rw [c1, hLE, mem_sdiff, mem_union]; exact fun h => h.2 (Or.inl hα₁)
  have hβ₁e1 : β₁ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    rw [c1, hLE, mem_sdiff, mem_union]; exact fun h => h.2 (Or.inl hβ₁)
  have hα₂e1 : α₂ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    rw [c1, hLE, mem_sdiff, mem_union, one_add_one_eq_two]; exact fun h => h.2 (Or.inr hα₂)
  have hβ₁e0 : β₁ ∉ L (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)) := by
    rw [show (3 + (n - 3) : ℕ) = n by omega, ZMod.natCast_self, hLE, mem_sdiff, mem_union,
      zero_add]
    exact fun h => h.2 (Or.inr hβ₁)
  have hβ₁f1 : β₁ ∉ L (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)) := by
    rw [show (3 + (n - 3) + 1 : ℕ) = n + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
      Nat.cast_one]
    exact fun h => disjoint_left.1 (hCP 1) hβ₁ h
  have hα₂f2 : α₂ ∉ L (Sum.inr ((2 : ℕ) : ZMod n)) := by
    rw [c2]; exact fun h => disjoint_left.1 (hCP 2) hα₂ h
  -- the colour of `f₄`
  obtain ⟨c₄, hc₄⟩ : (((L (Sum.inr ((4 : ℕ) : ZMod n))).erase α₁).erase β₁).erase α₂ |>.Nonempty := by
    rw [← card_pos]
    have := hLP ((4 : ℕ) : ZMod n)
    have := pred_card_le_card_erase (s := L (Sum.inr ((4 : ℕ) : ZMod n))) (a := α₁)
    have := pred_card_le_card_erase (s := (L (Sum.inr ((4 : ℕ) : ZMod n))).erase α₁) (a := β₁)
    have := pred_card_le_card_erase (s := ((L (Sum.inr ((4 : ℕ) : ZMod n))).erase α₁).erase β₁)
      (a := α₂)
    omega
  rw [mem_erase, mem_erase, mem_erase] at hc₄
  obtain ⟨hc₄α₂, hc₄β, hc₄α, hc₄L⟩ := hc₄
  -- Stage 0: `f₃ ↦ α₁`, `e₂ ↦ β₁`, `e₃ ↦ α₂`, `f₄ ↦ c₄` (four distinct colours)
  set D₀ : Finset (HEdge n) :=
    {Sum.inr ((3 : ℕ) : ZMod n), Sum.inl ((2 : ℕ) : ZMod n), Sum.inl ((3 : ℕ) : ZMod n),
      Sum.inr ((4 : ℕ) : ZMod n)} with hD₀
  let ψ₀ : HEdge n → Fin 10 := fun y => if y = Sum.inr ((3 : ℕ) : ZMod n) then α₁
    else if y = Sum.inl ((2 : ℕ) : ZMod n) then β₁
    else if y = Sum.inl ((3 : ℕ) : ZMod n) then α₂ else c₄
  have hψ₀f3 : ψ₀ (Sum.inr ((3 : ℕ) : ZMod n)) = α₁ := if_pos rfl
  have hψ₀e2 : ψ₀ (Sum.inl ((2 : ℕ) : ZMod n)) = β₁ := by
    simp only [ψ₀, reduceCtorEq, if_false, if_true]
  have hψ₀e3 : ψ₀ (Sum.inl ((3 : ℕ) : ZMod n)) = α₂ := by
    have h1 : (Sum.inl ((3 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inr ((3 : ℕ) : ZMod n) := Sum.inl_ne_inr
    have h2 : (Sum.inl ((3 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inl ((2 : ℕ) : ZMod n) := by
      intro h; have := inl_natCast_inj (by omega) (by omega) h; omega
    dsimp only [ψ₀]
    rw [if_neg h1, if_neg h2, if_pos rfl]
  have hψ₀f4 : ψ₀ (Sum.inr ((4 : ℕ) : ZMod n)) = c₄ := by
    simp only [ψ₀, reduceCtorEq, if_false]
    rw [if_neg]
    intro h; have := inr_natCast_inj (by omega) (by omega) h; omega
  have h₀ : GoodOn L R D₀ ψ₀ := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [hD₀, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hψ₀f3, c3]; exact hα₁f3
      · rw [hψ₀e2, c2]; exact hβ₁e2
      · rw [hψ₀e3, c3]; exact hα₂e3
      · rw [hψ₀f4]; exact hc₄L
    · intro x hx y hy hxy
      have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
      simp only [hD₀, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [hψ₀f3, hψ₀e2, hψ₀e3, hψ₀f4]
      · exact absurd rfl hne
      · exact hαβ
      · exact hα₂α.symm
      · exact hc₄α.symm
      · exact hαβ.symm
      · exact absurd rfl hne
      · exact hα₂β.symm
      · exact hc₄β.symm
      · exact hα₂α
      · exact hα₂β
      · exact absurd rfl hne
      · exact hc₄α₂.symm
      · exact hc₄α
      · exact hc₄β
      · exact hc₄α₂
      · exact absurd rfl hne
  have hψ₀T : ∀ y ∈ D₀, ψ₀ y ∈ ({α₁, β₁, α₂, c₄} : Finset (Fin 10)) := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rw [hψ₀f3]; simp
    · rw [hψ₀e2]; simp
    · rw [hψ₀e3]; simp
    · rw [hψ₀f4]; simp
  set m := n - 3 with hm
  -- reduced lists on the arc `e₄..e₀, f₅..f₁` (`s = 3`)
  have hred_e4 : 1 ≤ (red L R D₀ ψ₀ (Sum.inl ((3 + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((3 + 1 : ℕ) : ZMod n)) (T := {α₁, β₁, α₂, c₄}) (fun y hy _ => hψ₀T y hy)
    have h4 : ({α₁, β₁, α₂, c₄} : Finset (Fin 10)).card ≤ 4 := card_le_four
    have := hLEcard ((3 + 1 : ℕ) : ZMod n)
    omega
  have hred_f5 : 2 ≤ (red L R D₀ ψ₀ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)) (T := {α₂, c₄}) ?_
    · have h2 : ({α₂, c₄} : Finset (Fin 10)).card ≤ 2 := card_le_two
      have := hLP ((3 + 1 + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · rw [hψ₀e3]; simp
      · rw [hψ₀f4]; simp
  have hred_e5 : 3 ≤ (red L R D₀ ψ₀ (Sum.inl ((3 + 2 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((3 + 2 : ℕ) : ZMod n)) (T := {α₂, c₄}) ?_
    · have h2 : ({α₂, c₄} : Finset (Fin 10)).card ≤ 2 := card_le_two
      have := hLEcard ((3 + 2 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
      · exfalso
        obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        omega
      · rw [hψ₀e3]; simp
      · rw [hψ₀f4]; simp
  have hred_fp : ∀ p, 2 ≤ p → p ≤ m →
      4 ≤ (red L R D₀ ψ₀ (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))).card := by
    intro p h2 hp
    have key : ∀ y ∈ D₀, R (Sum.inr ((3 + p + 1 : ℕ) : ZMod n)) y →
        ψ₀ y ∉ L (Sum.inr ((3 + p + 1 : ℕ) : ZMod n)) ∨
        (5 ≤ (L (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))).card ∧ p = 2 ∧ ψ₀ y = α₁) ∨
        (5 ≤ (L (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))).card ∧ p = 3 ∧ ψ₀ y = c₄) := by
      intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | ⟨h6, h5, -, h⟩
        · omega
        · omega
        · exact Or.inr (Or.inl ⟨h5, by omega, hψ₀f3⟩)
      · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        obtain rfl : p = n - 3 := by omega
        rw [hψ₀e2]
        exact Or.inl hβ₁f1
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | ⟨h6, h5, -, h⟩
        · omega
        · omega
        · exact Or.inr (Or.inr ⟨h5, by omega, hψ₀f4⟩)
    by_cases h5 : 5 ≤ (L (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))).card
    · by_cases hp2 : p = 2
      · have := card_red_ge' (L := L) (R := R) (D := D₀) (ψ := ψ₀)
          (x := Sum.inr ((3 + p + 1 : ℕ) : ZMod n)) (T := {α₁}) ?_
        · rw [card_singleton] at this; omega
        · intro y hy hxy
          rcases key y hy hxy with h | ⟨-, -, h⟩ | ⟨-, h3, -⟩
          · exact Or.inr h
          · exact Or.inl (by rw [h]; simp)
          · omega
      · have := card_red_ge' (L := L) (R := R) (D := D₀) (ψ := ψ₀)
          (x := Sum.inr ((3 + p + 1 : ℕ) : ZMod n)) (T := {c₄}) ?_
        · rw [card_singleton] at this; omega
        · intro y hy hxy
          rcases key y hy hxy with h | ⟨-, h2', -⟩ | ⟨-, -, h⟩
          · exact Or.inr h
          · exact absurd h2' hp2
          · exact Or.inl (by rw [h]; simp)
    · have := card_red_ge' (L := L) (R := R) (D := D₀) (ψ := ψ₀)
        (x := Sum.inr ((3 + p + 1 : ℕ) : ZMod n)) (T := ∅) ?_
      · rw [card_empty] at this
        have := hLP ((3 + p + 1 : ℕ) : ZMod n)
        omega
      · intro y hy hxy
        rcases key y hy hxy with h | ⟨h5', -, -⟩ | ⟨h5', -, -⟩
        · exact Or.inr h
        · exact absurd h5' h5
        · exact absurd h5' h5
  have hred_ep : ∀ p, 3 ≤ p → p ≤ m →
      5 ≤ (red L R D₀ ψ₀ (Sum.inl ((3 + p : ℕ) : ZMod n))).card := by
    intro p h3 hp
    have := card_red_ge' (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((3 + p : ℕ) : ZMod n)) (T := ∅) ?_
    · rw [card_empty] at this
      have := hLEcard ((3 + p : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
      · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        obtain rfl : p = n - 3 := by omega
        rw [hψ₀e2]
        exact Or.inr hβ₁e0
      · exfalso
        obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        omega
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
  -- Stage 1: the arc, by First Fit
  let a : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inl ((3 + p : ℕ) : ZMod n))
  let b : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))
  obtain ⟨ψ₁, h₁, hψ₁out, -⟩ := h₀.arc5a hR hEE hEP hPPw 3 m (by omega) (by omega) (by omega) a b
    (fun p _ _ => subset_refl _) (fun p _ _ => subset_refl _) hred_e4 hred_f5 (fun _ => hred_e5)
    hred_ep hred_fp
  have notarc_inr : ∀ k : ℕ, 2 ≤ k → k ≤ 4 → Sum.inr ((k : ℕ) : ZMod n) ∉ arcSet n 3 m := by
    intro k hk1 hk3 h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · exact Sum.inr_ne_inl h
    · rw [Sum.inr.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
  have notarc_inl : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → Sum.inl ((k : ℕ) : ZMod n) ∉ arcSet n 3 m := by
    intro k hk1 hk h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · rw [Sum.inl.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
    · exact Sum.inl_ne_inr h
  have hD₀col₁ : ∀ y ∈ D₀, ψ₁ y = ψ₀ y := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hψ₁out _ (notarc_inr 3 (by norm_num) (by norm_num))
    · exact hψ₁out _ (notarc_inl 2 (by norm_num) (by norm_num))
    · exact hψ₁out _ (notarc_inl 3 (by norm_num) le_rfl)
    · exact hψ₁out _ (notarc_inr 4 (by norm_num) le_rfl)
  -- arc neighbours of `f₂` and `e₁`
  have keyF2 : ∀ y ∈ arcSet n 3 m, R (Sum.inr ((2 : ℕ) : ZMod n)) y →
      y = Sum.inl ((3 + (n - 3) : ℕ) : ZMod n) ∨ y = Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n) ∨
      (5 ≤ (L (Sum.inr ((2 : ℕ) : ZMod n))).card ∧ y = Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
      obtain rfl : p = n - 3 := by omega
      exact Or.inl rfl
    · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | ⟨h6, h5, -, h⟩
      · omega
      · obtain rfl : p = n - 3 := by omega
        exact Or.inr (Or.inl rfl)
      · obtain rfl : p = 1 := by omega
        exact Or.inr (Or.inr ⟨h5, rfl⟩)
  have keyE1 : ∀ y ∈ arcSet n 3 m, R (Sum.inl ((1 : ℕ) : ZMod n)) y →
      y = Sum.inl ((3 + (n - 3) : ℕ) : ZMod n) ∨ y = Sum.inl ((3 + (n - 4) : ℕ) : ZMod n) ∨
      y = Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n) ∨ y = Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
      rcases (by omega : p = n - 3 ∨ p = n - 4) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
      rcases (by omega : p = n - 4 ∨ p = n - 3) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  -- Stage 2: `f₂`
  set D₁ := D₀ ∪ arcSet n 3 m with hD₁
  have hF2_T : ∀ y ∈ D₁, R (Sum.inr ((2 : ℕ) : ZMod n)) y →
      ψ₁ y ∉ L (Sum.inr ((2 : ℕ) : ZMod n)) ∨
      ψ₁ y ∈ ({ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))} : Finset (Fin 10)) ∨
      (5 ≤ (L (Sum.inr ((2 : ℕ) : ZMod n))).card ∧ ψ₁ y = ψ₁ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n))) := by
    intro y hy hxy
    rcases mem_union.1 hy with hy | hy
    · rw [hD₀col₁ y hy]
      left
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀f3, c2]; exact hα₁f2
      · rw [hψ₀e2, c2]; exact hβ₁f2
      · rw [hψ₀e3]; exact hα₂f2
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
    · rcases keyF2 y hy hxy with rfl | rfl | ⟨h5, rfl⟩
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr ⟨h5, rfl⟩)
  have hF2 : 2 ≤ (red L R D₁ ψ₁ (Sum.inr ((2 : ℕ) : ZMod n))).card := by
    have h2 : ({ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))} : Finset (Fin 10)).card ≤ 2 := card_le_two
    by_cases h5 : 5 ≤ (L (Sum.inr ((2 : ℕ) : ZMod n))).card
    · have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁)
        (x := Sum.inr ((2 : ℕ) : ZMod n))
        (T := insert (ψ₁ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)))
          {ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))}) ?_
      · have h3 := card_insert_le (ψ₁ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)))
          ({ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))} :
            Finset (Fin 10))
        omega
      · intro y hy hxy
        rcases hF2_T y hy hxy with h | h | ⟨-, h⟩
        · exact Or.inr h
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inl (h ▸ mem_insert_self _ _)
    · have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁)
        (x := Sum.inr ((2 : ℕ) : ZMod n))
        (T := {ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))}) ?_
      · have := hLP ((2 : ℕ) : ZMod n)
        omega
      · intro y hy hxy
        rcases hF2_T y hy hxy with h | h | ⟨h5', -⟩
        · exact Or.inr h
        · exact Or.inl h
        · exact absurd h5' h5
  obtain ⟨c₂, hc₂⟩ := card_pos.1 (by omega : 0 < (red L R D₁ ψ₁ (Sum.inr ((2 : ℕ) : ZMod n))).card)
  obtain ⟨ψ₂, h₂, hψ₂x, hψ₂o⟩ := h₁.single' hR hirr hc₂
  set D₂ : Finset (HEdge n) := insert (Sum.inr ((2 : ℕ) : ZMod n)) D₁ with hD₂
  have hψ₂D₁ : ∀ y ∈ D₁, ψ₂ y = ψ₁ y := by
    intro y hy
    refine hψ₂o y fun h => ?_
    subst h
    rcases mem_union.1 hy with hy | hy
    · simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with h | h | h | h
      · have := inr_natCast_inj (by omega) (by omega) h; omega
      · exact Sum.inr_ne_inl h
      · exact Sum.inr_ne_inl h
      · have := inr_natCast_inj (by omega) (by omega) h; omega
    · exact notarc_inr 2 le_rfl (by norm_num) hy
  -- Stage 3: `e₁`
  have hE1_T : ∀ y ∈ D₂, R (Sum.inl ((1 : ℕ) : ZMod n)) y →
      ψ₂ y ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) ∨
      ψ₂ y ∈ ({c₂, ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))} :
          Finset (Fin 10)) := by
    intro y hy hxy
    rcases mem_insert.1 hy with rfl | hy
    · rw [hψ₂x]; exact Or.inr (by simp)
    rw [hψ₂D₁ y hy]
    rcases mem_union.1 hy with hy | hy
    · rw [hD₀col₁ y hy]
      left
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀f3]; exact hα₁e1
      · rw [hψ₀e2]; exact hβ₁e1
      · rw [hψ₀e3]; exact hα₂e1
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
    · rcases keyE1 y hy hxy with rfl | rfl | rfl | rfl <;> exact Or.inr (by simp)
  have hE1 : 1 ≤ (red L R D₂ ψ₂ (Sum.inl ((1 : ℕ) : ZMod n))).card := by
    have key := card_red_ge' (L := L) (R := R) (D := D₂) (ψ := ψ₂)
      (x := Sum.inl ((1 : ℕ) : ZMod n))
      (T := {c₂, ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))})
      (fun y hy hxy => (hE1_T y hy hxy).symm)
    have h5 : ({c₂, ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))} :
          Finset (Fin 10)).card ≤ 5 := card_le_five
    have := hLEcard ((1 : ℕ) : ZMod n)
    omega
  obtain ⟨c₁', hc₁'⟩ := card_pos.1 hE1
  obtain ⟨ψ₃, h₃, -, -⟩ := h₂.single' hR hirr hc₁'
  -- all edges are coloured
  have huniv : insert (Sum.inl ((1 : ℕ) : ZMod n)) D₂ = univ := by
    refine eq_univ_of_forall fun z => ?_
    have hD₀D : D₀ ⊆ D₂ := fun y hy => mem_insert_of_mem (mem_union_left _ hy)
    have harc : arcSet n 3 m ⊆ D₂ := fun y hy => mem_insert_of_mem (mem_union_right _ hy)
    rcases z with i | i
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
        ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | hk4
      · have := inl_mem_arcSet (n := n) (s := 3) (m := m) (p := m) (by omega) le_rfl
        have e : ((3 + m : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
          rw [show (3 + m : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
        rw [e] at this
        exact mem_insert_of_mem (harc this)
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hD₀D (by simp [hD₀]))
      · exact mem_insert_of_mem (hD₀D (by simp [hD₀]))
      · have := inl_mem_arcSet (n := n) (s := 3) (m := m) (p := k - 3) (by omega) (by omega)
        rw [show (3 + (k - 3) : ℕ) = k by omega] at this
        exact mem_insert_of_mem (harc this)
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
        ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
        rfl | rfl | rfl | rfl | rfl | hk5
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := n - 4) (by omega) (by omega)
        have e : ((3 + (n - 4) + 1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
          rw [show (3 + (n - 4) + 1 : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
        rw [e] at this
        exact mem_insert_of_mem (harc this)
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := m) (by omega) le_rfl
        have e : ((3 + m + 1 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
          rw [show (3 + m + 1 : ℕ) = n + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add]
        rw [e] at this
        exact mem_insert_of_mem (harc this)
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (hD₀D (by simp [hD₀]))
      · exact mem_insert_of_mem (hD₀D (by simp [hD₀]))
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := k - 4) (by omega) (by omega)
        rw [show (3 + (k - 4) + 1 : ℕ) = k by omega] at this
        exact mem_insert_of_mem (harc this)
  rw [huniv] at h₃
  exact ⟨_, h₃.univ_elim⟩

/-- HHT 4c(v) (p. 159) in our indexing: `C₁ ∩ (L(f₂) ∪ L(f₃)) = ∅`, `β₁ ∈ C₁ ∖ C₄`;
`ψ(f₂) = ψ(f₄) = γ₂`, `ψ(e₂) = α₁`, `ψ(e₃) = β₁`, Lemma 2 (5b) on `e₄, …, e₀, f₅, …, f₁`, then
`e₁` (`≥ 1`) and `f₃` (`≥ 2 − 1`). Stated for any colour `β₁ ∉ L(e₁) ∪ L(f₂) ∪ L(f₃)` with
`β₁ ∈ L(e₃)`, so that it also covers `|C₁| = 1` with `β₁ = α₂ ∈ C₂ ∖ C₃`, `α₂ ∉ L(f₃)` (`hfin`:
then `|L(e₁)| ≥ 7` and `f₃` is coloured before `e₁`). -/
theorem core_case_4c_v (hn : 6 ≤ n) (C : ZMod n → Finset (Fin 10)) (hR : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨
      (j = i + 3 ∧ n = 6 ∧ 5 ≤ (L (Sum.inr i)).card ∧ 5 ≤ (L (Sum.inr j)).card))
    (hC : ∀ i, (C i).card ≤ 2) (hLE : ∀ i, L (Sum.inl i) = univ \ (C i ∪ C (i + 1)))
    (hLP : ∀ i, 4 ≤ (L (Sum.inr i)).card) (hCP : ∀ i, Disjoint (C i) (L (Sum.inr i)))
    (α₁ β₁ γ₂ : Fin 10) (hα₁ : α₁ ∈ C 1) (hβ₁e1 : β₁ ∉ L (Sum.inl 1)) (hαβ : α₁ ≠ β₁)
    (hα₁f2 : α₁ ∉ L (Sum.inr 2)) (hβ₁f2 : β₁ ∉ L (Sum.inr 2)) (hβ₁f3 : β₁ ∉ L (Sum.inr 3))
    (hα₁e2 : α₁ ∈ L (Sum.inl 2)) (hβ₁e3 : β₁ ∈ L (Sum.inl 3))
    (hγ₂ : γ₂ ∈ L (Sum.inr 2)) (hγ₄ : γ₂ ∈ L (Sum.inr 4))
    (hfin : α₁ ∉ L (Sum.inr 3) ∨ 7 ≤ (L (Sum.inl 1)).card) :
    ∃ ψ : HEdge n → Fin 10, (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y := by
  haveI : NeZero n := ⟨by omega⟩
  have hPPw : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6) :=
    fun i j h => (hPP i j h).imp_right (Or.imp_right fun h => ⟨h.1, h.2.1⟩)
  have c1 : ((1 : ℕ) : ZMod n) = 1 := Nat.cast_one
  have c2 : ((2 : ℕ) : ZMod n) = 2 := Nat.cast_ofNat
  have c3 : ((3 : ℕ) : ZMod n) = 3 := Nat.cast_ofNat
  have c4 : ((4 : ℕ) : ZMod n) = 4 := Nat.cast_ofNat
  have hLEcard : ∀ i, 6 ≤ (L (Sum.inl i)).card := by
    intro i
    rw [hLE, card_univ_diff, Fintype.card_fin]
    have := card_union_le (C i) (C (i + 1))
    have := hC i
    have := hC (i + 1)
    omega
  have hγα : γ₂ ≠ α₁ := fun h => hα₁f2 (h ▸ hγ₂)
  have hγβ : γ₂ ≠ β₁ := fun h => hβ₁f2 (h ▸ hγ₂)
  have hα₁e1 : α₁ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    rw [c1, hLE, mem_sdiff, mem_union]; exact fun h => h.2 (Or.inl hα₁)
  rw [← c1] at hβ₁e1
  have hα₁e0 : α₁ ∉ L (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)) := by
    rw [show (3 + (n - 3) : ℕ) = n by omega, ZMod.natCast_self, hLE, mem_sdiff, mem_union,
      zero_add]
    exact fun h => h.2 (Or.inr hα₁)
  have hα₁f1 : α₁ ∉ L (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)) := by
    rw [show (3 + (n - 3) + 1 : ℕ) = n + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
      Nat.cast_one]
    exact fun h => disjoint_left.1 (hCP 1) hα₁ h
  -- Stage 0: `f₂, f₄ ↦ γ₂`, `e₂ ↦ α₁`, `e₃ ↦ β₁`
  set D₀ : Finset (HEdge n) :=
    {Sum.inr ((2 : ℕ) : ZMod n), Sum.inr ((4 : ℕ) : ZMod n), Sum.inl ((2 : ℕ) : ZMod n),
      Sum.inl ((3 : ℕ) : ZMod n)} with hD₀
  let ψ₀ : HEdge n → Fin 10 := fun y => if y = Sum.inl ((2 : ℕ) : ZMod n) then α₁
    else if y = Sum.inl ((3 : ℕ) : ZMod n) then β₁ else γ₂
  have hψ₀e2 : ψ₀ (Sum.inl ((2 : ℕ) : ZMod n)) = α₁ := if_pos rfl
  have hψ₀e3 : ψ₀ (Sum.inl ((3 : ℕ) : ZMod n)) = β₁ := by
    have h2 : (Sum.inl ((3 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inl ((2 : ℕ) : ZMod n) := by
      intro h; have := inl_natCast_inj (by omega) (by omega) h; omega
    dsimp only [ψ₀]
    rw [if_neg h2, if_pos rfl]
  have hψ₀f : ∀ k, ψ₀ (Sum.inr k) = γ₂ := fun k => by simp [ψ₀]
  have h₀ : GoodOn L R D₀ ψ₀ := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [hD₀, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hψ₀f, c2]; exact hγ₂
      · rw [hψ₀f, c4]; exact hγ₄
      · rw [hψ₀e2, c2]; exact hα₁e2
      · rw [hψ₀e3, c3]; exact hβ₁e3
    · intro x hx y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact absurd hxy (hirr _)
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rw [hψ₀f, hψ₀e2]; exact hγα
      · rw [hψ₀f, hψ₀e3]; exact hγβ
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · exact absurd hxy (hirr _)
      · rw [hψ₀f, hψ₀e2]; exact hγα
      · rw [hψ₀f, hψ₀e3]; exact hγβ
      · rw [hψ₀e2, hψ₀f]; exact hγα.symm
      · rw [hψ₀e2, hψ₀f]; exact hγα.symm
      · exact absurd hxy (hirr _)
      · rw [hψ₀e2, hψ₀e3]; exact hαβ
      · rw [hψ₀e3, hψ₀f]; exact hγβ.symm
      · rw [hψ₀e3, hψ₀f]; exact hγβ.symm
      · rw [hψ₀e3, hψ₀e2]; exact hαβ.symm
      · exact absurd hxy (hirr _)
  have hψ₀T : ∀ y ∈ D₀, ψ₀ y ∈ ({α₁, β₁, γ₂} : Finset (Fin 10)) := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rw [hψ₀f]; simp
    · rw [hψ₀f]; simp
    · rw [hψ₀e2]; simp
    · rw [hψ₀e3]; simp
  set m := n - 3 with hm
  -- reduced lists on the arc `e₄..e₀, f₅..f₁` (`s = 3`)
  have hred_e4 : 3 ≤ (red L R D₀ ψ₀ (Sum.inl ((3 + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((3 + 1 : ℕ) : ZMod n)) (T := {α₁, β₁, γ₂}) (fun y hy _ => hψ₀T y hy)
    have h3 : ({α₁, β₁, γ₂} : Finset (Fin 10)).card ≤ 3 := card_le_three
    have := hLEcard ((3 + 1 : ℕ) : ZMod n)
    omega
  have hred_f5 : 2 ≤ (red L R D₀ ψ₀ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)) (T := {β₁, γ₂}) ?_
    · have h2 : ({β₁, γ₂} : Finset (Fin 10)).card ≤ 2 := card_le_two
      have := hLP ((3 + 1 + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀f]; simp
      · rw [hψ₀f]; simp
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · rw [hψ₀e3]; simp
  have hred_e5 : 3 ≤ (red L R D₀ ψ₀ (Sum.inl ((3 + 2 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((3 + 2 : ℕ) : ZMod n)) (T := {β₁, γ₂}) ?_
    · have h2 : ({β₁, γ₂} : Finset (Fin 10)).card ≤ 2 := card_le_two
      have := hLEcard ((3 + 2 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
      · rw [hψ₀f]; simp
      · exfalso
        obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        omega
      · rw [hψ₀e3]; simp
  have hred_fp : ∀ p, 2 ≤ p → p < m →
      4 ≤ (red L R D₀ ψ₀ (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))).card := by
    intro p h2 hp
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((3 + p + 1 : ℕ) : ZMod n)) (T := ∅) ?_
    · rw [card_empty] at this
      have := hLP ((3 + p + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      exfalso
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
  have hred_ep : ∀ p, 3 ≤ p → p ≤ m →
      5 ≤ (red L R D₀ ψ₀ (Sum.inl ((3 + p : ℕ) : ZMod n))).card := by
    intro p h3 hp
    have := card_red_ge' (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((3 + p : ℕ) : ZMod n)) (T := {γ₂}) ?_
    · rw [card_singleton] at this
      have := hLEcard ((3 + p : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀f]; exact Or.inl (by simp)
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
      · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        obtain rfl : p = n - 3 := by omega
        rw [hψ₀e2]
        exact Or.inr hα₁e0
      · exfalso
        obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        omega
  have hred_f1 : 3 ≤ (red L R D₀ ψ₀ (Sum.inr ((3 + m + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge' (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((3 + m + 1 : ℕ) : ZMod n)) (T := {γ₂}) ?_
    · rw [card_singleton] at this
      have := hLP ((3 + m + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀f]; exact Or.inl (by simp)
      · rw [hψ₀f]; exact Or.inl (by simp)
      · rw [hψ₀e2]; exact Or.inr hα₁f1
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
  -- Stage 1: the arc
  let a : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inl ((3 + p : ℕ) : ZMod n))
  let b : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))
  have hab : 3 ≤ (a 1 ∪ b 1).card := hred_e4.trans (card_le_card subset_union_left)
  obtain ⟨ψ₁, h₁, hψ₁out, -⟩ := h₀.arc hR hEE hEP hPPw 3 m (by omega) (by omega) a b
    (fun p _ _ => subset_refl _) (fun p _ _ => subset_refl _) (le_trans (by norm_num) hred_e4)
    hred_f5 hred_e5 (hred_fp 2 le_rfl (by omega)) hred_ep hred_fp hred_f1 hab
  have notarc_inr : ∀ k : ℕ, 2 ≤ k → k ≤ 4 → Sum.inr ((k : ℕ) : ZMod n) ∉ arcSet n 3 m := by
    intro k hk1 hk3 h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · exact Sum.inr_ne_inl h
    · rw [Sum.inr.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
  have notarc_inl : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → Sum.inl ((k : ℕ) : ZMod n) ∉ arcSet n 3 m := by
    intro k hk1 hk h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · rw [Sum.inl.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
    · exact Sum.inl_ne_inr h
  have hD₀col₁ : ∀ y ∈ D₀, ψ₁ y = ψ₀ y := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hψ₁out _ (notarc_inr 2 le_rfl (by norm_num))
    · exact hψ₁out _ (notarc_inr 4 (by norm_num) le_rfl)
    · exact hψ₁out _ (notarc_inl 2 (by norm_num) (by norm_num))
    · exact hψ₁out _ (notarc_inl 3 (by norm_num) le_rfl)
  -- arc neighbours of `e₁` and `f₃`
  have keyE1 : ∀ y ∈ arcSet n 3 m, R (Sum.inl ((1 : ℕ) : ZMod n)) y →
      y = Sum.inl ((3 + (n - 3) : ℕ) : ZMod n) ∨ y = Sum.inl ((3 + (n - 4) : ℕ) : ZMod n) ∨
      y = Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n) ∨ y = Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
      rcases (by omega : p = n - 3 ∨ p = n - 4) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
      rcases (by omega : p = n - 4 ∨ p = n - 3) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have keyF3 : ∀ y ∈ arcSet n 3 m, R (Sum.inr ((3 : ℕ) : ZMod n)) y →
      y = Sum.inl ((3 + 1 : ℕ) : ZMod n) ∨
      (5 ≤ (L (Sum.inr ((3 : ℕ) : ZMod n))).card ∧ y = Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n)) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
      obtain rfl : p = 1 := by omega
      exact Or.inl rfl
    · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | ⟨h6, h5, -, h⟩
      · omega
      · omega
      · obtain rfl : p = 2 := by omega
        exact Or.inr ⟨h5, rfl⟩
  -- the lists of `e₁` and `f₃` after the arc
  set D₁ := D₀ ∪ arcSet n 3 m with hD₁
  have hE1_T : ∀ y ∈ D₁, R (Sum.inl ((1 : ℕ) : ZMod n)) y →
      ψ₁ y ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) ∨
      ψ₁ y ∈ ({γ₂, ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))} :
          Finset (Fin 10)) := by
    intro y hy hxy
    rcases mem_union.1 hy with hy | hy
    · rw [hD₀col₁ y hy]
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀f]; exact Or.inr (by simp)
      · rw [hψ₀f]; exact Or.inr (by simp)
      · rw [hψ₀e2]; exact Or.inl hα₁e1
      · rw [hψ₀e3]; exact Or.inl hβ₁e1
    · rcases keyE1 y hy hxy with rfl | rfl | rfl | rfl <;> exact Or.inr (by simp)
  have hF3_T : ∀ y ∈ D₁, R (Sum.inr ((3 : ℕ) : ZMod n)) y →
      ψ₁ y ∉ L (Sum.inr ((3 : ℕ) : ZMod n)) ∨
      ψ₁ y ∈ ({α₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n))} : Finset (Fin 10)) ∨
      (5 ≤ (L (Sum.inr ((3 : ℕ) : ZMod n))).card ∧ ψ₁ y = ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))) := by
    intro y hy hxy
    rcases mem_union.1 hy with hy | hy
    · rw [hD₀col₁ y hy]
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀f]; exact Or.inr (Or.inl (by simp))
      · rw [hψ₀f]; exact Or.inr (Or.inl (by simp))
      · rw [hψ₀e2]; exact Or.inr (Or.inl (by simp))
      · rw [hψ₀e3, c3]; exact Or.inl hβ₁f3
    · rcases keyF3 y hy hxy with rfl | ⟨h5, rfl⟩
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr ⟨h5, rfl⟩)
  have hψe1D₁ : ∀ ψ' : HEdge n → Fin 10, (∀ y, y ≠ Sum.inl ((1 : ℕ) : ZMod n) → ψ' y = ψ₁ y) →
      ∀ y ∈ D₁, ψ' y = ψ₁ y := by
    intro ψ' hψ' y hy
    refine hψ' y fun h => ?_
    subst h
    rcases mem_union.1 hy with hy | hy
    · simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with h | h | h | h
      · exact Sum.inl_ne_inr h
      · exact Sum.inl_ne_inr h
      · have := inl_natCast_inj (by omega) (by omega) h; omega
      · have := inl_natCast_inj (by omega) (by omega) h; omega
    · exact notarc_inl 1 le_rfl (by norm_num) hy
  have hψf3D₁ : ∀ ψ' : HEdge n → Fin 10, (∀ y, y ≠ Sum.inr ((3 : ℕ) : ZMod n) → ψ' y = ψ₁ y) →
      ∀ y ∈ D₁, ψ' y = ψ₁ y := by
    intro ψ' hψ' y hy
    refine hψ' y fun h => ?_
    subst h
    rcases mem_union.1 hy with hy | hy
    · simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with h | h | h | h
      · have := inr_natCast_inj (by omega) (by omega) h; omega
      · have := inr_natCast_inj (by omega) (by omega) h; omega
      · exact Sum.inr_ne_inl h
      · exact Sum.inr_ne_inl h
    · exact notarc_inr 3 (by norm_num) (by norm_num) hy
  -- every edge is in `D₁`, or is `e₁` or `f₃`
  have hcov : ∀ z : HEdge n, z ∈ D₁ ∨ z = Sum.inl ((1 : ℕ) : ZMod n) ∨ z = Sum.inr ((3 : ℕ) : ZMod n) := by
    intro z
    have hD₀D : D₀ ⊆ D₁ := subset_union_left
    have harc : arcSet n 3 m ⊆ D₁ := subset_union_right
    rcases z with i | i
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
        ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | hk4
      · have := inl_mem_arcSet (n := n) (s := 3) (m := m) (p := m) (by omega) le_rfl
        have e : ((3 + m : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
          rw [show (3 + m : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
        rw [e] at this
        exact Or.inl (harc this)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (hD₀D (by simp [hD₀]))
      · exact Or.inl (hD₀D (by simp [hD₀]))
      · have := inl_mem_arcSet (n := n) (s := 3) (m := m) (p := k - 3) (by omega) (by omega)
        rw [show (3 + (k - 3) : ℕ) = k by omega] at this
        exact Or.inl (harc this)
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
        ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
        rfl | rfl | rfl | rfl | rfl | hk5
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := n - 4) (by omega) (by omega)
        have e : ((3 + (n - 4) + 1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
          rw [show (3 + (n - 4) + 1 : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
        rw [e] at this
        exact Or.inl (harc this)
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := m) (by omega) le_rfl
        have e : ((3 + m + 1 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
          rw [show (3 + m + 1 : ℕ) = n + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add]
        rw [e] at this
        exact Or.inl (harc this)
      · exact Or.inl (hD₀D (by simp [hD₀]))
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (hD₀D (by simp [hD₀]))
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := k - 4) (by omega) (by omega)
        rw [show (3 + (k - 4) + 1 : ℕ) = k by omega] at this
        exact Or.inl (harc this)
  have h5e : ({γ₂, ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
      ψ₁ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))} :
        Finset (Fin 10)).card ≤ 5 := card_le_five
  have h3f : ({α₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n))} : Finset (Fin 10)).card ≤ 3 :=
    card_le_three
  rcases hfin with hα₁f3 | h7
  · -- Stage 2: `e₁`, Stage 3: `f₃`
    have hE1 : 1 ≤ (red L R D₁ ψ₁ (Sum.inl ((1 : ℕ) : ZMod n))).card := by
      have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁)
        (x := Sum.inl ((1 : ℕ) : ZMod n))
        (T := {γ₂, ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))})
        (fun y hy hxy => (hE1_T y hy hxy).symm)
      have := hLEcard ((1 : ℕ) : ZMod n)
      omega
    obtain ⟨c₁, hc₁⟩ := card_pos.1 hE1
    obtain ⟨ψ₂, h₂, hψ₂x, hψ₂o⟩ := h₁.single' hR hirr hc₁
    have hψ₂D₁ := hψe1D₁ ψ₂ hψ₂o
    have hF3_T' : ∀ y ∈ insert (Sum.inl ((1 : ℕ) : ZMod n)) D₁, R (Sum.inr ((3 : ℕ) : ZMod n)) y →
        ψ₂ y ∉ L (Sum.inr ((3 : ℕ) : ZMod n)) ∨
        ψ₂ y ∈ ({c₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n))} : Finset (Fin 10)) ∨
        (5 ≤ (L (Sum.inr ((3 : ℕ) : ZMod n))).card ∧ ψ₂ y = ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))) := by
      intro y hy hxy
      rcases mem_insert.1 hy with rfl | hy
      · rw [hψ₂x]; exact Or.inr (Or.inl (by simp))
      rw [hψ₂D₁ y hy]
      rcases hF3_T y hy hxy with h | h | h
      · exact Or.inl h
      · simp only [mem_insert, mem_singleton] at h
        rcases h with h | h | h
        · rw [h, c3]; exact Or.inl hα₁f3
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inl (by simp [h]))
      · exact Or.inr (Or.inr h)
    have h3f' : ({c₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n))} : Finset (Fin 10)).card ≤ 3 :=
      card_le_three
    have hF3 : 1 ≤ (red L R (insert (Sum.inl ((1 : ℕ) : ZMod n)) D₁) ψ₂ (Sum.inr ((3 : ℕ) : ZMod n))).card := by
      by_cases h5 : 5 ≤ (L (Sum.inr ((3 : ℕ) : ZMod n))).card
      · have key := card_red_ge' (L := L) (R := R) (D := insert (Sum.inl ((1 : ℕ) : ZMod n)) D₁)
          (ψ := ψ₂) (x := Sum.inr ((3 : ℕ) : ZMod n))
          (T := insert (ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n)))
            {c₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n))}) ?_
        · have h4 := card_insert_le (ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n)))
            ({c₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n))} : Finset (Fin 10))
          omega
        · intro y hy hxy
          rcases hF3_T' y hy hxy with h | h | ⟨-, h⟩
          · exact Or.inr h
          · exact Or.inl (mem_insert_of_mem h)
          · exact Or.inl (h ▸ mem_insert_self _ _)
      · have key := card_red_ge' (L := L) (R := R) (D := insert (Sum.inl ((1 : ℕ) : ZMod n)) D₁)
          (ψ := ψ₂) (x := Sum.inr ((3 : ℕ) : ZMod n))
          (T := {c₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n))}) ?_
        · have := hLP ((3 : ℕ) : ZMod n)
          omega
        · intro y hy hxy
          rcases hF3_T' y hy hxy with h | h | ⟨h5', -⟩
          · exact Or.inr h
          · exact Or.inl h
          · exact absurd h5' h5
    obtain ⟨c₃, hc₃⟩ := card_pos.1 hF3
    obtain ⟨ψ₃, h₃, -, -⟩ := h₂.single' hR hirr hc₃
    have huniv : insert (Sum.inr ((3 : ℕ) : ZMod n)) (insert (Sum.inl ((1 : ℕ) : ZMod n)) D₁) = univ := by
      refine eq_univ_of_forall fun z => ?_
      rcases hcov z with h | rfl | rfl
      · exact mem_insert_of_mem (mem_insert_of_mem h)
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_self _ _
    rw [huniv] at h₃
    exact ⟨_, h₃.univ_elim⟩
  · -- Stage 2: `f₃`, Stage 3: `e₁` (`|L(e₁)| ≥ 7`)
    have hF3 : 1 ≤ (red L R D₁ ψ₁ (Sum.inr ((3 : ℕ) : ZMod n))).card := by
      by_cases h5 : 5 ≤ (L (Sum.inr ((3 : ℕ) : ZMod n))).card
      · have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁)
          (x := Sum.inr ((3 : ℕ) : ZMod n))
          (T := insert (ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n)))
            {α₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n))}) ?_
        · have h4 := card_insert_le (ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n)))
            ({α₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n))} : Finset (Fin 10))
          omega
        · intro y hy hxy
          rcases hF3_T y hy hxy with h | h | ⟨-, h⟩
          · exact Or.inr h
          · exact Or.inl (mem_insert_of_mem h)
          · exact Or.inl (h ▸ mem_insert_self _ _)
      · have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁)
          (x := Sum.inr ((3 : ℕ) : ZMod n))
          (T := {α₁, γ₂, ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n))}) ?_
        · have := hLP ((3 : ℕ) : ZMod n)
          omega
        · intro y hy hxy
          rcases hF3_T y hy hxy with h | h | ⟨h5', -⟩
          · exact Or.inr h
          · exact Or.inl h
          · exact absurd h5' h5
    obtain ⟨c₃, hc₃⟩ := card_pos.1 hF3
    obtain ⟨ψ₂, h₂, hψ₂x, hψ₂o⟩ := h₁.single' hR hirr hc₃
    have hψ₂D₁ := hψf3D₁ ψ₂ hψ₂o
    have hE1 : 1 ≤ (red L R (insert (Sum.inr ((3 : ℕ) : ZMod n)) D₁) ψ₂ (Sum.inl ((1 : ℕ) : ZMod n))).card := by
      have key := card_red_ge' (L := L) (R := R) (D := insert (Sum.inr ((3 : ℕ) : ZMod n)) D₁)
        (ψ := ψ₂) (x := Sum.inl ((1 : ℕ) : ZMod n))
        (T := insert c₃ {γ₂, ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)),
          ψ₁ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))}) ?_
      · have h6 := card_insert_le c₃ ({γ₂, ψ₁ (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)),
          ψ₁ (Sum.inl ((3 + (n - 4) : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + (n - 4) + 1 : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n))} : Finset (Fin 10))
        rw [← c1] at h7
        omega
      · intro y hy hxy
        rcases mem_insert.1 hy with rfl | hy
        · rw [hψ₂x]; exact Or.inl (mem_insert_self _ _)
        rw [hψ₂D₁ y hy]
        rcases hE1_T y hy hxy with h | h
        · exact Or.inr h
        · exact Or.inl (mem_insert_of_mem h)
    obtain ⟨c₁, hc₁⟩ := card_pos.1 hE1
    obtain ⟨ψ₃, h₃, -, -⟩ := h₂.single' hR hirr hc₁
    have huniv : insert (Sum.inl ((1 : ℕ) : ZMod n)) (insert (Sum.inr ((3 : ℕ) : ZMod n)) D₁) = univ := by
      refine eq_univ_of_forall fun z => ?_
      rcases hcov z with h | rfl | rfl
      · exact mem_insert_of_mem (mem_insert_of_mem h)
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
    rw [huniv] at h₃
    exact ⟨_, h₃.univ_elim⟩

/-- HHT 4c(iv) (pp. 158–159) in our indexing, `n ≥ 7`: `β₁ ∈ C₁ ∩ C₄`, `β₁ ∉ L(f₂)`,
`α₂ ∈ C₂ ∖ C₃`; `ψ(e₂) = β₁`, `ψ(e₃) = α₂`, `ψ(f₃) = α`, `ψ(f₄) = β`, then Lemma 2 (5b) on the
whole `Tₙ₋₂ = e₄, …, e₁, f₅, …, f₂` (`|S''(e₄)| ≥ 3` because `β₁ ∈ C₄`). -/
theorem core_case_4c_iv (hn : 7 ≤ n) (C : ZMod n → Finset (Fin 10)) (hR : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨
      (j = i + 3 ∧ n = 6 ∧ 5 ≤ (L (Sum.inr i)).card ∧ 5 ≤ (L (Sum.inr j)).card))
    (hC : ∀ i, (C i).card ≤ 2) (hLE : ∀ i, L (Sum.inl i) = univ \ (C i ∪ C (i + 1)))
    (hLP : ∀ i, 4 ≤ (L (Sum.inr i)).card) (hCP : ∀ i, Disjoint (C i) (L (Sum.inr i)))
    (β₁ α₂ : Fin 10) (hβ₁ : β₁ ∈ C 1) (hβ₄ : β₁ ∈ C 4) (hβ₁f2 : β₁ ∉ L (Sum.inr 2))
    (hβ₁e2 : β₁ ∈ L (Sum.inl 2)) (hα₂ : α₂ ∈ C 2) (hα₂e3 : α₂ ∈ L (Sum.inl 3)) (hα₂β : α₂ ≠ β₁) :
    ∃ ψ : HEdge n → Fin 10, (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y := by
  haveI : NeZero n := ⟨by omega⟩
  have hPPw : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6) :=
    fun i j h => (hPP i j h).imp_right (Or.imp_right fun h => ⟨h.1, h.2.1⟩)
  have c2 : ((2 : ℕ) : ZMod n) = 2 := Nat.cast_ofNat
  have c3 : ((3 : ℕ) : ZMod n) = 3 := Nat.cast_ofNat
  have c4 : ((4 : ℕ) : ZMod n) = 4 := Nat.cast_ofNat
  have hLEcard : ∀ i, 6 ≤ (L (Sum.inl i)).card := by
    intro i
    rw [hLE, card_univ_diff, Fintype.card_fin]
    have := card_union_le (C i) (C (i + 1))
    have := hC i
    have := hC (i + 1)
    omega
  have hβ₁e4 : β₁ ∉ L (Sum.inl ((3 + 1 : ℕ) : ZMod n)) := by
    rw [show ((3 + 1 : ℕ) : ZMod n) = 4 by norm_num, hLE, mem_sdiff, mem_union]
    exact fun h => h.2 (Or.inl hβ₄)
  have hβ₁e0 : β₁ ∉ L (Sum.inl ((3 + (n - 3) : ℕ) : ZMod n)) := by
    rw [show (3 + (n - 3) : ℕ) = n by omega, ZMod.natCast_self, hLE, mem_sdiff, mem_union,
      zero_add]
    exact fun h => h.2 (Or.inr hβ₁)
  have hβ₁e1 : β₁ ∉ L (Sum.inl ((3 + (n - 2) : ℕ) : ZMod n)) := by
    rw [show (3 + (n - 2) : ℕ) = n + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
      Nat.cast_one, hLE, mem_sdiff, mem_union]
    exact fun h => h.2 (Or.inl hβ₁)
  have hα₂e1 : α₂ ∉ L (Sum.inl ((3 + (n - 2) : ℕ) : ZMod n)) := by
    rw [show (3 + (n - 2) : ℕ) = n + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
      Nat.cast_one, hLE, mem_sdiff, mem_union, one_add_one_eq_two]
    exact fun h => h.2 (Or.inr hα₂)
  have hβ₁f1 : β₁ ∉ L (Sum.inr ((3 + (n - 3) + 1 : ℕ) : ZMod n)) := by
    rw [show (3 + (n - 3) + 1 : ℕ) = n + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add,
      Nat.cast_one]
    exact fun h => disjoint_left.1 (hCP 1) hβ₁ h
  have hβ₁f2' : β₁ ∉ L (Sum.inr ((3 + (n - 2) + 1 : ℕ) : ZMod n)) := by
    rw [show (3 + (n - 2) + 1 : ℕ) = n + 2 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, c2]
    exact hβ₁f2
  have hα₂f2' : α₂ ∉ L (Sum.inr ((3 + (n - 2) + 1 : ℕ) : ZMod n)) := by
    rw [show (3 + (n - 2) + 1 : ℕ) = n + 2 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, c2]
    exact fun h => disjoint_left.1 (hCP 2) hα₂ h
  -- the colours of `f₃` and `f₄`
  obtain ⟨α, hα⟩ : (((L (Sum.inr ((3 : ℕ) : ZMod n))).erase α₂).erase β₁).Nonempty := by
    rw [← card_pos]
    have := hLP ((3 : ℕ) : ZMod n)
    have := pred_card_le_card_erase (s := L (Sum.inr ((3 : ℕ) : ZMod n))) (a := α₂)
    have := pred_card_le_card_erase (s := (L (Sum.inr ((3 : ℕ) : ZMod n))).erase α₂) (a := β₁)
    omega
  rw [mem_erase, mem_erase] at hα
  obtain ⟨hαβ, hαα₂, hαL⟩ := hα
  obtain ⟨β, hβ⟩ : ((((L (Sum.inr ((4 : ℕ) : ZMod n))).erase α).erase α₂).erase β₁).Nonempty := by
    rw [← card_pos]
    have := hLP ((4 : ℕ) : ZMod n)
    have := pred_card_le_card_erase (s := L (Sum.inr ((4 : ℕ) : ZMod n))) (a := α)
    have := pred_card_le_card_erase (s := (L (Sum.inr ((4 : ℕ) : ZMod n))).erase α) (a := α₂)
    have := pred_card_le_card_erase (s := ((L (Sum.inr ((4 : ℕ) : ZMod n))).erase α).erase α₂)
      (a := β₁)
    omega
  rw [mem_erase, mem_erase, mem_erase] at hβ
  obtain ⟨hββ₁, hβα₂, hβα, hβL⟩ := hβ
  -- Stage 0: `e₂ ↦ β₁`, `e₃ ↦ α₂`, `f₃ ↦ α`, `f₄ ↦ β` (four distinct colours)
  set D₀ : Finset (HEdge n) :=
    {Sum.inl ((2 : ℕ) : ZMod n), Sum.inl ((3 : ℕ) : ZMod n), Sum.inr ((3 : ℕ) : ZMod n),
      Sum.inr ((4 : ℕ) : ZMod n)} with hD₀
  let ψ₀ : HEdge n → Fin 10 := fun y => if y = Sum.inl ((2 : ℕ) : ZMod n) then β₁
    else if y = Sum.inl ((3 : ℕ) : ZMod n) then α₂
    else if y = Sum.inr ((3 : ℕ) : ZMod n) then α else β
  have hψ₀e2 : ψ₀ (Sum.inl ((2 : ℕ) : ZMod n)) = β₁ := if_pos rfl
  have hψ₀e3 : ψ₀ (Sum.inl ((3 : ℕ) : ZMod n)) = α₂ := by
    have h2 : (Sum.inl ((3 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inl ((2 : ℕ) : ZMod n) := by
      intro h; have := inl_natCast_inj (by omega) (by omega) h; omega
    dsimp only [ψ₀]
    rw [if_neg h2, if_pos rfl]
  have hψ₀f3 : ψ₀ (Sum.inr ((3 : ℕ) : ZMod n)) = α := by
    simp only [ψ₀, reduceCtorEq, if_false, if_true]
  have hψ₀f4 : ψ₀ (Sum.inr ((4 : ℕ) : ZMod n)) = β := by
    simp only [ψ₀, reduceCtorEq, if_false]
    rw [if_neg]
    intro h; have := inr_natCast_inj (by omega) (by omega) h; omega
  have h₀ : GoodOn L R D₀ ψ₀ := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [hD₀, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hψ₀e2, c2]; exact hβ₁e2
      · rw [hψ₀e3, c3]; exact hα₂e3
      · rw [hψ₀f3]; exact hαL
      · rw [hψ₀f4]; exact hβL
    · intro x hx y hy hxy
      have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
      simp only [hD₀, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [hψ₀e2, hψ₀e3, hψ₀f3, hψ₀f4]
      · exact absurd rfl hne
      · exact hα₂β.symm
      · exact hαβ.symm
      · exact hββ₁.symm
      · exact hα₂β
      · exact absurd rfl hne
      · exact hαα₂.symm
      · exact hβα₂.symm
      · exact hαβ
      · exact hαα₂
      · exact absurd rfl hne
      · exact hβα.symm
      · exact hββ₁
      · exact hβα₂
      · exact hβα
      · exact absurd rfl hne
  set m := n - 2 with hm
  -- reduced lists on the arc `e₄..e₁, f₅..f₂` (`s = 3`, `m = n - 2`)
  have hred_e4 : 3 ≤ (red L R D₀ ψ₀ (Sum.inl ((3 + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge' (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((3 + 1 : ℕ) : ZMod n)) (T := {α₂, α, β}) ?_
    · have h3 : ({α₂, α, β} : Finset (Fin 10)).card ≤ 3 := card_le_three
      have := hLEcard ((3 + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀e2]; exact Or.inr hβ₁e4
      · rw [hψ₀e3]; exact Or.inl (by simp)
      · rw [hψ₀f3]; exact Or.inl (by simp)
      · rw [hψ₀f4]; exact Or.inl (by simp)
  have hred_f5 : 2 ≤ (red L R D₀ ψ₀ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)) (T := {α₂, β}) ?_
    · have h2 : ({α₂, β} : Finset (Fin 10)).card ≤ 2 := card_le_two
      have := hLP ((3 + 1 + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · rw [hψ₀e3]; simp
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rw [hψ₀f4]; simp
  have hred_e5 : 3 ≤ (red L R D₀ ψ₀ (Sum.inl ((3 + 2 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((3 + 2 : ℕ) : ZMod n)) (T := {α₂, β}) ?_
    · have h2 : ({α₂, β} : Finset (Fin 10)).card ≤ 2 := card_le_two
      have := hLEcard ((3 + 2 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        omega
      · rw [hψ₀e3]; simp
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
      · rw [hψ₀f4]; simp
  have hred_fp : ∀ p, 2 ≤ p → p < m →
      4 ≤ (red L R D₀ ψ₀ (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))).card := by
    intro p h2 hp
    have := card_red_ge' (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((3 + p + 1 : ℕ) : ZMod n)) (T := ∅) ?_
    · rw [card_empty] at this
      have := hLP ((3 + p + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        obtain rfl : p = n - 3 := by omega
        rw [hψ₀e2]
        exact Or.inr hβ₁f1
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
  have hred_ep : ∀ p, 3 ≤ p → p ≤ m →
      5 ≤ (red L R D₀ ψ₀ (Sum.inl ((3 + p : ℕ) : ZMod n))).card := by
    intro p h3 hp
    have := card_red_ge' (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((3 + p : ℕ) : ZMod n)) (T := {α}) ?_
    · rw [card_singleton] at this
      have := hLEcard ((3 + p : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        rw [hψ₀e2]
        rcases (by omega : p = n - 3 ∨ p = n - 2) with rfl | rfl
        · exact Or.inr hβ₁e0
        · exact Or.inr hβ₁e1
      · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        obtain rfl : p = n - 2 := by omega
        rw [hψ₀e3]
        exact Or.inr hα₂e1
      · rw [hψ₀f3]; exact Or.inl (by simp)
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
  have hred_f2 : 3 ≤ (red L R D₀ ψ₀ (Sum.inr ((3 + m + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge' (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((3 + m + 1 : ℕ) : ZMod n)) (T := {α}) ?_
    · rw [card_singleton] at this
      have := hLP ((3 + m + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀e2]; exact Or.inr hβ₁f2'
      · rw [hψ₀e3]; exact Or.inr hα₂f2'
      · rw [hψ₀f3]; exact Or.inl (by simp)
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
  -- Stage 1: the arc, which colours everything else
  let a : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inl ((3 + p : ℕ) : ZMod n))
  let b : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))
  have hab : 3 ≤ (a 1 ∪ b 1).card := hred_e4.trans (card_le_card subset_union_left)
  obtain ⟨ψ₁, h₁, -, -⟩ := h₀.arc5b hR hEE hEP hPPw 3 m (by omega) (by omega) (by omega) a b
    (fun p _ _ => subset_refl _) (fun p _ _ => subset_refl _) (le_trans (by norm_num) hred_e4)
    hred_f5 hred_e5 (hred_fp 2 le_rfl (by omega)) hred_ep hred_fp hred_f2 hab
  have huniv : D₀ ∪ arcSet n 3 m = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases z with i | i
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
        ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | hk4
      · have := inl_mem_arcSet (n := n) (s := 3) (m := m) (p := n - 3) (by omega) (by omega)
        have e : ((3 + (n - 3) : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
          rw [show (3 + (n - 3) : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
        rw [e] at this
        exact mem_union_right _ this
      · have := inl_mem_arcSet (n := n) (s := 3) (m := m) (p := m) (by omega) le_rfl
        have e : ((3 + m : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
          rw [show (3 + m : ℕ) = n + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add]
        rw [e] at this
        exact mem_union_right _ this
      · exact mem_union_left _ (by simp [hD₀])
      · exact mem_union_left _ (by simp [hD₀])
      · have := inl_mem_arcSet (n := n) (s := 3) (m := m) (p := k - 3) (by omega) (by omega)
        rw [show (3 + (k - 3) : ℕ) = k by omega] at this
        exact mem_union_right _ this
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
        ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
        rfl | rfl | rfl | rfl | rfl | hk5
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := n - 4) (by omega) (by omega)
        have e : ((3 + (n - 4) + 1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
          rw [show (3 + (n - 4) + 1 : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
        rw [e] at this
        exact mem_union_right _ this
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := n - 3) (by omega) (by omega)
        have e : ((3 + (n - 3) + 1 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
          rw [show (3 + (n - 3) + 1 : ℕ) = n + 1 by omega, Nat.cast_add, ZMod.natCast_self,
            zero_add]
        rw [e] at this
        exact mem_union_right _ this
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := m) (by omega) le_rfl
        have e : ((3 + m + 1 : ℕ) : ZMod n) = ((2 : ℕ) : ZMod n) := by
          rw [show (3 + m + 1 : ℕ) = n + 2 by omega, Nat.cast_add, ZMod.natCast_self, zero_add]
        rw [e] at this
        exact mem_union_right _ this
      · exact mem_union_left _ (by simp [hD₀])
      · exact mem_union_left _ (by simp [hD₀])
      · have := inr_mem_arcSet (n := n) (s := 3) (m := m) (p := k - 4) (by omega) (by omega)
        rw [show (3 + (k - 4) + 1 : ℕ) = k by omega] at this
        exact mem_union_right _ this
  rw [huniv] at h₁
  exact ⟨_, h₁.univ_elim⟩

/-- The case `|C₁| ≤ 1` (so `|L(e₀)|, |L(e₁)| ≥ 7`), `C₁ = {α₁}`, `α₁ ∉ L(f₂)`, with
`α₂ ∈ (C₂ ∖ C₃) ∩ L(f₃)`: `ψ(e₂) = α₁`, `ψ(f₃) = α₂`, Lemma 2 (5b) on `e₃, …, eₙ₋₁, f₄, …, f₀`,
then `e₀, f₁, f₂, e₁` with four distinct colours from their reduced lists (sizes `≥ 3, 2, 3, 4`). -/
theorem core_case_4c_V3 (hn : 6 ≤ n) (C : ZMod n → Finset (Fin 10)) (hR : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨
      (j = i + 3 ∧ n = 6 ∧ 5 ≤ (L (Sum.inr i)).card ∧ 5 ≤ (L (Sum.inr j)).card))
    (hC : ∀ i, (C i).card ≤ 2) (hLE : ∀ i, L (Sum.inl i) = univ \ (C i ∪ C (i + 1)))
    (hLP : ∀ i, 4 ≤ (L (Sum.inr i)).card) (hCP : ∀ i, Disjoint (C i) (L (Sum.inr i)))
    (α₁ α₂ : Fin 10) (hα₁ : α₁ ∈ C 1) (hC1 : (C 1).card ≤ 1) (hα₁f2 : α₁ ∉ L (Sum.inr 2))
    (hα₁e2 : α₁ ∈ L (Sum.inl 2)) (hα₂ : α₂ ∈ C 2) (hα₂f3 : α₂ ∈ L (Sum.inr 3)) (hαα : α₁ ≠ α₂) :
    ∃ ψ : HEdge n → Fin 10, (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y := by
  haveI : NeZero n := ⟨by omega⟩
  have hPPw : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6) :=
    fun i j h => (hPP i j h).imp_right (Or.imp_right fun h => ⟨h.1, h.2.1⟩)
  have c0 : ((0 : ℕ) : ZMod n) = 0 := Nat.cast_zero
  have c1 : ((1 : ℕ) : ZMod n) = 1 := Nat.cast_one
  have c2 : ((2 : ℕ) : ZMod n) = 2 := Nat.cast_ofNat
  have c3 : ((3 : ℕ) : ZMod n) = 3 := Nat.cast_ofNat
  have hLEcard : ∀ i, 6 ≤ (L (Sum.inl i)).card := by
    intro i
    rw [hLE, card_univ_diff, Fintype.card_fin]
    have := card_union_le (C i) (C (i + 1))
    have := hC i
    have := hC (i + 1)
    omega
  have hLE0 : 7 ≤ (L (Sum.inl ((0 : ℕ) : ZMod n))).card := by
    rw [c0, hLE, card_univ_diff, Fintype.card_fin, zero_add]
    have := card_union_le (C 0) (C 1)
    have := hC 0
    omega
  have hLE1 : 7 ≤ (L (Sum.inl ((1 : ℕ) : ZMod n))).card := by
    rw [c1, hLE, card_univ_diff, Fintype.card_fin, one_add_one_eq_two]
    have := card_union_le (C 1) (C 2)
    have := hC 2
    omega
  have hα₁e0 : α₁ ∉ L (Sum.inl ((0 : ℕ) : ZMod n)) := by
    rw [c0, hLE, mem_sdiff, mem_union, zero_add]; exact fun h => h.2 (Or.inr hα₁)
  have hα₁e1 : α₁ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    rw [c1, hLE, mem_sdiff, mem_union]; exact fun h => h.2 (Or.inl hα₁)
  have hα₂e1 : α₂ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    rw [c1, hLE, mem_sdiff, mem_union, one_add_one_eq_two]; exact fun h => h.2 (Or.inr hα₂)
  have hα₁f1 : α₁ ∉ L (Sum.inr ((1 : ℕ) : ZMod n)) := by
    rw [c1]; exact fun h => disjoint_left.1 (hCP 1) hα₁ h
  have hα₂f2 : α₂ ∉ L (Sum.inr ((2 : ℕ) : ZMod n)) := by
    rw [c2]; exact fun h => disjoint_left.1 (hCP 2) hα₂ h
  rw [← c2] at hα₁f2
  -- Stage 0: `e₂ ↦ α₁`, `f₃ ↦ α₂`
  set D₀ : Finset (HEdge n) := {Sum.inl ((2 : ℕ) : ZMod n), Sum.inr ((3 : ℕ) : ZMod n)} with hD₀
  let ψ₀ : HEdge n → Fin 10 := fun y => if y = Sum.inl ((2 : ℕ) : ZMod n) then α₁ else α₂
  have hψ₀e2 : ψ₀ (Sum.inl ((2 : ℕ) : ZMod n)) = α₁ := if_pos rfl
  have hψ₀f : ∀ k, ψ₀ (Sum.inr k) = α₂ := fun k => if_neg (by simp)
  have h₀ : GoodOn L R D₀ ψ₀ := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [hD₀, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [hψ₀e2, c2]; exact hα₁e2
      · rw [hψ₀f, c3]; exact hα₂f3
    · intro x hx y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd hxy (hirr _)
      · rw [hψ₀e2, hψ₀f]; exact hαα
      · rw [hψ₀e2, hψ₀f]; exact hαα.symm
      · exact absurd hxy (hirr _)
  have hψ₀T : ∀ y ∈ D₀, ψ₀ y ∈ ({α₁, α₂} : Finset (Fin 10)) := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · rw [hψ₀e2]; simp
    · rw [hψ₀f]; simp
  have h2 : ({α₁, α₂} : Finset (Fin 10)).card ≤ 2 := card_le_two
  set m := n - 3 with hm
  -- reduced lists on the arc `e₃..eₙ₋₁, f₄..f₀` (`s = 2`)
  have hred_e3 : 4 ≤ (red L R D₀ ψ₀ (Sum.inl ((2 + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((2 + 1 : ℕ) : ZMod n)) (T := {α₁, α₂}) (fun y hy _ => hψ₀T y hy)
    have := hLEcard ((2 + 1 : ℕ) : ZMod n)
    omega
  have hred_f4 : 2 ≤ (red L R D₀ ψ₀ (Sum.inr ((2 + 1 + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((2 + 1 + 1 : ℕ) : ZMod n)) (T := {α₁, α₂}) (fun y hy _ => hψ₀T y hy)
    have := hLP ((2 + 1 + 1 : ℕ) : ZMod n)
    omega
  have hred_e4 : 3 ≤ (red L R D₀ ψ₀ (Sum.inl ((2 + 2 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((2 + 2 : ℕ) : ZMod n)) (T := {α₁, α₂}) (fun y hy _ => hψ₀T y hy)
    have := hLEcard ((2 + 2 : ℕ) : ZMod n)
    omega
  have hred_fp : ∀ p, 2 ≤ p → p < m →
      4 ≤ (red L R D₀ ψ₀ (Sum.inr ((2 + p + 1 : ℕ) : ZMod n))).card := by
    intro p h2 hp
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((2 + p + 1 : ℕ) : ZMod n)) (T := ∅) ?_
    · rw [card_empty] at this
      have := hLP ((2 + p + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      exfalso
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
  have hred_ep : ∀ p, 3 ≤ p → p ≤ m →
      5 ≤ (red L R D₀ ψ₀ (Sum.inl ((2 + p : ℕ) : ZMod n))).card := by
    intro p h3 hp
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((2 + p : ℕ) : ZMod n)) (T := ∅) ?_
    · rw [card_empty] at this
      have := hLEcard ((2 + p : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      exfalso
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        omega
      · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
  have hred_f0 : 3 ≤ (red L R D₀ ψ₀ (Sum.inr ((2 + m + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((2 + m + 1 : ℕ) : ZMod n)) (T := {α₂}) ?_
    · rw [card_singleton] at this
      have := hLP ((2 + m + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · rw [hψ₀f]; simp
  -- Stage 1: the arc
  let a : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inl ((2 + p : ℕ) : ZMod n))
  let b : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inr ((2 + p + 1 : ℕ) : ZMod n))
  have hab : 3 ≤ (a 1 ∪ b 1).card :=
    (le_trans (by norm_num) hred_e3).trans (card_le_card subset_union_left)
  obtain ⟨ψ₁, h₁, hψ₁out, -⟩ := h₀.arc hR hEE hEP hPPw 2 m (by omega) (by omega) a b
    (fun p _ _ => subset_refl _) (fun p _ _ => subset_refl _) (le_trans (by norm_num) hred_e3)
    hred_f4 hred_e4 (hred_fp 2 le_rfl (by omega)) hred_ep hred_fp hred_f0 hab
  have notarc_inr : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → Sum.inr ((k : ℕ) : ZMod n) ∉ arcSet n 2 m := by
    intro k hk1 hk3 h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · exact Sum.inr_ne_inl h
    · rw [Sum.inr.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
  have notarc_inl : ∀ k : ℕ, k ≤ 2 → Sum.inl ((k : ℕ) : ZMod n) ∉ arcSet n 2 m := by
    intro k hk h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · rw [Sum.inl.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
    · exact Sum.inl_ne_inr h
  have hD₀col₁ : ∀ y ∈ D₀, ψ₁ y = ψ₀ y := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hψ₁out _ (notarc_inl 2 le_rfl)
    · exact hψ₁out _ (notarc_inr 3 (by norm_num) le_rfl)
  set D₁ := D₀ ∪ arcSet n 2 m with hD₁
  -- arc neighbours of `e₀`, `f₁`, `f₂`, `e₁`
  have keyE0 : ∀ y ∈ arcSet n 2 m, R (Sum.inl ((0 : ℕ) : ZMod n)) y →
      y = Sum.inl ((2 + (n - 3) : ℕ) : ZMod n) ∨ y = Sum.inl ((2 + (n - 4) : ℕ) : ZMod n) ∨
      y = Sum.inr ((2 + (n - 4) + 1 : ℕ) : ZMod n) ∨ y = Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
      rcases (by omega : p = n - 3 ∨ p = n - 4) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
      rcases (by omega : p = n - 4 ∨ p = n - 3) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have keyF1 : ∀ y ∈ arcSet n 2 m, R (Sum.inr ((1 : ℕ) : ZMod n)) y →
      y = Sum.inl ((2 + (n - 3) : ℕ) : ZMod n) ∨ y = Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n) ∨
      (5 ≤ (L (Sum.inr ((1 : ℕ) : ZMod n))).card ∧ y = Sum.inr ((2 + 1 + 1 : ℕ) : ZMod n)) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
      obtain rfl : p = n - 3 := by omega
      exact Or.inl rfl
    · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | ⟨h6, h5, -, h⟩
      · omega
      · obtain rfl : p = n - 3 := by omega
        exact Or.inr (Or.inl rfl)
      · obtain rfl : p = 1 := by omega
        exact Or.inr (Or.inr ⟨h5, rfl⟩)
  have keyF2 : ∀ y ∈ arcSet n 2 m, R (Sum.inr ((2 : ℕ) : ZMod n)) y →
      y = Sum.inl ((2 + 1 : ℕ) : ZMod n) ∨
      (5 ≤ (L (Sum.inr ((2 : ℕ) : ZMod n))).card ∧ y = Sum.inr ((2 + 2 + 1 : ℕ) : ZMod n)) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
      obtain rfl : p = 1 := by omega
      exact Or.inl rfl
    · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | ⟨h6, h5, -, h⟩
      · omega
      · omega
      · obtain rfl : p = 2 := by omega
        exact Or.inr ⟨h5, rfl⟩
  have keyE1 : ∀ y ∈ arcSet n 2 m, R (Sum.inl ((1 : ℕ) : ZMod n)) y →
      y = Sum.inl ((2 + 1 : ℕ) : ZMod n) ∨ y = Sum.inl ((2 + (n - 3) : ℕ) : ZMod n) ∨
      y = Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n) := by
    intro y hy hxy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
      rcases (by omega : p = 1 ∨ p = n - 3) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
      obtain rfl : p = n - 3 := by omega
      exact Or.inr (Or.inr rfl)
  -- the four reduced lists
  have hE0 : 3 ≤ (red L R D₁ ψ₁ (Sum.inl ((0 : ℕ) : ZMod n))).card := by
    have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁) (x := Sum.inl ((0 : ℕ) : ZMod n))
      (T := {ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 4) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((2 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))}) ?_
    · have h4 : ({ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 4) : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((2 + (n - 4) + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))} :
            Finset (Fin 10)).card ≤ 4 := card_le_four
      omega
    · intro y hy hxy
      rcases mem_union.1 hy with hy | hy
      · rw [hD₀col₁ y hy]
        simp only [hD₀, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · rw [hψ₀e2]; exact Or.inr hα₁e0
        · exfalso
          obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
          omega
      · rcases keyE0 y hy hxy with rfl | rfl | rfl | rfl <;> exact Or.inl (by simp)
  have hF1 : 2 ≤ (red L R D₁ ψ₁ (Sum.inr ((1 : ℕ) : ZMod n))).card := by
    have hT : ∀ y ∈ D₁, R (Sum.inr ((1 : ℕ) : ZMod n)) y →
        ψ₁ y ∉ L (Sum.inr ((1 : ℕ) : ZMod n)) ∨
        ψ₁ y ∈ ({ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))} : Finset (Fin 10)) ∨
        (5 ≤ (L (Sum.inr ((1 : ℕ) : ZMod n))).card ∧ ψ₁ y = ψ₁ (Sum.inr ((2 + 1 + 1 : ℕ) : ZMod n))) := by
      intro y hy hxy
      rcases mem_union.1 hy with hy | hy
      · rw [hD₀col₁ y hy]
        simp only [hD₀, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · rw [hψ₀e2]; exact Or.inl hα₁f1
        · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rcases keyF1 y hy hxy with rfl | rfl | ⟨h5, rfl⟩
        · exact Or.inr (Or.inl (by simp))
        · exact Or.inr (Or.inl (by simp))
        · exact Or.inr (Or.inr ⟨h5, rfl⟩)
    have h2' : ({ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))} : Finset (Fin 10)).card ≤ 2 := card_le_two
    by_cases h5 : 5 ≤ (L (Sum.inr ((1 : ℕ) : ZMod n))).card
    · have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁) (x := Sum.inr ((1 : ℕ) : ZMod n))
        (T := insert (ψ₁ (Sum.inr ((2 + 1 + 1 : ℕ) : ZMod n)))
          {ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))}) ?_
      · have h3 := card_insert_le (ψ₁ (Sum.inr ((2 + 1 + 1 : ℕ) : ZMod n)))
          ({ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))} :
            Finset (Fin 10))
        omega
      · intro y hy hxy
        rcases hT y hy hxy with h | h | ⟨-, h⟩
        · exact Or.inr h
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inl (h ▸ mem_insert_self _ _)
    · have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁) (x := Sum.inr ((1 : ℕ) : ZMod n))
        (T := {ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))}) ?_
      · have := hLP ((1 : ℕ) : ZMod n)
        omega
      · intro y hy hxy
        rcases hT y hy hxy with h | h | ⟨h5', -⟩
        · exact Or.inr h
        · exact Or.inl h
        · exact absurd h5' h5
  have hF2 : 3 ≤ (red L R D₁ ψ₁ (Sum.inr ((2 : ℕ) : ZMod n))).card := by
    have hT : ∀ y ∈ D₁, R (Sum.inr ((2 : ℕ) : ZMod n)) y →
        ψ₁ y ∉ L (Sum.inr ((2 : ℕ) : ZMod n)) ∨ ψ₁ y = ψ₁ (Sum.inl ((2 + 1 : ℕ) : ZMod n)) ∨
        (5 ≤ (L (Sum.inr ((2 : ℕ) : ZMod n))).card ∧ ψ₁ y = ψ₁ (Sum.inr ((2 + 2 + 1 : ℕ) : ZMod n))) := by
      intro y hy hxy
      rcases mem_union.1 hy with hy | hy
      · rw [hD₀col₁ y hy]
        simp only [hD₀, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · rw [hψ₀e2]; exact Or.inl hα₁f2
        · rw [hψ₀f]; exact Or.inl hα₂f2
      · rcases keyF2 y hy hxy with rfl | ⟨h5, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨h5, rfl⟩)
    by_cases h5 : 5 ≤ (L (Sum.inr ((2 : ℕ) : ZMod n))).card
    · have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁) (x := Sum.inr ((2 : ℕ) : ZMod n))
        (T := {ψ₁ (Sum.inl ((2 + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + 2 + 1 : ℕ) : ZMod n))}) ?_
      · have h2' : ({ψ₁ (Sum.inl ((2 + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((2 + 2 + 1 : ℕ) : ZMod n))} :
            Finset (Fin 10)).card ≤ 2 := card_le_two
        omega
      · intro y hy hxy
        rcases hT y hy hxy with h | h | ⟨-, h⟩
        · exact Or.inr h
        · exact Or.inl (by rw [h]; simp)
        · exact Or.inl (by rw [h]; simp)
    · have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁) (x := Sum.inr ((2 : ℕ) : ZMod n))
        (T := {ψ₁ (Sum.inl ((2 + 1 : ℕ) : ZMod n))}) ?_
      · rw [card_singleton] at key
        have := hLP ((2 : ℕ) : ZMod n)
        omega
      · intro y hy hxy
        rcases hT y hy hxy with h | h | ⟨h5', -⟩
        · exact Or.inr h
        · exact Or.inl (by rw [h]; simp)
        · exact absurd h5' h5
  have hE1 : 4 ≤ (red L R D₁ ψ₁ (Sum.inl ((1 : ℕ) : ZMod n))).card := by
    have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁) (x := Sum.inl ((1 : ℕ) : ZMod n))
      (T := {ψ₁ (Sum.inl ((2 + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))}) ?_
    · have h3 : ({ψ₁ (Sum.inl ((2 + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inl ((2 + (n - 3) : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((2 + (n - 3) + 1 : ℕ) : ZMod n))} : Finset (Fin 10)).card ≤ 3 := card_le_three
      omega
    · intro y hy hxy
      rcases mem_union.1 hy with hy | hy
      · rw [hD₀col₁ y hy]
        simp only [hD₀, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · rw [hψ₀e2]; exact Or.inr hα₁e1
        · rw [hψ₀f]; exact Or.inr hα₂e1
      · rcases keyE1 y hy hxy with rfl | rfl | rfl <;> exact Or.inl (by simp)
  -- four distinct colours
  obtain ⟨c₀, hc₀⟩ := card_pos.1 (by omega : 0 < (red L R D₁ ψ₁ (Sum.inl ((0 : ℕ) : ZMod n))).card)
  obtain ⟨c₁, hc₁⟩ : ((red L R D₁ ψ₁ (Sum.inr ((1 : ℕ) : ZMod n))).erase c₀).Nonempty := by
    rw [← card_pos]
    have := pred_card_le_card_erase (s := red L R D₁ ψ₁ (Sum.inr ((1 : ℕ) : ZMod n))) (a := c₀)
    omega
  rw [mem_erase] at hc₁
  obtain ⟨hc₁₀, hc₁⟩ := hc₁
  obtain ⟨c₂, hc₂⟩ : (((red L R D₁ ψ₁ (Sum.inr ((2 : ℕ) : ZMod n))).erase c₀).erase c₁).Nonempty := by
    rw [← card_pos]
    have := pred_card_le_card_erase (s := red L R D₁ ψ₁ (Sum.inr ((2 : ℕ) : ZMod n))) (a := c₀)
    have := pred_card_le_card_erase (s := (red L R D₁ ψ₁ (Sum.inr ((2 : ℕ) : ZMod n))).erase c₀) (a := c₁)
    omega
  rw [mem_erase, mem_erase] at hc₂
  obtain ⟨hc₂₁, hc₂₀, hc₂⟩ := hc₂
  obtain ⟨c₃, hc₃⟩ : ((((red L R D₁ ψ₁ (Sum.inl ((1 : ℕ) : ZMod n))).erase c₀).erase c₁).erase c₂).Nonempty := by
    rw [← card_pos]
    have := pred_card_le_card_erase (s := red L R D₁ ψ₁ (Sum.inl ((1 : ℕ) : ZMod n))) (a := c₀)
    have := pred_card_le_card_erase (s := (red L R D₁ ψ₁ (Sum.inl ((1 : ℕ) : ZMod n))).erase c₀) (a := c₁)
    have := pred_card_le_card_erase
      (s := ((red L R D₁ ψ₁ (Sum.inl ((1 : ℕ) : ZMod n))).erase c₀).erase c₁) (a := c₂)
    omega
  rw [mem_erase, mem_erase, mem_erase] at hc₃
  obtain ⟨hc₃₂, hc₃₁, hc₃₀, hc₃⟩ := hc₃
  -- Stage 2: `e₀, f₁, f₂, e₁` at once
  have hne01 : (Sum.inl ((0 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inl ((1 : ℕ) : ZMod n) :=
    fun h => by have := inl_natCast_inj (by omega) (by omega) h; omega
  have hne12 : (Sum.inr ((1 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inr ((2 : ℕ) : ZMod n) :=
    fun h => by have := inr_natCast_inj (by omega) (by omega) h; omega
  let ψ' : HEdge n → Fin 10 := fun z => if z = Sum.inl ((0 : ℕ) : ZMod n) then c₀
    else if z = Sum.inr ((1 : ℕ) : ZMod n) then c₁
    else if z = Sum.inr ((2 : ℕ) : ZMod n) then c₂ else c₃
  have hψ'0 : ψ' (Sum.inl ((0 : ℕ) : ZMod n)) = c₀ := if_pos rfl
  have hψ'1 : ψ' (Sum.inr ((1 : ℕ) : ZMod n)) = c₁ := by
    dsimp only [ψ']; rw [if_neg Sum.inr_ne_inl, if_pos rfl]
  have hψ'2 : ψ' (Sum.inr ((2 : ℕ) : ZMod n)) = c₂ := by
    dsimp only [ψ']; rw [if_neg Sum.inr_ne_inl, if_neg hne12.symm, if_pos rfl]
  have hψ'3 : ψ' (Sum.inl ((1 : ℕ) : ZMod n)) = c₃ := by
    dsimp only [ψ']; rw [if_neg hne01.symm, if_neg Sum.inl_ne_inr, if_neg Sum.inl_ne_inr]
  set D' : Finset (HEdge n) := {Sum.inl ((0 : ℕ) : ZMod n), Sum.inr ((1 : ℕ) : ZMod n),
    Sum.inr ((2 : ℕ) : ZMod n), Sum.inl ((1 : ℕ) : ZMod n)} with hD'
  have h₂ := h₁.extend hR (D' := D') (ψ' := ψ') ?_ ?_
  · have huniv : D₁ ∪ D' = univ := by
      refine eq_univ_of_forall fun z => ?_
      have hD₀D : D₀ ⊆ D₁ := subset_union_left
      have harc : arcSet n 2 m ⊆ D₁ := subset_union_right
      rcases z with i | i
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
          ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
        · exact mem_union_right _ (by simp [hD'])
        · exact mem_union_right _ (by simp [hD'])
        · exact mem_union_left _ (hD₀D (by simp [hD₀]))
        · have := inl_mem_arcSet (n := n) (s := 2) (m := m) (p := k - 2) (by omega) (by omega)
          rw [show (2 + (k - 2) : ℕ) = k by omega] at this
          exact mem_union_left _ (harc this)
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
          ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | hk4
        · have := inr_mem_arcSet (n := n) (s := 2) (m := m) (p := m) (by omega) le_rfl
          have e : ((2 + m + 1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
            rw [show (2 + m + 1 : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
          rw [e] at this
          exact mem_union_left _ (harc this)
        · exact mem_union_right _ (by simp [hD'])
        · exact mem_union_right _ (by simp [hD'])
        · exact mem_union_left _ (hD₀D (by simp [hD₀]))
        · have := inr_mem_arcSet (n := n) (s := 2) (m := m) (p := k - 3) (by omega) (by omega)
          rw [show (2 + (k - 3) + 1 : ℕ) = k by omega] at this
          exact mem_union_left _ (harc this)
    rw [huniv] at h₂
    exact ⟨_, h₂.univ_elim⟩
  · intro x hx y hy hxy
    have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
    simp only [hD', mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp only [hψ'0, hψ'1, hψ'2, hψ'3]
    · exact absurd rfl hne
    · exact hc₁₀.symm
    · exact hc₂₀.symm
    · exact hc₃₀.symm
    · exact hc₁₀
    · exact absurd rfl hne
    · exact hc₂₁.symm
    · exact hc₃₁.symm
    · exact hc₂₀
    · exact hc₂₁
    · exact absurd rfl hne
    · exact hc₃₂.symm
    · exact hc₃₀
    · exact hc₃₁
    · exact hc₃₂
    · exact absurd rfl hne
  · intro x hx
    simp only [hD', mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hψ'0]; exact hc₀
    · rw [hψ'1]; exact hc₁
    · rw [hψ'2]; exact hc₂
    · rw [hψ'3]; exact hc₃

/-- HHT 4c(iv) for `n = 6` (HHT's last paragraph, where the copy of `T₄` contains the diameter pair
`f₅, f₂`; their "easy exercise" has no greedy order, so we argue differently): `ψ(e₂) = β₁`,
`ψ(e₃) = α₂`, `ψ(f₃) = α`, `ψ(f₄) = β` as in `core_case_4c_iv`; the two columns `e₄, e₅, f₅, f₀`
by `lemma2_core` with the last column avoiding `X = L(e₁) ∖ L(f₂)`; then `e₀`, `f₁` greedily and
`e₁, f₂` by an SDR. The SDR exists: if both lists were the same singleton `{c}`, then
`L(e₁) = {c₀, c₁, α, ψ(e₅), ψ(f₀), c}` and `L(f₂) = {c₀, c₁, α, c}` (no diameter conflict), so
`{ψ(e₅), ψ(f₀)} = L(e₁) ∖ L(f₂) = X`; or (diameter conflict `f₂ ~ f₅`) `L(f₂)` also contains
`ψ(f₅)`, which then lies in `{ψ(e₅), ψ(f₀)}`, against the caterpillar conflicts `f₅ ~ e₅, f₀`. -/
theorem core_case_4c_iv6 (hn6 : n = 6) (C : ZMod n → Finset (Fin 10)) (hR : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨
      (j = i + 3 ∧ n = 6 ∧ 5 ≤ (L (Sum.inr i)).card ∧ 5 ≤ (L (Sum.inr j)).card))
    (hC : ∀ i, (C i).card ≤ 2) (hLE : ∀ i, L (Sum.inl i) = univ \ (C i ∪ C (i + 1)))
    (hLP : ∀ i, 4 ≤ (L (Sum.inr i)).card) (hCP : ∀ i, Disjoint (C i) (L (Sum.inr i)))
    (β₁ α₂ : Fin 10) (hβ₁ : β₁ ∈ C 1) (hβ₄ : β₁ ∈ C 4) (hC1f2 : ∀ c ∈ C 1, c ∉ L (Sum.inr 2))
    (hβ₁e2 : β₁ ∈ L (Sum.inl 2)) (hα₂ : α₂ ∈ C 2) (hα₂e3 : α₂ ∈ L (Sum.inl 3)) (hα₂β : α₂ ≠ β₁) :
    ∃ ψ : HEdge n → Fin 10, (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y := by
  haveI : NeZero n := ⟨by omega⟩
  have hPPw : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ n = 6) :=
    fun i j h => (hPP i j h).imp_right (Or.imp_right fun h => ⟨h.1, h.2.1⟩)
  have c0 : ((0 : ℕ) : ZMod n) = 0 := Nat.cast_zero
  have c1 : ((1 : ℕ) : ZMod n) = 1 := Nat.cast_one
  have c2 : ((2 : ℕ) : ZMod n) = 2 := Nat.cast_ofNat
  have c3 : ((3 : ℕ) : ZMod n) = 3 := Nat.cast_ofNat
  have c4 : ((4 : ℕ) : ZMod n) = 4 := Nat.cast_ofNat
  have hLEcard : ∀ i, 6 ≤ (L (Sum.inl i)).card := by
    intro i
    rw [hLE, card_univ_diff, Fintype.card_fin]
    have := card_union_le (C i) (C (i + 1))
    have := hC i
    have := hC (i + 1)
    omega
  have hβ₁f2 : β₁ ∉ L (Sum.inr ((2 : ℕ) : ZMod n)) := by rw [c2]; exact hC1f2 β₁ hβ₁
  have hβ₁e4 : β₁ ∉ L (Sum.inl ((3 + 1 : ℕ) : ZMod n)) := by
    rw [show ((3 + 1 : ℕ) : ZMod n) = 4 by norm_num, hLE, mem_sdiff, mem_union]
    exact fun h => h.2 (Or.inl hβ₄)
  have hβ₁e0 : β₁ ∉ L (Sum.inl ((0 : ℕ) : ZMod n)) := by
    rw [c0, hLE, mem_sdiff, mem_union, zero_add]
    exact fun h => h.2 (Or.inr hβ₁)
  have hβ₁e1 : β₁ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    rw [c1, hLE, mem_sdiff, mem_union]
    exact fun h => h.2 (Or.inl hβ₁)
  have hα₂e1 : α₂ ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    rw [c1, hLE, mem_sdiff, mem_union, one_add_one_eq_two]
    exact fun h => h.2 (Or.inr hα₂)
  have hβ₁f1 : β₁ ∉ L (Sum.inr ((1 : ℕ) : ZMod n)) := by
    rw [c1]; exact fun h => disjoint_left.1 (hCP 1) hβ₁ h
  have hα₂f2 : α₂ ∉ L (Sum.inr ((2 : ℕ) : ZMod n)) := by
    rw [c2]; exact fun h => disjoint_left.1 (hCP 2) hα₂ h
  -- `L(f₂) ⊆ L(e₁)`
  have hL21 : L (Sum.inr ((2 : ℕ) : ZMod n)) ⊆ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    intro z hz
    rw [c1, hLE, mem_sdiff, mem_union, one_add_one_eq_two]
    refine ⟨mem_univ _, fun h => ?_⟩
    rcases h with h | h
    · exact hC1f2 z h (c2 ▸ hz)
    · exact disjoint_left.1 (hCP 2) h (c2 ▸ hz)
  -- the colours of `f₃` and `f₄`
  obtain ⟨α, hα⟩ : (((L (Sum.inr ((3 : ℕ) : ZMod n))).erase α₂).erase β₁).Nonempty := by
    rw [← card_pos]
    have := hLP ((3 : ℕ) : ZMod n)
    have := pred_card_le_card_erase (s := L (Sum.inr ((3 : ℕ) : ZMod n))) (a := α₂)
    have := pred_card_le_card_erase (s := (L (Sum.inr ((3 : ℕ) : ZMod n))).erase α₂) (a := β₁)
    omega
  rw [mem_erase, mem_erase] at hα
  obtain ⟨hαβ, hαα₂, hαL⟩ := hα
  obtain ⟨β, hβ⟩ : ((((L (Sum.inr ((4 : ℕ) : ZMod n))).erase α).erase α₂).erase β₁).Nonempty := by
    rw [← card_pos]
    have := hLP ((4 : ℕ) : ZMod n)
    have := pred_card_le_card_erase (s := L (Sum.inr ((4 : ℕ) : ZMod n))) (a := α)
    have := pred_card_le_card_erase (s := (L (Sum.inr ((4 : ℕ) : ZMod n))).erase α) (a := α₂)
    have := pred_card_le_card_erase (s := ((L (Sum.inr ((4 : ℕ) : ZMod n))).erase α).erase α₂)
      (a := β₁)
    omega
  rw [mem_erase, mem_erase, mem_erase] at hβ
  obtain ⟨hββ₁, hβα₂, hβα, hβL⟩ := hβ
  -- Stage 0: `e₂ ↦ β₁`, `e₃ ↦ α₂`, `f₃ ↦ α`, `f₄ ↦ β`
  set D₀ : Finset (HEdge n) :=
    {Sum.inl ((2 : ℕ) : ZMod n), Sum.inl ((3 : ℕ) : ZMod n), Sum.inr ((3 : ℕ) : ZMod n),
      Sum.inr ((4 : ℕ) : ZMod n)} with hD₀
  let ψ₀ : HEdge n → Fin 10 := fun y => if y = Sum.inl ((2 : ℕ) : ZMod n) then β₁
    else if y = Sum.inl ((3 : ℕ) : ZMod n) then α₂
    else if y = Sum.inr ((3 : ℕ) : ZMod n) then α else β
  have hψ₀e2 : ψ₀ (Sum.inl ((2 : ℕ) : ZMod n)) = β₁ := if_pos rfl
  have hψ₀e3 : ψ₀ (Sum.inl ((3 : ℕ) : ZMod n)) = α₂ := by
    have h2 : (Sum.inl ((3 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inl ((2 : ℕ) : ZMod n) := by
      intro h; have := inl_natCast_inj (by omega) (by omega) h; omega
    dsimp only [ψ₀]
    rw [if_neg h2, if_pos rfl]
  have hψ₀f3 : ψ₀ (Sum.inr ((3 : ℕ) : ZMod n)) = α := by
    dsimp only [ψ₀]
    rw [if_neg Sum.inr_ne_inl, if_neg Sum.inr_ne_inl, if_pos rfl]
  have hψ₀f4 : ψ₀ (Sum.inr ((4 : ℕ) : ZMod n)) = β := by
    have h3 : (Sum.inr ((4 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inr ((3 : ℕ) : ZMod n) := by
      intro h; have := inr_natCast_inj (by omega) (by omega) h; omega
    dsimp only [ψ₀]
    rw [if_neg Sum.inr_ne_inl, if_neg Sum.inr_ne_inl, if_neg h3]
  have h₀ : GoodOn L R D₀ ψ₀ := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [hD₀, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hψ₀e2, c2]; exact hβ₁e2
      · rw [hψ₀e3, c3]; exact hα₂e3
      · rw [hψ₀f3]; exact hαL
      · rw [hψ₀f4]; exact hβL
    · intro x hx y hy hxy
      have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
      simp only [hD₀, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [hψ₀e2, hψ₀e3, hψ₀f3, hψ₀f4]
      · exact absurd rfl hne
      · exact hα₂β.symm
      · exact hαβ.symm
      · exact hββ₁.symm
      · exact hα₂β
      · exact absurd rfl hne
      · exact hαα₂.symm
      · exact hβα₂.symm
      · exact hαβ
      · exact hαα₂
      · exact absurd rfl hne
      · exact hβα.symm
      · exact hββ₁
      · exact hβα₂
      · exact hβα
      · exact absurd rfl hne
  -- reduced lists of the two columns `e₄, e₅ / f₅, f₀`
  have hred_e4 : 3 ≤ (red L R D₀ ψ₀ (Sum.inl ((3 + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge' (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((3 + 1 : ℕ) : ZMod n)) (T := {α₂, α, β}) ?_
    · have h3 : ({α₂, α, β} : Finset (Fin 10)).card ≤ 3 := card_le_three
      have := hLEcard ((3 + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀e2]; exact Or.inr hβ₁e4
      · rw [hψ₀e3]; exact Or.inl (by simp)
      · rw [hψ₀f3]; exact Or.inl (by simp)
      · rw [hψ₀f4]; exact Or.inl (by simp)
  have hred_f5 : 2 ≤ (red L R D₀ ψ₀ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)) (T := {α₂, β}) ?_
    · have h2 : ({α₂, β} : Finset (Fin 10)).card ≤ 2 := card_le_two
      have := hLP ((3 + 1 + 1 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · rw [hψ₀e3]; simp
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rw [hψ₀f4]; simp
  have hred_e5 : 3 ≤ (red L R D₀ ψ₀ (Sum.inl ((3 + 2 : ℕ) : ZMod n))).card := by
    have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
      (x := Sum.inl ((3 + 2 : ℕ) : ZMod n)) (T := {α₂, β}) ?_
    · have h2 : ({α₂, β} : Finset (Fin 10)).card ≤ 2 := card_le_two
      have := hLEcard ((3 + 2 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        omega
      · rw [hψ₀e3]; simp
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
      · rw [hψ₀f4]; simp
  have hred_f0 : 4 ≤ (red L R D₀ ψ₀ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))).card := by
    have key : ∀ y ∈ D₀, R (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n)) y →
        ψ₀ y = α ∧ 5 ≤ (L (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))).card := by
      intro y hy hxy
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | ⟨h6, h5, -, h⟩
        · omega
        · omega
        · exact ⟨hψ₀f3, h5⟩
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
    by_cases h5 : 5 ≤ (L (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))).card
    · have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
        (x := Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n)) (T := {α})
        (fun y hy hxy => by rw [(key y hy hxy).1]; simp)
      rw [card_singleton] at this
      omega
    · have := card_red_ge (L := L) (R := R) (D := D₀) (ψ := ψ₀)
        (x := Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n)) (T := ∅)
        (fun y hy hxy => absurd (key y hy hxy).2 h5)
      rw [card_empty] at this
      have := hLP ((3 + 2 + 1 : ℕ) : ZMod n)
      omega
  -- Stage 1: the two columns, with the last column avoiding `X = L(e₁) ∖ L(f₂)`
  let a : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inl ((3 + p : ℕ) : ZMod n))
  let b : ℕ → Finset (Fin 10) := fun p => red L R D₀ ψ₀ (Sum.inr ((3 + p + 1 : ℕ) : ZMod n))
  set X : Finset (Fin 10) := L (Sum.inl ((1 : ℕ) : ZMod n)) \ L (Sum.inr ((2 : ℕ) : ZMod n)) with hX
  obtain ⟨φ, χ, hmem, hφφ, hφχ, hχχ, hlast⟩ := lemma2_core 2 (by norm_num) a b
    (le_trans (by norm_num) hred_e4) hred_f5 hred_e5 (fun i h3 hi => by omega)
    (fun i h2 hi => by
      obtain rfl : i = 2 := (by omega)
      exact hred_f0)
    ((le_trans (by norm_num) hred_e4).trans (card_le_card subset_union_left)) X
  obtain ⟨ψ₁, h₁, hψ₁out, -, hψ₁eq⟩ := h₀.arc_of hR hEE hEP hPPw 3 2 (by omega) a b
    (fun p _ _ => subset_refl _) (fun p _ _ => subset_refl _) φ χ hmem hφφ hφχ hχχ
    (fun _ p _ hp => by omega)
  have hψ₁e5 : ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)) = φ 2 := (hψ₁eq 2 (by norm_num) le_rfl).1
  have hψ₁f0 : ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n)) = χ 2 := (hψ₁eq 2 (by norm_num) le_rfl).2
  have hψ₁f5 : ψ₁ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)) = χ 1 := (hψ₁eq 1 le_rfl (by norm_num)).2
  have notarc_inr : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → Sum.inr ((k : ℕ) : ZMod n) ∉ arcSet n 3 2 := by
    intro k hk1 hk3 h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · exact Sum.inr_ne_inl h
    · rw [Sum.inr.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
  have notarc_inl : ∀ k : ℕ, k ≤ 3 → Sum.inl ((k : ℕ) : ZMod n) ∉ arcSet n 3 2 := by
    intro k hk h
    rcases mem_arcSet.1 h with ⟨p, h1p, hp, h⟩ | ⟨p, h1p, hp, h⟩
    · rw [Sum.inl.injEq] at h
      rcases zmod_nat_eq2 (by omega) (by omega) h with h | h | h <;> omega
    · exact Sum.inl_ne_inr h
  have hD₀col₁ : ∀ y ∈ D₀, ψ₁ y = ψ₀ y := by
    intro y hy
    simp only [hD₀, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hψ₁out _ (notarc_inl 2 (by norm_num))
    · exact hψ₁out _ (notarc_inl 3 le_rfl)
    · exact hψ₁out _ (notarc_inr 3 (by norm_num) (by norm_num))
    · exact hψ₁out _ (notarc_inr 4 (by norm_num) le_rfl)
  set D₁ := D₀ ∪ arcSet n 3 2 with hD₁
  -- the arc edges, by position
  have harc_cases : ∀ y ∈ arcSet n 3 2, y = Sum.inl ((3 + 1 : ℕ) : ZMod n) ∨
      y = Sum.inl ((3 + 2 : ℕ) : ZMod n) ∨ y = Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n) ∨
      y = Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n) := by
    intro y hy
    rcases mem_arcSet.1 hy with ⟨p, h1p, hp, rfl⟩ | ⟨p, h1p, hp, rfl⟩
    · rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  -- Stage 2: `e₀` (its coloured neighbours: `e₂`, wasted, and the four arc edges)
  have hE0 : 2 ≤ (red L R D₁ ψ₁ (Sum.inl ((0 : ℕ) : ZMod n))).card := by
    have key := card_red_ge' (L := L) (R := R) (D := D₁) (ψ := ψ₁) (x := Sum.inl ((0 : ℕ) : ZMod n))
      (T := {ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)),
        ψ₁ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))}) ?_
    · have h4 : ({ψ₁ (Sum.inl ((3 + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} :
            Finset (Fin 10)).card ≤ 4 := card_le_four
      have := hLEcard ((0 : ℕ) : ZMod n)
      omega
    · intro y hy hxy
      rcases mem_union.1 hy with hy | hy
      · rw [hD₀col₁ y hy]
        simp only [hD₀, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · rw [hψ₀e2]; exact Or.inr hβ₁e0
        · exfalso
          obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
          omega
        · exfalso
          obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
          omega
        · exfalso
          obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
          omega
      · rcases harc_cases y hy with rfl | rfl | rfl | rfl <;> exact Or.inl (by simp)
  obtain ⟨c₀, hc₀⟩ := card_pos.1 (by omega : 0 < (red L R D₁ ψ₁ (Sum.inl ((0 : ℕ) : ZMod n))).card)
  obtain ⟨ψ₂, h₂, hψ₂x, hψ₂o⟩ := h₁.single' hR hirr hc₀
  set D₂ : Finset (HEdge n) := insert (Sum.inl ((0 : ℕ) : ZMod n)) D₁ with hD₂
  have hψ₂D₁ : ∀ y ∈ D₁, ψ₂ y = ψ₁ y := by
    intro y hy
    refine hψ₂o y fun h => ?_
    subst h
    rcases mem_union.1 hy with hy | hy
    · simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with h | h | h | h
      · have := inl_natCast_inj (by omega) (by omega) h; omega
      · have := inl_natCast_inj (by omega) (by omega) h; omega
      · exact Sum.inl_ne_inr h
      · exact Sum.inl_ne_inr h
    · exact notarc_inl 0 (by norm_num) hy
  -- Stage 3: `f₁` (neighbours `e₀`, `e₅`, `f₀`, and `f₄` only with `|L(f₁)| ≥ 5`)
  have hF1_T : ∀ y ∈ D₂, R (Sum.inr ((1 : ℕ) : ZMod n)) y →
      ψ₂ y ∉ L (Sum.inr ((1 : ℕ) : ZMod n)) ∨
      ψ₂ y ∈ ({c₀, ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} :
        Finset (Fin 10)) ∨
      (5 ≤ (L (Sum.inr ((1 : ℕ) : ZMod n))).card ∧ ψ₂ y = β) := by
    intro y hy hxy
    rcases mem_insert.1 hy with rfl | hy
    · rw [hψ₂x]; exact Or.inr (Or.inl (by simp))
    rw [hψ₂D₁ y hy]
    rcases mem_union.1 hy with hy | hy
    · rw [hD₀col₁ y hy]
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀e2]; exact Or.inl hβ₁f1
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | ⟨h6, h5, -, h⟩
        · omega
        · omega
        · rw [hψ₀f4]; exact Or.inr (Or.inr ⟨h5, rfl⟩)
    · rcases harc_cases y hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · exact Or.inr (Or.inl (by simp))
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
      · exact Or.inr (Or.inl (by simp))
  have hF1 : 1 ≤ (red L R D₂ ψ₂ (Sum.inr ((1 : ℕ) : ZMod n))).card := by
    have h3 : ({c₀, ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} :
        Finset (Fin 10)).card ≤ 3 := card_le_three
    by_cases h5 : 5 ≤ (L (Sum.inr ((1 : ℕ) : ZMod n))).card
    · have key := card_red_ge' (L := L) (R := R) (D := D₂) (ψ := ψ₂) (x := Sum.inr ((1 : ℕ) : ZMod n))
        (T := insert β {c₀, ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))}) ?_
      · have h4 := card_insert_le β ({c₀, ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} : Finset (Fin 10))
        omega
      · intro y hy hxy
        rcases hF1_T y hy hxy with h | h | ⟨-, h⟩
        · exact Or.inr h
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inl (h ▸ mem_insert_self _ _)
    · have key := card_red_ge' (L := L) (R := R) (D := D₂) (ψ := ψ₂) (x := Sum.inr ((1 : ℕ) : ZMod n))
        (T := {c₀, ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))}) ?_
      · have := hLP ((1 : ℕ) : ZMod n)
        omega
      · intro y hy hxy
        rcases hF1_T y hy hxy with h | h | ⟨h5', -⟩
        · exact Or.inr h
        · exact Or.inl h
        · exact absurd h5' h5
  obtain ⟨c₁, hc₁⟩ := card_pos.1 hF1
  obtain ⟨ψ₃, h₃, hψ₃x, hψ₃o⟩ := h₂.single' hR hirr hc₁
  set D₃ : Finset (HEdge n) := insert (Sum.inr ((1 : ℕ) : ZMod n)) D₂ with hD₃
  have hψ₃D₂ : ∀ y ∈ D₂, ψ₃ y = ψ₂ y := by
    intro y hy
    refine hψ₃o y fun h => ?_
    subst h
    rcases mem_insert.1 hy with h | hy
    · exact Sum.inr_ne_inl h
    rcases mem_union.1 hy with hy | hy
    · simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with h | h | h | h
      · exact Sum.inr_ne_inl h
      · exact Sum.inr_ne_inl h
      · have := inr_natCast_inj (by omega) (by omega) h; omega
      · have := inr_natCast_inj (by omega) (by omega) h; omega
    · exact notarc_inr 1 le_rfl (by norm_num) hy
  have hψ₃D₁ : ∀ y ∈ D₁, ψ₃ y = ψ₁ y := fun y hy =>
    (hψ₃D₂ y (mem_insert_of_mem hy)).trans (hψ₂D₁ y hy)
  have hψ₃e0 : ψ₃ (Sum.inl ((0 : ℕ) : ZMod n)) = c₀ := (hψ₃D₂ _ (mem_insert_self _ _)).trans hψ₂x
  -- the lists of `e₁` and `f₂` after `D₃`
  set TA : Finset (Fin 10) := {c₀, c₁, α, ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)),
    ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} with hTA
  have hE1_T : ∀ y ∈ D₃, R (Sum.inl ((1 : ℕ) : ZMod n)) y →
      ψ₃ y ∈ TA ∨ ψ₃ y ∉ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
    intro y hy hxy
    rcases mem_insert.1 hy with rfl | hy
    · rw [hψ₃x]; exact Or.inl (by simp [hTA])
    rw [hψ₃D₂ y hy]
    rcases mem_insert.1 hy with rfl | hy
    · rw [hψ₂x]; exact Or.inl (by simp [hTA])
    rw [hψ₂D₁ y hy]
    rcases mem_union.1 hy with hy | hy
    · rw [hD₀col₁ y hy]
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀e2]; exact Or.inr hβ₁e1
      · rw [hψ₀e3]; exact Or.inr hα₂e1
      · rw [hψ₀f3]; exact Or.inl (by simp [hTA])
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
    · rcases harc_cases y hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd1, hd2, hd⟩ := conf_EE_nat hEE (by omega) (by omega) hxy
        omega
      · exact Or.inl (by simp [hTA])
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) hxy
        omega
      · exact Or.inl (by simp [hTA])
  have hTAcard : TA.card ≤ 5 := card_le_five
  have hAsub : L (Sum.inl ((1 : ℕ) : ZMod n)) \ TA ⊆ red L R D₃ ψ₃ (Sum.inl ((1 : ℕ) : ZMod n)) :=
    sdiff_subset_red hE1_T
  have hA1 : 1 ≤ (red L R D₃ ψ₃ (Sum.inl ((1 : ℕ) : ZMod n))).card := by
    have := card_red_ge' (L := L) (R := R) (D := D₃) (ψ := ψ₃) (x := Sum.inl ((1 : ℕ) : ZMod n))
      (T := TA) hE1_T
    have := hLEcard ((1 : ℕ) : ZMod n)
    omega
  -- `f₂`: neighbours `e₀, f₁, f₃` (wasted: `e₂, e₃`) and, with a diameter conflict, `f₅`
  have hF2_T0 : ∀ y ∈ D₃, R (Sum.inr ((2 : ℕ) : ZMod n)) y →
      ψ₃ y ∈ ({c₀, c₁, α} : Finset (Fin 10)) ∨ ψ₃ y ∉ L (Sum.inr ((2 : ℕ) : ZMod n)) ∨
      (R (Sum.inr ((2 : ℕ) : ZMod n)) (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)) ∧
        ψ₃ y = ψ₁ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n))) := by
    intro y hy hxy
    rcases mem_insert.1 hy with rfl | hy
    · rw [hψ₃x]; exact Or.inl (by simp)
    rw [hψ₃D₂ y hy]
    rcases mem_insert.1 hy with rfl | hy
    · rw [hψ₂x]; exact Or.inl (by simp)
    rw [hψ₂D₁ y hy]
    rcases mem_union.1 hy with hy | hy
    · rw [hD₀col₁ y hy]
      simp only [hD₀, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [hψ₀e2]; exact Or.inr (Or.inl hβ₁f2)
      · rw [hψ₀e3]; exact Or.inr (Or.inl hα₂f2)
      · rw [hψ₀f3]; exact Or.inl (by simp)
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
    · rcases harc_cases y hy with rfl | rfl | rfl | rfl
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · exfalso
        obtain ⟨d, hd, hd'⟩ := conf_EP_nat hEP (by omega) (by omega) (hR _ _ hxy)
        omega
      · exact Or.inr (Or.inr ⟨hxy, rfl⟩)
      · exfalso; rcases conf_PP_nat hPP (by omega) (by omega) hxy with h | h | h <;> omega
  have h3c : ({c₀, c₁, α} : Finset (Fin 10)).card ≤ 3 := card_le_three
  have h6 := hLEcard ((1 : ℕ) : ZMod n)
  -- the SDR for `e₁, f₂`
  have hsdr : ∃ x ∈ red L R D₃ ψ₃ (Sum.inl ((1 : ℕ) : ZMod n)),
      ∃ y ∈ red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n)), x ≠ y := by
    -- common part: if both lists are the same singleton `{c}` then `L(e₁) = insert c TA`
    have hcommon : ∀ c, red L R D₃ ψ₃ (Sum.inl ((1 : ℕ) : ZMod n)) = {c} →
        L (Sum.inl ((1 : ℕ) : ZMod n)) = insert c TA := by
      intro c hc
      have hLA : L (Sum.inl ((1 : ℕ) : ZMod n)) ⊆ insert c TA := by
        intro z hz
        by_cases hzT : z ∈ TA
        · exact mem_insert_of_mem hzT
        · have := hAsub (mem_sdiff.2 ⟨hz, hzT⟩)
          rw [hc, mem_singleton] at this
          exact this ▸ mem_insert_self _ _
      have := card_insert_le c TA
      exact eq_of_subset_of_card_le hLA (by omega)
    by_cases hd : R (Sum.inr ((2 : ℕ) : ZMod n)) (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n))
    · -- diameter conflict `f₂ ~ f₅`: `|L(f₂)| ≥ 5`
      have h5 : 5 ≤ (L (Sum.inr ((2 : ℕ) : ZMod n))).card := by
        rcases conf_PP_nat hPP (by omega) (by omega) hd with h | h | ⟨h6, h5, -, h⟩
        · omega
        · omega
        · exact h5
      set TB : Finset (Fin 10) := insert (ψ₁ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n))) {c₀, c₁, α}
        with hTB
      have hF2_T : ∀ y ∈ D₃, R (Sum.inr ((2 : ℕ) : ZMod n)) y →
          ψ₃ y ∈ TB ∨ ψ₃ y ∉ L (Sum.inr ((2 : ℕ) : ZMod n)) := by
        intro y hy hxy
        rcases hF2_T0 y hy hxy with h | h | ⟨-, h⟩
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inr h
        · exact Or.inl (h ▸ mem_insert_self _ _)
      have hTBcard : TB.card ≤ 4 := (card_insert_le _ _).trans (by omega)
      have hBsub := sdiff_subset_red (L := L) (R := R) (D := D₃) (ψ := ψ₃)
        (x := Sum.inr ((2 : ℕ) : ZMod n)) hF2_T
      have hB1 : 1 ≤ (red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n))).card := by
        have := card_red_ge' (L := L) (R := R) (D := D₃) (ψ := ψ₃) (x := Sum.inr ((2 : ℕ) : ZMod n))
          (T := TB) hF2_T
        omega
      refine sdr2 (card_pos.1 hA1) (card_pos.1 hB1) ?_
      by_contra hlt
      push_neg at hlt
      have hAu := card_le_card (subset_union_left (s₁ := red L R D₃ ψ₃ (Sum.inl ((1 : ℕ) : ZMod n)))
        (s₂ := red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n))))
      have hBu := card_le_card (subset_union_right (s₁ := red L R D₃ ψ₃ (Sum.inl ((1 : ℕ) : ZMod n)))
        (s₂ := red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n))))
      obtain ⟨c, hc⟩ := card_eq_one.1 (by omega : (red L R D₃ ψ₃ (Sum.inl ((1 : ℕ) : ZMod n))).card = 1)
      have hcB : red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n)) = {c} := by
        have h1 : red L R D₃ ψ₃ (Sum.inl ((1 : ℕ) : ZMod n)) ∪
            red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n)) = {c} :=
          (eq_of_subset_of_card_le (hc ▸ subset_union_left) (by rw [card_singleton]; omega)).symm
        exact eq_of_subset_of_card_le (h1 ▸ subset_union_right) (by rw [card_singleton]; omega)
      have hLAeq := hcommon c hc
      have hLB : L (Sum.inr ((2 : ℕ) : ZMod n)) ⊆ insert c TB := by
        intro z hz
        by_cases hzT : z ∈ TB
        · exact mem_insert_of_mem hzT
        · have := hBsub (mem_sdiff.2 ⟨hz, hzT⟩)
          rw [hcB, mem_singleton] at this
          exact this ▸ mem_insert_self _ _
      -- `ψ₁(f₅) ∈ L(f₂) ⊆ L(e₁)`, and it is none of `c, c₀, c₁, α`
      have hf5ne : ∀ u ∈ ({c, c₀, c₁, α} : Finset (Fin 10)),
          ψ₁ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)) ≠ u := by
        intro u hu heq
        have hsub : L (Sum.inr ((2 : ℕ) : ZMod n)) ⊆ {c, c₀, c₁, α} := by
          intro z hz
          have := hLB hz
          simp only [hTB, mem_insert, mem_singleton] at this ⊢
          rcases this with h | h | h | h | h
          · exact Or.inl h
          · rw [h, heq]; simpa using hu
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        have := card_le_card hsub
        have : ({c, c₀, c₁, α} : Finset (Fin 10)).card ≤ 4 := card_le_four
        omega
      have hf5B : ψ₁ (Sum.inr ((3 + 1 + 1 : ℕ) : ZMod n)) ∈ L (Sum.inr ((2 : ℕ) : ZMod n)) := by
        by_contra hnot
        have hsub : L (Sum.inr ((2 : ℕ) : ZMod n)) ⊆ {c, c₀, c₁, α} := by
          intro z hz
          have := hLB hz
          simp only [hTB, mem_insert, mem_singleton] at this ⊢
          rcases this with h | h | h | h | h
          · exact Or.inl h
          · exact absurd (h ▸ hz) hnot
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        have := card_le_card hsub
        have : ({c, c₀, c₁, α} : Finset (Fin 10)).card ≤ 4 := card_le_four
        omega
      have hf5A := hL21 hf5B
      rw [hLAeq] at hf5A
      simp only [hTA, mem_insert, mem_singleton] at hf5A
      rcases hf5A with h | h | h | h | h | h
      · exact hf5ne c (by simp) h
      · exact hf5ne c₀ (by simp) h
      · exact hf5ne c₁ (by simp) h
      · exact hf5ne α (by simp) h
      · rw [hψ₁f5, hψ₁e5] at h
        exact hφχ 2 1 (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) h.symm
      · rw [hψ₁f5, hψ₁f0] at h
        exact hχχ 1 le_rfl (by norm_num) h
    · -- no diameter conflict: `L(f₂) = {c, c₀, c₁, α}` and `L(e₁) ∖ L(f₂) = {ψ₁(e₅), ψ₁(f₀)} = X`
      set TB : Finset (Fin 10) := {c₀, c₁, α} with hTB
      have hF2_T : ∀ y ∈ D₃, R (Sum.inr ((2 : ℕ) : ZMod n)) y →
          ψ₃ y ∈ TB ∨ ψ₃ y ∉ L (Sum.inr ((2 : ℕ) : ZMod n)) := by
        intro y hy hxy
        rcases hF2_T0 y hy hxy with h | h | ⟨hd', -⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd hd' hd
      have hBsub := sdiff_subset_red (L := L) (R := R) (D := D₃) (ψ := ψ₃)
        (x := Sum.inr ((2 : ℕ) : ZMod n)) hF2_T
      have hB1 : 1 ≤ (red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n))).card := by
        have := card_red_ge' (L := L) (R := R) (D := D₃) (ψ := ψ₃) (x := Sum.inr ((2 : ℕ) : ZMod n))
          (T := TB) hF2_T
        have := hLP ((2 : ℕ) : ZMod n)
        omega
      refine sdr2 (card_pos.1 hA1) (card_pos.1 hB1) ?_
      by_contra hlt
      push_neg at hlt
      have hAu := card_le_card (subset_union_left (s₁ := red L R D₃ ψ₃ (Sum.inl ((1 : ℕ) : ZMod n)))
        (s₂ := red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n))))
      have hBu := card_le_card (subset_union_right (s₁ := red L R D₃ ψ₃ (Sum.inl ((1 : ℕ) : ZMod n)))
        (s₂ := red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n))))
      obtain ⟨c, hc⟩ := card_eq_one.1 (by omega : (red L R D₃ ψ₃ (Sum.inl ((1 : ℕ) : ZMod n))).card = 1)
      have hcB : red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n)) = {c} := by
        have h1 : red L R D₃ ψ₃ (Sum.inl ((1 : ℕ) : ZMod n)) ∪
            red L R D₃ ψ₃ (Sum.inr ((2 : ℕ) : ZMod n)) = {c} :=
          (eq_of_subset_of_card_le (hc ▸ subset_union_left) (by rw [card_singleton]; omega)).symm
        exact eq_of_subset_of_card_le (h1 ▸ subset_union_right) (by rw [card_singleton]; omega)
      have hLAeq := hcommon c hc
      have hLB : L (Sum.inr ((2 : ℕ) : ZMod n)) ⊆ insert c TB := by
        intro z hz
        by_cases hzT : z ∈ TB
        · exact mem_insert_of_mem hzT
        · have := hBsub (mem_sdiff.2 ⟨hz, hzT⟩)
          rw [hcB, mem_singleton] at this
          exact this ▸ mem_insert_self _ _
      have hLBeq : L (Sum.inr ((2 : ℕ) : ZMod n)) = insert c TB := by
        have := card_insert_le c TB
        have := hLP ((2 : ℕ) : ZMod n)
        exact eq_of_subset_of_card_le hLB (by omega)
      -- `ψ₁(e₅), ψ₁(f₀) ∈ L(e₁)`, and neither is in `L(f₂) = {c, c₀, c₁, α}`
      have hP_A : ∀ v ∈ ({ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} : Finset (Fin 10)),
          v ∈ L (Sum.inl ((1 : ℕ) : ZMod n)) := by
        intro v hv
        rw [hLAeq]
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact mem_insert_of_mem (by simp [hTA])
        · exact mem_insert_of_mem (by simp [hTA])
      have hP_B : ∀ v ∈ ({ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)),
          ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} : Finset (Fin 10)),
          v ∉ L (Sum.inr ((2 : ℕ) : ZMod n)) := by
        intro v hv hvB
        rw [hLBeq] at hvB
        simp only [hTB, mem_insert, mem_singleton] at hvB
        have hv' := hv
        simp only [mem_insert, mem_singleton] at hv'
        have hsub : L (Sum.inl ((1 : ℕ) : ZMod n)) ⊆ ({c, c₀, c₁, α} : Finset (Fin 10)) ∪
            (({ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} :
              Finset (Fin 10)).erase v) := by
          intro z hz
          rw [hLAeq] at hz
          simp only [hTA, mem_insert, mem_singleton] at hz
          rw [mem_union, mem_erase, mem_insert, mem_insert, mem_insert, mem_singleton, mem_insert,
            mem_singleton]
          by_cases hzv : z = v
          · subst hzv; exact Or.inl hvB
          · rcases hz with h | h | h | h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
            · exact Or.inr ⟨hzv, Or.inl h⟩
            · exact Or.inr ⟨hzv, Or.inr h⟩
        have h1 := card_le_card hsub
        have h2 := card_union_le ({c, c₀, c₁, α} : Finset (Fin 10))
          (({ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} :
            Finset (Fin 10)).erase v)
        have h3 : ({c, c₀, c₁, α} : Finset (Fin 10)).card ≤ 4 := card_le_four
        have h4 := card_erase_of_mem hv
        have h5 : ({ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} :
          Finset (Fin 10)).card ≤ 2 := card_le_two
        omega
      -- hence `X = L(e₁) ∖ L(f₂) = {ψ₁(e₅), ψ₁(f₀)} = {φ 2, χ 2}`, against `hlast`
      have hXeq : X = {ψ₁ (Sum.inl ((3 + 2 : ℕ) : ZMod n)), ψ₁ (Sum.inr ((3 + 2 + 1 : ℕ) : ZMod n))} := by
        refine Subset.antisymm ?_ ?_
        · intro z hz
          rw [hX, mem_sdiff] at hz
          obtain ⟨hzA, hzB⟩ := hz
          rw [hLAeq] at hzA
          rw [hLBeq] at hzB
          simp only [hTA, hTB, mem_insert, mem_singleton, not_or] at hzA hzB ⊢
          obtain ⟨h1, h2, h3, h4⟩ := hzB
          rcases hzA with h | h | h | h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact absurd h h3
          · exact absurd h h4
          · exact Or.inl h
          · exact Or.inr h
        · intro z hz
          rw [hX, mem_sdiff]
          exact ⟨hP_A z hz, hP_B z hz⟩
      apply hlast
      rw [hXeq, hψ₁e5, hψ₁f0]
  obtain ⟨x, hx, y, hy, hxy⟩ := hsdr
  -- Stage 4: `e₁, f₂`
  have hne12 : (Sum.inr ((2 : ℕ) : ZMod n) : HEdge n) ≠ Sum.inl ((1 : ℕ) : ZMod n) :=
    Sum.inr_ne_inl
  have h₄ := h₃.extend hR (D' := {Sum.inl ((1 : ℕ) : ZMod n), Sum.inr ((2 : ℕ) : ZMod n)})
    (ψ' := fun z => if z = Sum.inl ((1 : ℕ) : ZMod n) then x else y) ?_ ?_
  · have huniv : D₃ ∪ {Sum.inl ((1 : ℕ) : ZMod n), Sum.inr ((2 : ℕ) : ZMod n)} = univ := by
      refine eq_univ_of_forall fun z => ?_
      have hD₀D : D₀ ⊆ D₃ := fun y hy =>
        mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hy))
      have harc : arcSet n 3 2 ⊆ D₃ := fun y hy =>
        mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hy))
      rcases z with i | i
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
          ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
        · exact mem_union_right _ (mem_insert_self _ _)
        · exact mem_union_left _ (hD₀D (by simp [hD₀]))
        · exact mem_union_left _ (hD₀D (by simp [hD₀]))
        · exact mem_union_left _ (harc (inl_mem_arcSet (n := n) (s := 3) (m := 2) (p := 1)
            le_rfl (by norm_num)))
        · exact mem_union_left _ (harc (inl_mem_arcSet (n := n) (s := 3) (m := 2) (p := 2)
            (by norm_num) le_rfl))
      · obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ i = ((k : ℕ) : ZMod n) :=
          ⟨i.val, ZMod.val_lt i, (ZMod.natCast_zmod_val i).symm⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · have := inr_mem_arcSet (n := n) (s := 3) (m := 2) (p := 2) (by norm_num) le_rfl
          have e : ((3 + 2 + 1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
            rw [show (3 + 2 + 1 : ℕ) = n by omega, ZMod.natCast_self, Nat.cast_zero]
          rw [e] at this
          exact mem_union_left _ (harc this)
        · exact mem_union_left _ (mem_insert_self _ _)
        · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
        · exact mem_union_left _ (hD₀D (by simp [hD₀]))
        · exact mem_union_left _ (hD₀D (by simp [hD₀]))
        · exact mem_union_left _ (harc (inr_mem_arcSet (n := n) (s := 3) (m := 2) (p := 1)
            le_rfl (by norm_num)))
    rw [huniv] at h₄
    exact ⟨_, h₄.univ_elim⟩
  · intro z hz w hw hzw
    simp only [mem_insert, mem_singleton] at hz hw
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd hzw (hirr _)
    · simp only [if_pos rfl, if_neg hne12]; exact hxy
    · simp only [if_pos rfl, if_neg hne12]; exact hxy.symm
    · exact absurd hzw (hirr _)
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp only [if_pos rfl]; exact hx
    · simp only [if_neg hne12]; exact hy

/-- HHT Subcase 4c (p. 158), `t = 0`, in our indexing (HHT's `eᵢ` is our `eᵢ₋₁`): `C₁ ∩ C₂ = ∅`,
and `|C₁ ∪ C₂|, |C₂ ∪ C₃|, |C₃ ∪ C₄| ≥ 3` (the other cases are `core_case_A`, `core_case_B`,
`core_case_4b`). Dispatch: `α₂ ∈ C₂ ∖ C₃` exists (`|C₂ ∪ C₃| ≥ 3`). For `|C₁| = 2`, HHT's
sub-subcases (i) `C₁ ∩ L(f₂) ≠ ∅`, (ii) `C₁ ∩ L(f₃) ≠ ∅`
(by a different route, `core_case_4c_ii`),
(v) `C₁ ⊄ C₄`, (iv) `C₁ ⊆ C₄` (`n ≥ 7`: `core_case_4c_iv`; `n = 6`: `core_case_4c_iv6`);
HHT's (iii) `C₂ = C₃` is `core_case_B`. For `|C₁| = 1` (not in HHT, who take `|Cᵢ| = 2`): (i) again,
`core_case_4c_V3` (`α₂ ∈ L(f₃)`), or `core_case_4c_v` with `β₁ := α₂` (`α₂ ∉ L(f₃)`). -/
theorem core_case_4c (hn : 6 ≤ n) (C : ZMod n → Finset (Fin 10)) (hR : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨
      (j = i + 3 ∧ n = 6 ∧ 5 ≤ (L (Sum.inr i)).card ∧ 5 ≤ (L (Sum.inr j)).card))
    (hC : ∀ i, (C i).card ≤ 2) (hLE : ∀ i, L (Sum.inl i) = univ \ (C i ∪ C (i + 1)))
    (hLP : ∀ i, 4 ≤ (L (Sum.inr i)).card) (hCP : ∀ i, Disjoint (C i) (L (Sum.inr i)))
    (h13 : Disjoint (C 1) (C 3)) (h24 : Disjoint (C 2) (C 4))
    (hγ₁ : ∃ γ, γ ∈ L (Sum.inr 1) ∧ γ ∈ L (Sum.inr 3))
    (hγ₂ : ∃ γ, γ ∈ L (Sum.inr 2) ∧ γ ∈ L (Sum.inr 4))
    (h12 : Disjoint (C 1) (C 2)) (hA : 3 ≤ (C 1 ∪ C 2).card) (hB2 : 3 ≤ (C 2 ∪ C 3).card)
    (hB3 : 3 ≤ (C 3 ∪ C 4).card) :
    ∃ ψ : HEdge n → Fin 10, (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y := by
  have e12 : (1 : ZMod n) + 1 = 2 := one_add_one_eq_two
  have e23 : (2 : ZMod n) + 1 = 3 := by norm_num
  have e34 : (3 : ZMod n) + 1 = 4 := by norm_num
  obtain ⟨γ₁, hγ₁₁, hγ₁₃⟩ := hγ₁
  obtain ⟨γ₂, hγ₂₂, hγ₂₄⟩ := hγ₂
  -- `α₂ ∈ C₂ ∖ C₃`
  obtain ⟨α₂, hα₂, hα₂3⟩ : ∃ α₂ ∈ C 2, α₂ ∉ C 3 := by
    by_contra h
    push_neg at h
    have hsub : C 2 ∪ C 3 ⊆ C 3 := union_subset h subset_rfl
    have := card_le_card hsub
    have := hC 3
    omega
  have hα₂4 : α₂ ∉ C 4 := fun h => disjoint_left.1 h24 hα₂ h
  have hα₂1 : α₂ ∉ C 1 := fun h => disjoint_left.1 h12 h hα₂
  have hα₂e3 : α₂ ∈ L (Sum.inl 3) := by
    rw [hLE, mem_sdiff, mem_union, e34]
    exact ⟨mem_univ _, fun h => h.elim hα₂3 hα₂4⟩
  have hα₂e1 : α₂ ∉ L (Sum.inl 1) := by
    rw [hLE, mem_sdiff, mem_union, e12]; exact fun h => h.2 (Or.inr hα₂)
  have hα₂f2 : α₂ ∉ L (Sum.inr 2) := fun h => disjoint_left.1 (hCP 2) hα₂ h
  -- colours of `C₁` are in `L(e₂)`, not in `L(e₁)`, `L(f₁)`
  have hC1e2 : ∀ c ∈ C 1, c ∈ L (Sum.inl 2) := by
    intro c hc
    rw [hLE, mem_sdiff, mem_union, e23]
    exact ⟨mem_univ _, fun h => h.elim (fun h => disjoint_left.1 h12 hc h)
      (fun h => disjoint_left.1 h13 hc h)⟩
  have hC1e1 : ∀ c ∈ C 1, c ∉ L (Sum.inl 1) := by
    intro c hc
    rw [hLE, mem_sdiff, mem_union]; exact fun h => h.2 (Or.inl hc)
  have hC1f1 : ∀ c ∈ C 1, c ∉ L (Sum.inr 1) := fun c hc h => disjoint_left.1 (hCP 1) hc h
  have hC1γ₁ : ∀ c ∈ C 1, γ₁ ≠ c := fun c hc h => hC1f1 c hc (h ▸ hγ₁₁)
  by_cases hC1 : (C 1).card ≤ 1
  · -- `|C₁| = 1`
    obtain ⟨α₁, hα₁⟩ : (C 1).Nonempty := by
      rw [← card_pos]
      have := card_union_le (C 1) (C 2)
      have := hC 2
      omega
    have hα₁e2 := hC1e2 α₁ hα₁
    have hαα : α₁ ≠ α₂ := fun h => hα₂1 (h ▸ hα₁)
    by_cases hα₁f2 : α₁ ∈ L (Sum.inr 2)
    · -- (i) with any `β₁ ∈ L(e₂) ∖ {α₁, γ₁}`
      obtain ⟨β₁, hβ₁⟩ : (((L (Sum.inl 2)).erase α₁).erase γ₁).Nonempty := by
        rw [← card_pos]
        have h6 : 6 ≤ (L (Sum.inl 2)).card := by
          rw [hLE, card_univ_diff, Fintype.card_fin]
          have := card_union_le (C 2) (C (2 + 1))
          have := hC 2
          have := hC (2 + 1)
          omega
        have := pred_card_le_card_erase (s := L (Sum.inl 2)) (a := α₁)
        have := pred_card_le_card_erase (s := (L (Sum.inl 2)).erase α₁) (a := γ₁)
        omega
      rw [mem_erase, mem_erase] at hβ₁
      obtain ⟨hβγ, hβα, hβ₁L⟩ := hβ₁
      exact core_case_4c_i hn C hR hirr hEE hEP hPP hC hLE hLP α₁ β₁ γ₁ hα₁ hα₁f2 hβ₁L hβα.symm
        hγ₁₁ hγ₁₃ hβγ.symm (hC1γ₁ α₁ hα₁) (Or.inr hC1)
    · by_cases hα₂f3 : α₂ ∈ L (Sum.inr 3)
      · exact core_case_4c_V3 hn C hR hirr hEE hEP hPP hC hLE hLP hCP α₁ α₂ hα₁ hC1 hα₁f2 hα₁e2
          hα₂ hα₂f3 hαα
      · have h7 : 7 ≤ (L (Sum.inl 1)).card := by
          rw [hLE, card_univ_diff, Fintype.card_fin, e12]
          have := card_union_le (C 1) (C 2)
          have := hC 2
          omega
        exact core_case_4c_v hn C hR hirr hEE hEP hPP hC hLE hLP hCP α₁ α₂ γ₂ hα₁ hα₂e1 hαα
          hα₁f2 hα₂f2 hα₂f3 hα₁e2 hα₂e3 hγ₂₂ hγ₂₄ (Or.inr h7)
  · -- `|C₁| = 2`
    push_neg at hC1
    have hcard : (C 1).card = 2 := le_antisymm (hC 1) hC1
    obtain ⟨x, y, hxy, hC1xy⟩ := card_eq_two.1 hcard
    have hother : ∀ c ∈ C 1, ∃ d ∈ C 1, d ≠ c := by
      intro c hc
      rw [hC1xy, mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact ⟨y, by rw [hC1xy]; simp, hxy.symm⟩
      · exact ⟨x, by rw [hC1xy]; simp, hxy⟩
    have hC1α₂ : ∀ c ∈ C 1, α₂ ≠ c := fun c hc h => hα₂1 (h ▸ hc)
    by_cases h2 : (C 1 ∩ L (Sum.inr 2)).Nonempty
    · -- (i)
      obtain ⟨α₁, hα₁⟩ := h2
      rw [mem_inter] at hα₁
      obtain ⟨β₁, hβ₁, hβα⟩ := hother α₁ hα₁.1
      exact core_case_4c_i hn C hR hirr hEE hEP hPP hC hLE hLP α₁ β₁ γ₁ hα₁.1 hα₁.2
        (hC1e2 β₁ hβ₁) hβα.symm hγ₁₁ hγ₁₃ (hC1γ₁ β₁ hβ₁) (hC1γ₁ α₁ hα₁.1) (Or.inl hβ₁)
    · have hC1f2 : ∀ c ∈ C 1, c ∉ L (Sum.inr 2) := by
        intro c hc hcL
        exact h2 ⟨c, mem_inter.2 ⟨hc, hcL⟩⟩
      by_cases h3 : (C 1 ∩ L (Sum.inr 3)).Nonempty
      · -- (ii), by a different route
        obtain ⟨α₁, hα₁⟩ := h3
        rw [mem_inter] at hα₁
        obtain ⟨β₁, hβ₁, hβα⟩ := hother α₁ hα₁.1
        exact core_case_4c_ii hn C hR hirr hEE hEP hPP hC hLE hLP hCP α₁ β₁ α₂ hα₁.1 hβ₁ hβα.symm
          hα₁.2 (hC1f2 α₁ hα₁.1) (hC1f2 β₁ hβ₁) (hC1e2 β₁ hβ₁) hα₂ hα₂e3 (hC1α₂ α₁ hα₁.1)
          (hC1α₂ β₁ hβ₁)
      · have hC1f3 : ∀ c ∈ C 1, c ∉ L (Sum.inr 3) := by
          intro c hc hcL
          exact h3 ⟨c, mem_inter.2 ⟨hc, hcL⟩⟩
        by_cases h4 : (C 1 \ C 4).Nonempty
        · -- (v)
          obtain ⟨β₁, hβ₁⟩ := h4
          rw [mem_sdiff] at hβ₁
          obtain ⟨α₁, hα₁, hαβ⟩ := hother β₁ hβ₁.1
          have hβ₁e3 : β₁ ∈ L (Sum.inl 3) := by
            rw [hLE, mem_sdiff, mem_union, e34]
            exact ⟨mem_univ _, fun h => h.elim (fun h => disjoint_left.1 h13 hβ₁.1 h) hβ₁.2⟩
          exact core_case_4c_v hn C hR hirr hEE hEP hPP hC hLE hLP hCP α₁ β₁ γ₂ hα₁
            (hC1e1 β₁ hβ₁.1) hαβ (hC1f2 α₁ hα₁) (hC1f2 β₁ hβ₁.1) (hC1f3 β₁ hβ₁.1) (hC1e2 α₁ hα₁)
            hβ₁e3 hγ₂₂ hγ₂₄ (Or.inl (hC1f3 α₁ hα₁))
        · -- (iv): `C₁ ⊆ C₄`
          have hβ₄ : x ∈ C 4 := by
            by_contra h
            exact h4 ⟨x, mem_sdiff.2 ⟨by rw [hC1xy]; simp, h⟩⟩
          have hx1 : x ∈ C 1 := by rw [hC1xy]; simp
          rcases Nat.lt_or_ge n 7 with hn6 | hn7
          · exact core_case_4c_iv6 (by omega) C hR hirr hEE hEP hPP hC hLE hLP hCP x α₂ hx1 hβ₄
              hC1f2 (hC1e2 x hx1) hα₂ hα₂e3 (hC1α₂ x hx1)
          · exact core_case_4c_iv hn7 C hR hirr hEE hEP hPP hC hLE hLP hCP x α₂ hx1 hβ₄
              (hC1f2 x hx1) (hC1e2 x hx1) hα₂ hα₂e3 (hC1α₂ x hx1)

end Case4c

/- ### HHT Case 5, `n = 6` (p. 159): reduction to the list-colouring core, with slack -/

/-- The list-colouring core with HHT's slack (p. 159): for `n = 6` a pendant pair
`fᵢ, fᵢ₊₃` may conflict (the diameter `uᵢuᵢ₊₃` is an edge of `G`), and then both lists have at
least 5 colours (`card_forb_P_le_five`). For `n ≥ 7` the third alternative never occurs, so this
statement implies `core_colouring`; HHT: "the slack `|S(fᵢ₊₃)| ≥ 5` makes this possible", with
the subcase `t = 0` done by hand on `{e₁, e₂, e₃, e₄, f₁, f₂, f₃, f₄}`.

Indexing: `eᵢ = vᵢvᵢ₊₁` (list `[10] ∖ (Cᵢ ∪ Cᵢ₊₁)`), `fᵢ = vᵢuᵢ`; HHT's `eᵢ` is our `eᵢ₋₁`.
`hirr` (no edge conflicts with itself) and `hCP` (the colours at `uᵢ` are not available for
`fᵢ`, used by HHT in 4b and 4c) hold trivially in the application.

Proof plan (`arc_colouring` + the `GoodOn` stages): colour a few seam edges, then the arc
`e₃, …, eₙ₋₁, f₄, …, fₙ` (or `e₄, …, eₙ, f₅, …, f₁`) by Lemma 2 (5b) from the reduced lists
`red`, then the remaining seam edges greedily from their reduced lists (`card_red_ge`).
* `|C₁ ∪ C₂| ≤ 2` (HHT 4a): `ψ(f₁) = ψ(f₃) = γ₁`; arc `s = 2`, `m = n - 3`, with a 3- or
  4-subset `T ⊆ L(f₂) ∖ {γ₁}` also removed from `a 1 = L(e₃)`; then `eₙ, e₂, f₂, e₁` in this
  order (`e₁` last needs `|L(e₁)| ≥ 8`, as its 8 conflicting edges carry ≥ 7 colours).
* `|C₂ ∪ C₃| ≤ 2` or `|C₃ ∪ C₄| ≤ 2`: the same with `ψ(f₂) = ψ(f₄) = γ₂`, arc `s = 3`, and
  `e₁, e₃, f₃, e₂` resp. `e₁, e₂, f₃, e₃`.
* otherwise HHT 4b (`|C₁ ∩ C₂| = 1`: `ψ(e₃) = α₁`) and 4c (i)–(v) (`C₁ ∩ C₂ = ∅`), see p. 158;
  for `n = 6` the arc `T₄` of 4c (ii), (iv) may contain a diameter pair, HHT's last paragraph. -/
theorem core_colouring_slack {n : ℕ} (hn : 6 ≤ n) (L : HEdge n → Finset (Fin 10))
    (C : ZMod n → Finset (Fin 10)) (R : HEdge n → HEdge n → Prop) (hR : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1 ∨
      (j = i + 3 ∧ n = 6 ∧ 5 ≤ (L (Sum.inr i)).card ∧ 5 ≤ (L (Sum.inr j)).card))
    (hC : ∀ i, (C i).card ≤ 2) (hLE : ∀ i, L (Sum.inl i) = univ \ (C i ∪ C (i + 1)))
    (hLP : ∀ i, 4 ≤ (L (Sum.inr i)).card) (hCP : ∀ i, Disjoint (C i) (L (Sum.inr i)))
    (h13 : Disjoint (C 1) (C 3)) (h24 : Disjoint (C 2) (C 4))
    (hγ₁ : ∃ γ, γ ∈ L (Sum.inr 1) ∧ γ ∈ L (Sum.inr 3))
    (hγ₂ : ∃ γ, γ ∈ L (Sum.inr 2) ∧ γ ∈ L (Sum.inr 4)) :
    ∃ ψ : HEdge n → Fin 10, (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y := by
  by_cases hA : (C 1 ∪ C 2).card ≤ 2
  · exact core_case_A hn C hR hirr hEE hEP hPP hC hLE hLP hγ₁ hA
  by_cases hB : (C 2 ∪ C 3).card ≤ 2 ∨ (C 3 ∪ C 4).card ≤ 2
  · exact core_case_B hn C hR hirr hEE hEP hPP hC hLE hLP hγ₂ hB
  push_neg at hA hB
  by_cases h12 : (C 1 ∩ C 2).Nonempty
  · obtain ⟨α₁, hα⟩ := h12
    rw [mem_inter] at hα
    -- `C₁` has a second colour `β₁`, and `β₁ ∉ C₂`
    obtain ⟨β₁, hβ₁, hαβ⟩ : ∃ β₁ ∈ C 1, α₁ ≠ β₁ := by
      by_contra h
      push_neg at h
      have hsub : C 1 ∪ C 2 ⊆ C 2 := by
        intro c hc
        rcases mem_union.1 hc with hc | hc
        · rw [← h c hc]; exact hα.2
        · exact hc
      have := card_le_card hsub
      have := hC 2
      omega
    have hβ₂ : β₁ ∉ C 2 := by
      intro hβ₂
      have hsub : C 1 ∪ C 2 ⊆ C 2 := by
        intro c hc
        rcases mem_union.1 hc with hc | hc
        · have h2 : ({α₁, β₁} : Finset (Fin 10)) ⊆ C 2 :=
            insert_subset hα.2 (singleton_subset_iff.2 hβ₂)
          have hcard : ({α₁, β₁} : Finset (Fin 10)).card = 2 := card_pair hαβ
          have heq : ({α₁, β₁} : Finset (Fin 10)) = C 2 :=
            eq_of_subset_of_card_le h2 (by rw [hcard]; exact hC 2)
          have hsub1 : C 1 ⊆ C 2 := by
            rw [← heq]
            intro d hd
            have h1 : ({α₁, β₁} : Finset (Fin 10)) ⊆ C 1 :=
              insert_subset hα.1 (singleton_subset_iff.2 hβ₁)
            have heq1 : ({α₁, β₁} : Finset (Fin 10)) = C 1 :=
              eq_of_subset_of_card_le h1 (by rw [hcard]; exact hC 1)
            rw [heq1]; exact hd
          exact hsub1 hc
        · exact hc
      have := card_le_card hsub
      have := hC 2
      omega
    exact core_case_4b hn C hR hirr hEE hEP hPP hC hLE hLP hCP h13 h24 hγ₂ α₁ β₁ hα.1 hα.2 hβ₁
      hαβ hβ₂
  · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h12
    exact core_case_4c hn C hR hirr hEE hEP hPP hC hLE hLP hCP h13 h24 hγ₁ hγ₂ h12 hA hB.1 hB.2


/-- HHT Case 4 (pp. 157–159) as a pure list-colouring statement (a special case of
`core_colouring_slack`, which allows the diameter conflicts of Case 5). The lists `L`
on the edges of `H` are `S(eᵢ) = [10] ∖ (Cᵢ ∪ Cᵢ₊₁)` (so `|S(eᵢ)| ≥ 6`) and `|S(fᵢ)| ≥ 4`, where
`Cᵢ` (`|Cᵢ| ≤ 2`) are the colours at `uᵢ`; the conflict relation `R` is contained in the
neighbour relation of the induced subgraph `H` (`eᵢ ~ eⱼ` for `j ∈ {i ± 1, i ± 2}`,
`eᵢ ~ fⱼ` for `j ∈ {i - 1, i, i + 1, i + 2}`, `fᵢ ~ fⱼ` for `j = i ± 1`); and the seam structure
from `G'`: `C₁ ∩ C₃ = ∅`, `C₂ ∩ C₄ = ∅`, `S(f₁) ∩ S(f₃) ≠ ∅`, `S(f₂) ∩ S(f₄) ≠ ∅`. HHT prove it by
Lemma 2 (First Fit on the caterpillar `Tₙ₋₃`, `first_fit` below) and the subcases
`t = |C₁ ∩ C₂| ∈ {2, 1, 0}` (4a, 4b, 4c(i)–(v)).

At two steps HHT's argument does not go through as written, and the proof here takes a
different route. (1) Lemma 2, case (5b), induction step (p. 154):
"choose `α = ψ(e₁)`, `β = ψ(f₁)` so that (5b) holds for the remaining edges" can fail, e.g.
`S(e₁) = {1}`, `S(f₁) = {2, 3}`, `S(e₂) = {1, 2, 3}`, `S(f₂) = {1, 2, 3, 4}`: every choice leaves
`|S'(e₂) ∪ S'(f₂)| = 2`. Here: if `|S(e₂) ∪ S(f₂)| ≥ 5` any choice works; otherwise
`S(e₂) ⊆ S(f₂) =: W`, `|W| = 4`, and one chooses `{α, β} ⊄ W` unless `S(e₁) ∪ S(f₁) ⊆ W`, in which
case `e₁, f₁, e₂, f₂` are coloured by an SDR using all of `W` with `ψ(f₂) ∈ W ∖ S(f₃)` when
possible, and the induction continues two columns later (the cases `m = 3, 4` need separate
checks; the base case `m = 3` is as in HHT, choosing `{α, β} ≠ S(e₃) ∖ S(f₃)`). (2) Subcase 4a
(p. 157): "remove all elements of `S(f₂)` from `S''(e₄)`" is replaced by
"remove a 3-element subset of
`S''(f₂)`"; as written, `S''(e₄)` can become empty. -/
theorem core_colouring {n : ℕ} (hn : 6 ≤ n) (L : HEdge n → Finset (Fin 10))
    (C : ZMod n → Finset (Fin 10)) (R : HEdge n → HEdge n → Prop) (hR : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x)
    (hEE : ∀ i j, R (Sum.inl i) (Sum.inl j) → j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2)
    (hEP : ∀ i j, R (Sum.inl i) (Sum.inr j) → j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2)
    (hPP : ∀ i j, R (Sum.inr i) (Sum.inr j) → j = i + 1 ∨ j = i - 1)
    (hC : ∀ i, (C i).card ≤ 2) (hLE : ∀ i, L (Sum.inl i) = univ \ (C i ∪ C (i + 1)))
    (hLP : ∀ i, 4 ≤ (L (Sum.inr i)).card) (hCP : ∀ i, Disjoint (C i) (L (Sum.inr i)))
    (h13 : Disjoint (C 1) (C 3)) (h24 : Disjoint (C 2) (C 4))
    (hγ₁ : ∃ γ, γ ∈ L (Sum.inr 1) ∧ γ ∈ L (Sum.inr 3))
    (hγ₂ : ∃ γ, γ ∈ L (Sum.inr 2) ∧ γ ∈ L (Sum.inr 4)) :
    ∃ ψ : HEdge n → Fin 10, (∀ x, ψ x ∈ L x) ∧ ∀ x y, R x y → ψ x ≠ ψ y := by
  exact core_colouring_slack hn L C R hR hirr hEE hEP
    (fun i j h => (hPP i j h).elim Or.inl (fun h' => Or.inr (Or.inl h'))) hC hLE hLP hCP
    h13 h24 hγ₁ hγ₂

namespace CycleSetup

variable {G} {n : ℕ} (S : CycleSetup G n)

/-- The edge of `G` indexed by `x : HEdge n`. -/
def hedge (x : HEdge n) : G.edgeSet := Sum.elim S.E S.P x

lemma hedge_inl (i : ZMod n) : S.hedge (Sum.inl i) = S.E i := rfl

lemma hedge_inr (i : ZMod n) : S.hedge (Sum.inr i) = S.P i := rfl

lemma hedge_mem_cycF (x : HEdge n) : (S.hedge x).1 ∈ cycF G S := by
  cases x with
  | inl i => exact S.e_mem_cycF i
  | inr i => exact S.f_mem_cycF i

lemma exists_hedge {e : G.edgeSet} (he : e.1 ∈ cycF G S) : ∃ x, S.hedge x = e := by
  rcases S.mem_Fc_cases (mem_filter.2 ⟨mem_univ _, he⟩) with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨Sum.inl i, rfl⟩
  · exact ⟨Sum.inr i, rfl⟩

/-- A list colouring of `H` with lists inside `avail` extends `c₀` to a strong colouring. -/
lemma of_core (c₀ : G.edgeSet → Fin 10)
    (h₀ : ∀ e f : G.edgeSet, e.1 ∉ cycF G S → f.1 ∉ cycF G S → Conf G e.1 f.1 → c₀ e ≠ c₀ f)
    (ψ : HEdge n → Fin 10) (hψ₁ : ∀ x, ψ x ∈ avail G (cycF G S) c₀ (S.hedge x).1)
    (hψ₂ : ∀ x y, Conf G (S.hedge x).1 (S.hedge y).1 → ψ x ≠ ψ y) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  let ψ' : G.edgeSet → Fin 10 := fun e => if h : ∃ x, S.hedge x = e then ψ h.choose else 0
  refine extend G (cycF G S) c₀ h₀ ψ' ?_ ?_
  · intro e he
    have h := S.exists_hedge he
    simp only [ψ', dif_pos h]
    have := hψ₁ h.choose
    rw [h.choose_spec] at this
    exact this
  · intro e f he hf hef
    have h1 := S.exists_hedge he
    have h2 := S.exists_hedge hf
    simp only [ψ', dif_pos h1, dif_pos h2]
    apply hψ₂
    rw [h1.choose_spec, h2.choose_spec]
    exact hef

/-- The list `[10] ∖ (Cᵢ ∪ Cᵢ₊₁)` is inside `S(eᵢ)`. -/
lemma sdiff_Cu_subset_avail (c₀ : G.edgeSet → Fin 10) (i : ZMod n) :
    univ \ (Cu G (cycF G S) c₀ (S.u i) ∪ Cu G (cycF G S) c₀ (S.u (i + 1))) ⊆
      avail G (cycF G S) c₀ (S.E i).1 :=
  sdiff_subset_sdiff (subset_refl _) (S.forb_E_subset c₀ i)

/-- The colours at `uᵢ` are forbidden for the pendant edge `fᵢ = vᵢuᵢ`. -/
lemma disjoint_Cu_avail_P (c₀ : G.edgeSet → Fin 10) (i : ZMod n) :
    Disjoint (Cu G (cycF G S) c₀ (S.u i)) (avail G (cycF G S) c₀ (S.P i).1) := by
  refine (disjoint_sdiff (s := forb G (cycF G S) c₀ (S.P i).1) (t := univ)).mono_left ?_
  intro c hc
  obtain ⟨f, hf, rfl⟩ := mem_image.1 hc
  have hf' := mem_filter.1 hf
  refine mem_image.2 ⟨f, mem_filter.2 ⟨mem_univ _, hf'.2.1, ?_⟩, rfl⟩
  refine conf_intro ?_ (Sym2.mem_mk_right _ _) hf'.2.2 (Or.inl rfl)
  intro h
  apply hf'.2.1
  rw [← h]
  exact S.f_mem_cycF i

/-- HHT Case 4 assembled from `exists_c₀_G'` and `core_colouring`, for every `n ≥ 6` in which
`H` is induced (`uᵢuⱼ ∉ E` for all `i, j`). -/
theorem case_induced (hn : 6 ≤ n) (hdeg : ∀ x, G.degree x ≤ 3)
    (hinj : Function.Injective S.u) (hU : ∀ i j, ¬ G.Adj (S.u i) (S.u j))
    (ih : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard →
      (∀ x, G'.degree x ≤ 3) → ∃ c : G'.edgeSet → Fin 10, G'.IsStrongEdgeColoring c) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  obtain ⟨c₀, h₀, h13, h24, hγ₁, hγ₂⟩ :=
    S.exists_c₀_G' hdeg (by omega) hinj (hU 1 3) (hU 2 4) ih
  let C : ZMod n → Finset (Fin 10) := fun i => Cu G (cycF G S) c₀ (S.u i)
  let L : HEdge n → Finset (Fin 10) := fun x =>
    Sum.elim (fun i => univ \ (C i ∪ C (i + 1))) (fun i => avail G (cycF G S) c₀ (S.P i).1) x
  obtain ⟨ψ, hψ₁, hψ₂⟩ := core_colouring hn L C
    (fun x y => Conf G (S.hedge x).1 (S.hedge y).1) (fun x y h => h.symm) (fun x h => h.1 rfl)
    (fun i j h => S.conf_E_E h) (fun i j h => S.conf_E_P hinj h)
    (fun i j h => by
      rcases S.conf_P_P hinj h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hU i j))
    (fun i => S.card_Cu_u_le hdeg c₀ i) (fun i => rfl)
    (fun i => (S.card_avail_ge hdeg c₀ (S.P i) (S.f_mem_cycF i)).1)
    (fun i => S.disjoint_Cu_avail_P c₀ i) h13 h24 hγ₁ hγ₂
  refine S.of_core c₀ h₀ ψ ?_ hψ₂
  intro x
  cases x with
  | inl i => exact S.sdiff_Cu_subset_avail c₀ i (hψ₁ (Sum.inl i))
  | inr i => exact hψ₁ (Sum.inr i)

end CycleSetup

/-- HHT Case 4, `n ≥ 7` (pp. 157–159), reduced to `core_colouring`: `H` is induced; colour `G - H` with the
two non-edges `u₁u₃`, `u₂u₄` added (so `{αᵢ, βᵢ} ∩ {αᵢ₊₂, βᵢ₊₂} = ∅`), then Lemma 2 (First
Fit on the caterpillar `Tₙ₋₃`) and three subcases on `t = |{α₁, β₁} ∩ {α₂, β₂}|`. Needs the
induction hypothesis (the recoloured graph has fewer edges than `G`). -/
theorem case_ge_seven {n : ℕ} (hn : 7 ≤ n) (hdeg : ∀ x, G.degree x ≤ 3)
    (hcub : ∀ x, G.degree x = 0 ∨ G.degree x = 3) (S : CycleSetup G n)
    (ih : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard →
      (∀ x, G'.degree x ≤ 3) → ∃ c : G'.edgeSet → Fin 10, G'.IsStrongEdgeColoring c) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  exact S.case_induced (by omega) hdeg (S.u_injective (by omega)) (S.not_adj_u hn) ih

namespace CycleSetup

variable {G} (S : CycleSetup G 6)

/-- For `n = 6`, neighbouring pendant edges are consecutive or form a diameter `uᵢuᵢ₊₃ ∈ E`,
and in the latter case both have at least 5 available colours. -/
lemma conf_P_P6 (hdeg : ∀ x, G.degree x ≤ 3) (c₀ : G.edgeSet → Fin 10)
    (hinj : Function.Injective S.u) {i j : ZMod 6} (h : Conf G (S.P i).1 (S.P j).1) :
    j = i + 1 ∨ j = i - 1 ∨ (j = i + 3 ∧ 5 ≤ (avail G (cycF G S) c₀ (S.P i).1).card ∧
      5 ≤ (avail G (cycF G S) c₀ (S.P j).1).card) := by
  rcases S.conf_P_P hinj h with h | h | hadj
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨S.eq_add_three_of_adj_u hadj, ?_, ?_⟩)
    · have := S.card_forb_P_le_five hdeg c₀ i j hadj
      rw [card_avail_eq]
      omega
    · have := S.card_forb_P_le_five hdeg c₀ j i hadj.symm
      rw [card_avail_eq]
      omega

lemma not_adj_u_one_three : ¬ G.Adj (S.u 1) (S.u 3) := fun h => by
  have := S.eq_add_three_of_adj_u h
  exact absurd this (by decide)

lemma not_adj_u_two_four : ¬ G.Adj (S.u 2) (S.u 4) := fun h => by
  have := S.eq_add_three_of_adj_u h
  exact absurd this (by decide)

end CycleSetup

/-- HHT Case 5, `n = 6` (p. 159), reduced to `core_colouring_slack`: `u₁u₃, u₂u₄ ∉ E` since the
only possible edges among the `uᵢ` are diameters (`eq_add_three_of_adj_u`), so `G'` and
`exists_c₀_G'` apply exactly as for `n ≥ 7`; a diameter `uᵢuᵢ₊₃ ∈ E` only adds the conflict
`fᵢ ~ fᵢ₊₃`, compensated by `|S(fᵢ)|, |S(fᵢ₊₃)| ≥ 5` (`conf_P_P6`). -/
theorem case_six (hdeg : ∀ x, G.degree x ≤ 3) (hcub : ∀ x, G.degree x = 0 ∨ G.degree x = 3)
    (S : CycleSetup G 6)
    (ih : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard →
      (∀ x, G'.degree x ≤ 3) → ∃ c : G'.edgeSet → Fin 10, G'.IsStrongEdgeColoring c) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  have hinj : Function.Injective S.u := S.u_injective (by norm_num)
  obtain ⟨c₀, h₀, h13, h24, hγ₁, hγ₂⟩ :=
    S.exists_c₀_G' hdeg (by norm_num) hinj S.not_adj_u_one_three S.not_adj_u_two_four ih
  let C : ZMod 6 → Finset (Fin 10) := fun i => Cu G (cycF G S) c₀ (S.u i)
  let L : HEdge 6 → Finset (Fin 10) := fun x =>
    Sum.elim (fun i => univ \ (C i ∪ C (i + 1))) (fun i => avail G (cycF G S) c₀ (S.P i).1) x
  obtain ⟨ψ, hψ₁, hψ₂⟩ := core_colouring_slack (by norm_num) L C
    (fun x y => Conf G (S.hedge x).1 (S.hedge y).1) (fun x y h => h.symm) (fun x h => h.1 rfl)
    (fun i j h => S.conf_E_E h) (fun i j h => S.conf_E_P hinj h)
    (fun i j h => (S.conf_P_P6 hdeg c₀ hinj h).imp_right
      (Or.imp_right fun h => ⟨h.1, rfl, h.2.1, h.2.2⟩))
    (fun i => S.card_Cu_u_le hdeg c₀ i) (fun i => rfl)
    (fun i => (S.card_avail_ge hdeg c₀ (S.P i) (S.f_mem_cycF i)).1)
    (fun i => S.disjoint_Cu_avail_P c₀ i) h13 h24 hγ₁ hγ₂
  refine S.of_core c₀ h₀ ψ ?_ hψ₂
  intro x
  cases x with
  | inl i => exact S.sdiff_Cu_subset_avail c₀ i (hψ₁ (Sum.inl i))
  | inr i => exact hψ₁ (Sum.inr i)

/-- The central part of HHT's proof (pp. 154–159), assembled from the girth cases. -/
theorem cubic_case (hdeg : ∀ x, G.degree x ≤ 3)
    (hcub : ∀ x, G.degree x = 0 ∨ G.degree x = 3) (hE : G.edgeSet.Nonempty)
    (ih : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard →
      (∀ x, G'.degree x ≤ 3) → ∃ c : G'.edgeSet → Fin 10, G'.IsStrongEdgeColoring c) :
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  obtain ⟨n, ⟨S⟩⟩ := exists_cycleSetup G hdeg hcub hE
  have h3 := S.three_le
  have hc₀ := exists_c₀ G (cycF G S) S.join (G.mem_edgeSet.2 (S.adj_vv 0)) (S.e_mem_cycF 0)
    hdeg ih
  rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n) with rfl | rfl | rfl | rfl | h7
  · obtain ⟨c₀, h₀⟩ := hc₀
    exact case_three G hdeg hcub S c₀ h₀
  · obtain ⟨c₀, h₀⟩ := hc₀
    exact case_four G hdeg hcub S c₀ h₀
  · obtain ⟨c₀, h₀⟩ := hc₀
    exact case_five G hdeg hcub S c₀ h₀
  · exact case_six G hdeg hcub S ih
  · exact case_ge_seven G h7 hdeg hcub S ih

/- ### The induction -/

/-- Induction on the number of edges (HHT induct on the number of vertices; the two are
interchangeable for this argument since every step deletes the edges of a subgraph). -/
theorem exists_coloring_aux : ∀ (n : ℕ) (G : SimpleGraph V),
    G.edgeSet.ncard = n → (∀ x, G.degree x ≤ 3) →
    ∃ c : G.edgeSet → Fin 10, G.IsStrongEdgeColoring c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hdeg
  by_cases hE : G.edgeSet = ∅
  · refine ⟨fun _ => 0, ?_⟩
    intro e _ _ _
    exact absurd e.2 (Set.eq_empty_iff_forall_notMem.1 hE _)
  by_cases hlow : ∃ v, 1 ≤ G.degree v ∧ G.degree v ≤ 2
  · obtain ⟨v, hv1, hv2⟩ := hlow
    obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).1 (by omega)
    have hlt : (G.deleteEdges (starD v)).edgeSet.ncard < n :=
      hn ▸ ncard_deleteEdges_lt (G.mem_edgeSet.2 hvw) (Sym2.mem_mk_left v w)
    obtain ⟨c', hc'⟩ := ih _ hlt (G.deleteEdges (starD v)) rfl
      (fun x => by convert (degree_deleteEdges_le G (starD v) x).trans (hdeg x))
    exact step_lowdeg G hdeg hv2 c' hc'
  · push_neg at hlow
    refine cubic_case G hdeg (fun x => ?_) (Set.nonempty_iff_ne_empty.2 hE)
      (fun G' hlt hdeg' => ih _ (hn ▸ hlt) G' rfl hdeg')
    have h1 := hdeg x
    have h2 := hlow x
    omega

/-- Andersen [An92], Horák–He–Trotter [HHT93]: `sq(G) ≤ 10` when `Δ(G) ≤ 3`. -/
theorem erdos_149_variants_max_degree_le_three (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.maxDegree ≤ 3) : G.strongChromaticIndex ≤ 10 := by
  have hdeg : ∀ x, G.degree x ≤ 3 := fun x => (G.degree_le_maxDegree x).trans hG
  obtain ⟨c, hc⟩ := exists_coloring_aux _ G rfl (fun x => by convert hdeg x)
  exact G.strongChromaticIndex_le_of_coloring c hc

end Erdos149Proof
