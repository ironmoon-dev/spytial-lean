import SpytialLean

/-!
# Every connected graph has a spanning tree

Sid's candidate (11-22): the graph-theory thread "Every connected graph has a spanning
tree" (https://leanprover-community.github.io/archive/stream/252551-graph-theory/topic/Every.20connected.20graph.20has.20a.20spanning.20tree.html).
Thomas Waring proves it for Mathlib's `SimpleGraph V` with no finiteness assumption: Zorn's
lemma gives an acyclic subgraph maximal under `≤ G`, and `reachable_eq_of_maximal_acyclic`
shows it reaches what `G` reaches: otherwise an edge of `G` joins two of its components, and
`add_edge_acyclic` says adding that edge keeps it acyclic.

What works:
- A concrete graph and a spanning tree of it, tree edges drawn over the graph's (first view).
- The key step on an instance: an acyclic subgraph's components boxed, the graph's edge that
  joins two of them drawn apart, and `#guard`s that the result is still acyclic and that an
  edge inside a component is not (second view). Vertices are `Nat`s, so each draws as its
  number and the component boxes are captioned by their least vertex.

What doesn't:
- The proof's own context, after `exists_boundary_dart`, draws `u` and `u'` in the component
  `s` and the dart `u' → v'`, and nothing else by default. The facts the step needs, `¬ s v'`
  (the dart leaves the component) and `¬ FReach u v`, are negations, which produce no tuple
  (`SpytialLean/InContext.lean:23-39`), so `v'` draws like any vertex. The last view draws them
  with Lean predicates over the negations: `v` and `v'` outlined, `u ⇢ v` dashed.
- An inspection keeps only the evidence connected to its root: `spytial u` drew `u` alone,
  without the dart, so the view inspects the tuple `(u, v, u', v')`.
- The thread's objects are a Zorn chain and maximal elements over an arbitrary `V`. No proof
  state in it holds a concrete graph.
- spytial-lean doesn't depend on Mathlib, so this file stands in an edge list for
  `SimpleGraph` and a computed check for `IsAcyclic`. The drawing shows the lemma's instance,
  not the lemma.
-/

namespace SpanningTreeCase

/-- A finite graph as its undirected edge list. -/
abbrev Graph := List (Nat × Nat)

def Graph.vertices (g : Graph) : List Nat := (g.flatMap fun (u, v) => [u, v]).eraseDups

def Graph.adj (g : Graph) (u v : Nat) : Bool := g.any fun e => e == (u, v) || e == (v, u)

def Graph.neighbours (g : Graph) (u : Nat) : List Nat := g.vertices.filter (g.adj u)

/-- Breadth-first from `root`: each vertex reached, with the edge it was first reached by. -/
def Graph.bfsTree (g : Graph) (root : Nat) : Graph :=
  go g.vertices.length [root] [root] []
where
  go : Nat → List Nat → List Nat → Graph → Graph
    | 0, _, _, tree => tree
    | fuel + 1, frontier, seen, tree =>
      let (seen, tree, next) := frontier.foldl (init := (seen, tree, [])) fun acc u =>
        (g.neighbours u).foldl (init := acc) fun (seen, tree, next) v =>
          if seen.contains v then (seen, tree, next) else (v :: seen, tree ++ [(u, v)], next ++ [v])
      if next.isEmpty then tree else go fuel next seen tree

/-- The least vertex `v` reaches: one name per connected component. -/
def Graph.component (g : Graph) (v : Nat) : Nat := ((g.bfsTree v).map Prod.snd).foldl min v

/-- Acyclic: one edge fewer than vertices in every component, so edges + components = vertices. -/
def Graph.isAcyclic (g : Graph) : Bool :=
  g.length + (g.vertices.map g.component).eraseDups.length == g.vertices.length

/-! ## A connected graph and a spanning tree

Two triangles joined by two edges, so it has cycles; the tree is breadth-first from `0`. -/

def graph : Graph := [(0, 1), (1, 2), (0, 2), (2, 3), (1, 4), (3, 4), (4, 5), (3, 5)]

def tree : Graph := graph.bfsTree 0

#guard tree.length + 1 == graph.vertices.length && tree.isAcyclic &&
  tree.all fun (u, v) => graph.adj u v

structure Spanning where
  graph : Graph
  tree : Graph

#spytial ({ graph, tree } : Spanning) with [
  hideAtom univ - Nat,
  inferredEdge edge lean (fun u v : Nat => graph.adj u v && decide (u < v) && !tree.adj u v)
    (lineStyle "#cbd5e1" solid),
  inferredEdge tree lean (fun u v : Nat => tree.contains (u, v)) (lineStyle "#dc2626" solid 2)
]

/-! ## The step the proof turns on, on an instance

`reachable_eq_of_maximal_acyclic`: `forest` is an acyclic subgraph of `graph` that is not
connected, so some edge of `graph` joins two of its components, here `(2, 3)`, and by
`add_edge_acyclic` adding it keeps the forest acyclic. So `forest` was not maximal. Adding
`(0, 2)`, inside a component, makes a cycle. -/

def forest : Graph := [(0, 1), (1, 2), (3, 4), (3, 5)]

def bridge : Nat × Nat := (2, 3)

#guard forest.all (fun (u, v) => graph.adj u v) && graph.adj bridge.1 bridge.2
#guard forest.isAcyclic && forest.component 2 != forest.component 3
#guard (forest ++ [bridge]).isAcyclic
#guard !(forest ++ [(0, 2)]).isAcyclic

structure Step where
  forest : Graph
  bridge : Nat × Nat

#spytial ({ forest, bridge } : Step) with [
  hideAtom univ - Nat,
  group lean (fun c v : Nat => forest.component v == c && forest.vertices.contains v) comp,
  inferredEdge graph lean (fun u v : Nat =>
      graph.adj u v && decide (u < v) && !forest.adj u v && (u, v) != bridge)
    (lineStyle "#cbd5e1" solid),
  inferredEdge edge lean (fun u v : Nat => forest.contains (u, v)) (lineStyle "#334155" solid),
  inferredEdge added lean (fun u v : Nat => (u, v) == bridge) (lineStyle "#dc2626" dashed 2)
]

/-! ## The proof's own context

The same step inside `reachable_eq_of_maximal_acyclic`, after `exists_boundary_dart`: `F`
does not reach `v` from `u`, `s` is `u`'s component in `F`, and the dart `(u', v')` of a
`G`-path from `u` to `v` leaves `s`. `SimpleGraph` is abstracted to its adjacency relation. -/

set_option linter.unusedVariables false in
example {V : Type} (GAdj FReach : V → V → Prop) (s : V → Prop) (u v u' v' : V)
    (hr : ¬ FReach u v) (hus : s u) (hvs : ¬ s v) (huv : GAdj u' v') (hu : s u') (hv : ¬ s v') :
    True := by
  spytial (u, v, u', v') with [hideAtom univ - V]
    titled "reachable_eq_of_maximal_acyclic, at the boundary dart"
  spytial (u, v, u', v') with [
    hideAtom univ - V,
    atomStyle lean (fun w : V => ¬ s w) (borderStyle "#dc2626" 3),
    inferredEdge notReach lean (fun p q : V => ¬ FReach p q) (lineStyle "#dc2626" dashed 2)
  ] titled "The same, with the negated facts drawn by Lean predicates"
  trivial

end SpanningTreeCase
