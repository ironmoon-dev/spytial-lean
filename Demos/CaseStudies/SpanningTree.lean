import SpytialLean

/-!
# Every connected graph has a spanning tree

Source: Thomas Waring's proof in the Zulip graph-theory thread,
https://leanprover-community.github.io/archive/stream/252551-graph-theory/topic/Every.20connected.20graph.20has.20a.20spanning.20tree.html
- First view: a concrete graph with a breadth-first spanning tree drawn over it.
- Second view: the proof's key step on an instance, an acyclic forest's components boxed and the
  graph edge that joins two of them.
- Third view: the proof's own context at the boundary dart, then its negated hypotheses. A
  negation produces no tuple, by design (`SpytialLean/InContext.lean:36-38`), so the last
  inspection observes `NotR FReach` and `NotS s`, definitions whose bodies are the negations.
-/


namespace SpanningTreeCase

/-- Stands in for Mathlib's `SimpleGraph`, which spytial-lean doesn't depend on. -/
abbrev Graph := List (Nat × Nat)

def Graph.vertices (g : Graph) : List Nat := (g.flatMap fun (u, v) => [u, v]).eraseDups

def Graph.adj (g : Graph) (u v : Nat) : Bool := g.any fun e => e == (u, v) || e == (v, u)

def Graph.neighbours (g : Graph) (u : Nat) : List Nat := g.vertices.filter (g.adj u)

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

def Graph.component (g : Graph) (v : Nat) : Nat := ((g.bfsTree v).map Prod.snd).foldl min v

/-- Stands in for `IsAcyclic`: edges + components = vertices. -/
def Graph.isAcyclic (g : Graph) : Bool :=
  g.length + (g.vertices.map g.component).eraseDups.length == g.vertices.length

/-! ## A connected graph and a spanning tree -/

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

/-! ## `reachable_eq_of_maximal_acyclic`'s step on an instance -/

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

/-! ## The proof's own context, after `exists_boundary_dart` -/

def NotR {V : Type} (R : V → V → Prop) (p q : V) : Prop := ¬ R p q

def NotS {V : Type} (s : V → Prop) (w : V) : Prop := ¬ s w

set_option linter.unusedVariables false in
example {V : Type} (GAdj FReach : V → V → Prop) (s : V → Prop) (u v u' v' : V)
    (hr : ¬ FReach u v) (hus : s u) (hvs : ¬ s v) (huv : GAdj u' v') (hu : s u') (hv : ¬ s v') :
    True := by
  spytial (u, v, u', v') with [hideAtom univ - V]
    titled "reachable_eq_of_maximal_acyclic, at the boundary dart"
  spytial (u, v, u', v') observing [NotR FReach, NotS s] with [
    hideAtom univ - V,
    atomStyle «NotS s» (borderStyle "#dc2626" 3),
    hideField «NotS s», -- core also draws each unary tuple as a self-loop
    edgeStyle «NotR FReach» (lineStyle "#dc2626" dashed 2)
  ] titled "The same, with the negated facts observed as relations"
  trivial

end SpanningTreeCase
