import SpytialLean
import Batteries.Recycling.RBTree.Basic

/-!
# Lean-HoG: drawing a certificate on its graph

Source: https://github.com/katjabercic/Lean-HoG at 5570915. Lean-HoG pins Mathlib and an
older toolchain, so the definitions below are restated, not imported, each citing its
original. Edges live in a red-black set exactly as in Lean-HoG; the certificate maps are
plain functions where Lean-HoG builds `RBMap.findD` lookups from JSON
(`LeanHoG/Invariant/ConnectedComponents/Certificate.lean:23-41`).

Lean-HoG's own widget (`#show G`, `LeanHoG/Widgets.lean:46-57`) sends only `vertexSize`
and the edge list to cytoscape. Its certificates (component forest, 2-colouring, odd closed
walk) never reach a picture.

What works:
- A certificate drawn on its graph, which Lean-HoG's widget cannot do. The component
  certificate draws one box per component with `next` pointing up to each root, over the
  graph's own edges. The odd closed walk draws as a red pentagon (`cyclic`) on the Petersen
  graph, brought in through a Lean predicate over the graph's vertices (last view).
- Three ops turn the raw value into the graph: hide everything but `Fin`, show `val`, and
  draw an edge for each `Edge` record (`~fst.snd + ~snd.fst`).

What doesn't:
- The raw value (`#spytial petersen` before the spec) draws Lean's representation: 71 atoms
  for 10 vertices and 15 edges, mostly the red-black tree inside the edge set.
- A vertex draws as `mk` with `val: 3` under it. `Fin` is a structure, and no spec op
  relabels an atom. `atomStyle Fin noLabels` hides the `val` line too: spytial-core draws the
  label and the attributes as one text block.
- Edges are directed. A symmetric pair collapses to one two-headed arrow, the nearest thing
  to an undirected edge.
- Component boxes are captioned with the key atom's id (`comp[mk:atom_17]`), not the
  component number.
- The certificate and its graph do not share vertices when they are fields of one value:
  `#spytial.datum petersenNotBipartite` has 15 `Fin` atoms, not 10, so the walk draws beside
  the graph. An atom's identity keys its type after `Meta.whnf`
  (`SpytialLean/Relationalizer.lean:1833`), which turns the walk's `petersen.vertex` into
  `Fin petersen.vertexSize` and leaves the edges' `Fin 10`.
- Every inspection warns that `Graph` has no `SpytialIdentity`, because the edge set's type
  depends on `vertexSize` and structural identity cannot key that, and that `Edge 10` has
  none either. Equal subterms would draw as separate atoms; none repeat in these values.
- Theorem mode was not tried. Lean-HoG checks certificates by `decide` on closed data, so
  its proofs have no symbolic state worth drawing.
-/

namespace LeanHoGCase

/-- `LeanHoG/Edge.lean:12-16`. -/
structure Edge (m : Nat) where
  fst : Fin m
  snd : Fin m
  ord : fst < snd

/-- Lexicographic, as Lean-HoG's `Edge.linearOrder` (`LeanHoG/Edge.lean:43-44`). -/
def Edge.cmp (e f : Edge m) : Ordering := (compare e.fst f.fst).then (compare e.snd f.snd)

/-- `LeanHoG/Edge.lean:47`. Lean-HoG's `Batteries.RBSet` is `RBTree.RBSet` in the batteries
this package pins (v4.33.0, `Batteries/Recycling/RBTree/Basic.lean:630`). -/
abbrev EdgeSet (n : Nat) := RBTree.RBSet (Edge n) Edge.cmp

/-- `LeanHoG/Graph.lean:18-20`. -/
structure Graph where
  vertexSize : Nat
  edgeSet : EdgeSet vertexSize

abbrev Graph.vertex (G : Graph) := Fin G.vertexSize

/-- `LeanHoG/Graph.lean:67-73`. -/
def Graph.adjacent (G : Graph) (u v : G.vertex) : Bool :=
  if h : u < v then G.edgeSet.contains ⟨u, v, h⟩
  else if h : v < u then G.edgeSet.contains ⟨v, u, h⟩
  else false

def edgesOf (n : Nat) (es : List (Nat × Nat)) : EdgeSet n :=
  .ofList (es.filterMap fun (i, j) =>
    if h : i < j ∧ j < n then some ⟨⟨i, by omega⟩, ⟨j, h.2⟩, Fin.mk_lt_mk.mpr h.1⟩ else none) _

/-- Outer 5-cycle `0..4`, spokes `i -- i+5`, inner pentagram. Reducible so that
`petersen.vertex` is `Fin 10` to instance search, and numerals elaborate. -/
abbrev petersen : Graph := ⟨10, edgesOf 10 [
  (0, 1), (1, 2), (2, 3), (3, 4), (0, 4),
  (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
  (5, 7), (7, 9), (6, 9), (6, 8), (5, 8)]⟩

/-- A 5-cycle beside a triangle. -/
abbrev twoBlobs : Graph := ⟨8, edgesOf 8 [
  (0, 1), (1, 2), (2, 3), (3, 4), (0, 4),
  (5, 6), (6, 7), (5, 7)]⟩

/-! ## The graph value, as Lean holds it -/

#spytial petersen

/-! ## The same value with a spec

Hide the representation (the red-black tree, the subtype around it, the edge records) and
draw each edge record as a line between its endpoints. -/

spytial_spec Graph [
  hideAtom univ - Fin,
  attribute val,
  inferredEdge edge ~fst.snd + ~snd.fst (lineStyle "#64748b" solid)
]

#spytial petersen

/-! ## Connected components

`LeanHoG/Invariant/ConnectedComponents/Basic.lean:62-102`: a component index per vertex,
a root per component, and a spanning forest given by `next` (one step toward the root) with
`distToRoot` decreasing along it. The proof fields are replaced by `check` below; Lean-HoG
discharges each with `decide` the same way. -/

structure ComponentsCertificate (G : Graph) where
  val : Nat
  component : G.vertex → Fin val
  root : Fin val → G.vertex
  next : G.vertex → G.vertex
  distToRoot : G.vertex → Nat

def ComponentsCertificate.check {G : Graph} (C : ComponentsCertificate G) : Bool :=
  let vs := List.finRange G.vertexSize
  let cs := List.finRange C.val
  vs.all (fun u => vs.all fun v => !G.adjacent u v || C.component u == C.component v) &&
  cs.all (fun i => C.component (C.root i) == i && C.distToRoot (C.root i) == 0 &&
    C.next (C.root i) == C.root i) &&
  vs.all fun v =>
    (C.distToRoot v != 0 || v == C.root (C.component v)) &&
    (C.distToRoot v == 0 || (G.adjacent v (C.next v) && C.distToRoot (C.next v) < C.distToRoot v))

def twoBlobsComponents : ComponentsCertificate twoBlobs where
  val := 2
  component v := if v.val < 5 then 0 else 1
  root i := if i.val = 0 then 0 else 5
  next v := match v.val with
    | 1 | 4 => 0 | 2 => 1 | 3 => 4 | 6 | 7 => 5 | _ => v
  distToRoot v := match v.val with
    | 1 | 4 | 6 | 7 => 1 | 2 | 3 => 2 | _ => 0

example : twoBlobsComponents.check = true := by decide

/-! One box per component, `next` drawn upward toward the root, the graph's own edges
underneath. -/

#spytial twoBlobsComponents with [
  hideAtom univ - inspectedRoot.next.univ,
  attribute val,
  group ~(inspectedRoot.component) comp,
  orientation inspectedRoot.next - iden above,
  inferredEdge toRoot inspectedRoot.next - iden (lineStyle "#2563eb" solid 2),
  inferredEdge edge lean (fun u v : Fin 8 => twoBlobs.adjacent u v) (lineStyle "#cbd5e1" solid),
  hideField component, hideField root, hideField next, hideField distToRoot
]

/-! ## Not bipartite: an odd closed walk

`LeanHoG/Walk.lean:12-14` and `LeanHoG/Invariant/Bipartite/Basic.lean:39-42`. -/

inductive Walk (G : Graph) : G.vertex → G.vertex → Type where
  | here (v : G.vertex) : Walk G v v
  | step {s t u : G.vertex} : G.adjacent s t → Walk G t u → Walk G s u

def Walk.length {G : Graph} {s t : G.vertex} : Walk G s t → Nat
  | here _ => 0
  | step _ w => w.length + 1

def Walk.hops {G : Graph} {s t : G.vertex} : Walk G s t → List (G.vertex × G.vertex)
  | here _ => []
  | .step (s := s) (t := t) _ w => (s, t) :: w.hops

structure OddClosedWalk (G : Graph) where
  vertex : G.vertex
  walk : Walk G vertex vertex
  oddLength : walk.length % 2 = 1

def petersenOdd : OddClosedWalk petersen where
  vertex := 0
  walk := .step (t := 1) (by decide) <| .step (t := 2) (by decide) <|
    .step (t := 3) (by decide) <| .step (t := 4) (by decide) <|
    .step (t := 0) (by decide) <| .here 0
  oddLength := by decide

#spytial petersenOdd

/-! The certificate beside its graph, so every vertex is drawn and not only the walk's.
This draws two pictures: the walk's five vertices are separate atoms from the graph's ten
(15 `Fin` atoms in `#spytial.datum petersenNotBipartite`), so the red hops never land on the
grey edges. -/

structure Witnessed (C : Graph → Type) where
  graph : Graph
  witness : C graph

def petersenNotBipartite : Witnessed OddClosedWalk := ⟨petersen, petersenOdd⟩

#spytial petersenNotBipartite with [
  hideAtom univ - Fin,
  attribute val,
  inferredEdge edge ~fst.snd + ~snd.fst (lineStyle "#cbd5e1" solid),
  inferredEdge hop ~s.t (lineStyle "#dc2626" solid 2),
  cyclic ~s.t
]

/-! What does work: draw the graph, and bring the walk in through a Lean predicate over the
graph's own vertices. -/

def petersenHop (u v : Fin 10) : Bool := petersenOdd.walk.hops.contains (u, v)

#spytial petersen with [..,
  inferredEdge hop lean (petersenHop) (lineStyle "#dc2626" solid 2),
  cyclic lean (petersenHop)
]

end LeanHoGCase
