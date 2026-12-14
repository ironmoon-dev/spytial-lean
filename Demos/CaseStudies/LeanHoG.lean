import SpytialLean
import Batteries.Recycling.RBTree.Basic

/-!
# Lean-HoG: a certificate drawn on its graph

Source: https://github.com/katjabercic/Lean-HoG at 5570915. The definitions below restate
Lean-HoG's, which pins an older toolchain.
- First view: the Petersen graph as Lean holds it, with no spec.
- Second view: the same graph with a spec that hides the representation and draws the edges.
- Third view: a connected-components certificate, one box per component, `next` toward the root.
- Fourth view: an odd closed walk, with no spec.
- Fifth view: the walk and the Petersen graph as fields of one value.
- Sixth view: the Petersen graph, with the walk brought in through a Lean predicate.
-/

namespace LeanHoGCase

/-- Lean-HoG's `Edge`. -/
structure Edge (m : Nat) where
  fst : Fin m
  snd : Fin m
  ord : fst < snd

/-- Lexicographic, as Lean-HoG's `Edge.linearOrder`. -/
def Edge.cmp (e f : Edge m) : Ordering := (compare e.fst f.fst).then (compare e.snd f.snd)

/-- Lean-HoG's `EdgeSet`. Its `Batteries.RBSet` is `RBTree.RBSet` in the batteries pinned
here. -/
abbrev EdgeSet (n : Nat) := RBTree.RBSet (Edge n) Edge.cmp

/-- Lean-HoG's `Graph`. -/
structure Graph where
  vertexSize : Nat
  edgeSet : EdgeSet vertexSize

abbrev Graph.vertex (G : Graph) := Fin G.vertexSize

/-- Lean-HoG's `Graph.badjacent`. -/
def Graph.adjacent (G : Graph) (u v : G.vertex) : Bool :=
  if h : u < v then G.edgeSet.contains ⟨u, v, h⟩
  else if h : v < u then G.edgeSet.contains ⟨v, u, h⟩
  else false

def edgesOf (n : Nat) (es : List (Nat × Nat)) : EdgeSet n :=
  .ofList (es.filterMap fun (i, j) =>
    if h : i < j ∧ j < n then some ⟨⟨i, by omega⟩, ⟨j, h.2⟩, Fin.mk_lt_mk.mpr h.1⟩ else none) _

/-- Reducible so that `petersen.vertex` is `Fin 10` to instance search, and numerals
elaborate. -/
abbrev petersen : Graph := ⟨10, edgesOf 10 [
  (0, 1), (1, 2), (2, 3), (3, 4), (0, 4),
  (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
  (5, 7), (7, 9), (6, 9), (6, 8), (5, 8)]⟩

abbrev twoBlobs : Graph := ⟨8, edgesOf 8 [
  (0, 1), (1, 2), (2, 3), (3, 4), (0, 4),
  (5, 6), (6, 7), (5, 7)]⟩

#spytial petersen

spytial_spec Graph [
  hideAtom univ - Fin,
  attribute val,
  inferredEdge edge ~fst.snd + ~snd.fst (lineStyle "#64748b" solid)
]

#spytial petersen

/-! ## Connected components -/

/-- Lean-HoG's `ConnectedComponentsCertificate`, with its proof fields replaced by `check`. -/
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

#spytial twoBlobsComponents with [
  hideAtom univ - inspectedRoot.next.univ,
  attribute val,
  group ~(inspectedRoot.component) comp,
  orientation inspectedRoot.next - iden above,
  inferredEdge toRoot inspectedRoot.next - iden (lineStyle "#2563eb" solid 2),
  inferredEdge edge lean (fun u v : Fin 8 => twoBlobs.adjacent u v) (lineStyle "#cbd5e1" solid),
  hideField component, hideField root, hideField next, hideField distToRoot
]

/-! ## Not bipartite: an odd closed walk -/

/-- Lean-HoG's `Walk`. -/
inductive Walk (G : Graph) : G.vertex → G.vertex → Type where
  | here (v : G.vertex) : Walk G v v
  | step {s t u : G.vertex} : G.adjacent s t → Walk G t u → Walk G s u

def Walk.length {G : Graph} {s t : G.vertex} : Walk G s t → Nat
  | here _ => 0
  | step _ w => w.length + 1

def Walk.hops {G : Graph} {s t : G.vertex} : Walk G s t → List (G.vertex × G.vertex)
  | here _ => []
  | .step (s := s) (t := t) _ w => (s, t) :: w.hops

/-- Lean-HoG's `OddClosedWalk`. -/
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

def petersenHop (u v : Fin 10) : Bool := petersenOdd.walk.hops.contains (u, v)

#spytial petersen with [..,
  inferredEdge hop lean (petersenHop) (lineStyle "#dc2626" solid 2),
  cyclic lean (petersenHop)
]

end LeanHoGCase
