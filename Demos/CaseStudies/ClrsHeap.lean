import SpytialLean

/-!
# CLRS-Lean: a list-backed max-heap and its implicit tree

Source: https://github.com/TankTechnology/CLRS-Lean at 9352a92, chapter 6. The heap is a
`List Nat` read through index arithmetic; the tree exists only in `left`, `right` and
`parent`. The definitions below are copied from CLRS-Lean (it imports all of Mathlib, these
need none of it) and cited.

Why the heap and not a graph: CLRS-Lean's graph chapters keep vertex sets in `Finset`, and
BFS is `noncomputable` (`bfsStateInit`, `bfsStateAdvance`, `bfsState`,
`Chapter_20/Section_20_2_BFS.lean:406-440`), so there is no BFS state to evaluate and draw.

What works:
- The tree is drawn from index arithmetic, which is how CLRS-Lean's proofs read the array:
  `Heap.childEdges` is a `Spytial.Sel` that computes parent/child slot pairs from the whole
  heap. The three views follow `MAX-HEAPIFY` on CLRS figure 6.2: the repaired slot is
  filled, the slot that violates the heap property is outlined, and the outline moves down
  one level per step and is gone in the last view.
- Mid-proof, with the keys symbolic, the same tree draws from Lean predicates (the last
  example): child edges, levels, the focus slot, and the root outlined because `hxz : x < z`
  says its right child is bigger.

What doesn't:
- Without the spec (`#spytial fig62.cells`) the value is a cons chain. Nothing in a
  `List Nat` says "tree"; the spec has to say it.
- `Nat` atoms are keyed by value, so the `focus` field (`1`) and the `heapSize` field
  (`10`) are the same atoms as the keys `1` and `10` (`#spytial.datum fig62a`). `hideAtom
  Nat` hides the collision here. It is the "indices that stay arguments share a sort with
  the data" case of `demos/Limitations.lean` (08-04, uncommitted).
- The attached spec fails mid-proof, which is where CLRS-Lean's heap theorems live: a
  `Spytial.Sel` "runs on the whole value being drawn, but the context does not determine
  that value" (the error, pinned by `fail_if_success`).
- A predicate that calls a helper like `left` selects nothing mid-proof, silently: the
  helper stays unfolded when the predicate is decided, so the last example names slots by
  their lengths instead.
-/

namespace ClrsHeapCase

/-- `Chapter_06/Section_06_1_Heaps.lean:244-250`. -/
def left (i : Nat) : Nat := 2 * i + 1
def right (i : Nat) : Nat := 2 * i + 2

/-- `Chapter_06/Section_06_2_Maintaining_Heap_Property.lean:53-66`. -/
def valAt (a : List Nat) (i : Nat) : Nat := a.getD i 0

def swapAt (a : List Nat) (i j : Nat) : List Nat :=
  match a[i]?, a[j]? with
  | some ai, some aj => (a.set i aj).set j ai
  | _, _ => a

/-- `Section_06_2_Maintaining_Heap_Property.lean:196-204`. -/
def largerIndex (a : List Nat) (heapSize current candidate : Nat) : Nat :=
  if candidate < heapSize then
    if valAt a current < valAt a candidate then candidate else current
  else
    current

def maxChildIndex (a : List Nat) (heapSize i : Nat) : Nat :=
  largerIndex a heapSize (largerIndex a heapSize i (left i)) (right i)

/-- `Section_06_2_Maintaining_Heap_Property.lean:751-758`. -/
def maxHeapifyFuel : Nat → List Nat → Nat → Nat → List Nat
  | 0, a, _, _ => a
  | fuel + 1, a, heapSize, i =>
      let largest := maxChildIndex a heapSize i
      if largest = i then a else maxHeapifyFuel fuel (swapAt a i largest) heapSize largest

/-! ## A heap mid-`MAX-HEAPIFY` -/

/-- The array, its heap prefix, and the index `MAX-HEAPIFY` is repairing. -/
structure Heap where
  cells : List Nat
  heapSize : Nat
  focus : Nat

/-- One iteration of `maxHeapifyFuel`. -/
def Heap.step (h : Heap) : Heap :=
  let largest := maxChildIndex h.cells h.heapSize h.focus
  if largest = h.focus then h else ⟨swapAt h.cells h.focus largest, h.heapSize, largest⟩

/-- CLRS figure 6.2, zero-based: repair index 1 of a 10-element heap. -/
def fig62 : Heap := ⟨[16, 4, 10, 14, 7, 9, 3, 2, 8, 1], 10, 1⟩

example : fig62.step.step.step.cells = maxHeapifyFuel 10 fig62.cells 10 1 := by decide
example : fig62.step.step.step.cells = [16, 14, 10, 8, 7, 9, 3, 2, 4, 1] := by decide

/-! ## Drawing the implicit tree

A slot is the suffix of `cells` starting at its index: suffixes have distinct lengths, so
each slot is its own atom even when two keys are equal. The selectors compute the tree from
the whole `Heap` (`Spytial.Sel`), the way the proofs do, by index arithmetic. -/

def Heap.slot (h : Heap) (i : Nat) : Option (List Nat) :=
  if i < h.cells.length then some (h.cells.drop i) else none

def Heap.childEdges (child : Nat → Nat) : Spytial.Sel Heap (List Nat × List Nat) :=
  ⟨fun h => (List.range h.heapSize).filterMap fun i =>
    if child i < h.heapSize then do return (← h.slot i, ← h.slot (child i)) else none⟩

/-- Consecutive slots on the same level of the tree. -/
def Heap.levelPairs : Spytial.Sel Heap (List Nat × List Nat) :=
  ⟨fun h => (List.range h.heapSize).filterMap fun i =>
    if i + 1 < h.heapSize && (i + 1).log2 == (i + 2).log2 then do
      return (← h.slot i, ← h.slot (i + 1))
    else none⟩

def Heap.focusSlot : Spytial.Sel Heap (List Nat) := ⟨fun h => (h.slot h.focus).toList⟩

/-- Slots whose key is below one of their in-heap children's. -/
def Heap.violations : Spytial.Sel Heap (List Nat) :=
  ⟨fun h => (List.range h.heapSize).filterMap fun i =>
    let below c := decide (c < h.heapSize) && decide (valAt h.cells i < valAt h.cells c)
    if [left i, right i].any below then h.slot i else none⟩

spytial_spec Heap [
  hideAtom Heap + Nat + {c : List | @:c = nil},
  attribute head,
  edgeStyle tail (lineStyle "#cbd5e1" dotted) noLabels,
  inferredEdge l lean (Heap.childEdges left) (lineStyle "#334155" solid),
  inferredEdge r lean (Heap.childEdges right) (lineStyle "#334155" solid),
  orientation lean (Heap.childEdges left) left below,
  orientation lean (Heap.childEdges right) right below,
  align lean (Heap.levelPairs) horizontal,
  orientation lean (Heap.levelPairs) right,
  atomStyle lean (Heap.focusSlot) (fillStyle "#fde68a"),
  atomStyle lean (Heap.violations) (borderStyle "#dc2626" 3)
]

def fig62a : Heap := fig62
def fig62b : Heap := fig62.step
def fig62c : Heap := fig62.step.step

#spytial fig62a
#spytial fig62b
#spytial fig62c

/-! ## The same heap as Lean holds it, without the spec -/

#spytial fig62.cells

/-! ## Mid-proof, on a symbolic array

CLRS-Lean's heap theorems are about an arbitrary `a` (`ArrayMaxHeapExcept a heapSize bad`,
`Section_06_1_Heaps.lean:294`). Here `ha` fixes the shape and leaves the keys symbolic. The
inspection without the attached spec draws three slots and `y ≤ x` as an `le` edge. With the
attached spec it fails, because every `Spytial.Sel` needs the whole value. -/

set_option linter.unusedVariables false in
example (x y z : Nat) (a : List Nat) (ha : a = [x, y, z]) (hyx : y ≤ x) : True := by
  spytial (Heap.mk a 3 0) with [hideAtom Heap + {c : List | @:c = nil}, attribute head]
  fail_if_success spytial (Heap.mk a 3 0)
  trivial

/-! The tree mid-proof, from Lean predicates instead. A predicate is decided at each drawn cell
or pair of cells through the proof context, so it names a slot by what simp can compute: the
slot at index `i` of `n` cells is the suffix of length `n - i`. A call to `left` would stay
unfolded and its pairs undecided, drawing nothing. -/

/-- `d` is child `k` (1 left, 2 right) of `c` among `n` cells. -/
macro "heapChild% " n:term:max k:term:max : term =>
  `(fun c d : List Nat =>
      decide (2 * ($n - c.length) + $k < $n) && d.length + (2 * ($n - c.length) + $k) == $n)

/-- `d` is the right sibling of `c` among `n` cells: a left child's next slot. -/
macro "heapSibling% " n:term:max : term =>
  `(fun c d : List Nat => ($n - c.length) % 2 == 1 && d.length + 1 == c.length)

/-- `c`'s key is below one of its children's among `n` cells; child `k` of slot `i` sits
`i + k` slots further along. -/
macro "heapViolation% " n:term:max : term =>
  `(fun c : List Nat =>
      let below k := decide (2 * ($n - c.length) + k < $n) &&
        decide (c.headD 0 < (c.drop ($n - c.length + k)).headD 0)
      below 1 || below 2)

/-! MAX-HEAPIFY's precondition at the root: the left child is in order (`hyx`), the right one
is not (`hxz`), so the root is outlined and the keys stay symbolic. -/
set_option linter.unusedVariables false in
example (x y z : Nat) (a : List Nat) (ha : a = [x, y, z]) (hyx : y ≤ x) (hxz : x < z) :
    True := by
  spytial (Heap.mk a 3 0) with [
    hideAtom Heap + Nat + {c : List | @:c = nil},
    attribute head,
    edgeStyle tail (lineStyle "#cbd5e1" dotted) noLabels,
    inferredEdge l lean (heapChild% 3 1) (lineStyle "#334155" solid),
    inferredEdge r lean (heapChild% 3 2) (lineStyle "#334155" solid),
    orientation lean (heapChild% 3 1) left below,
    orientation lean (heapChild% 3 2) right below,
    align lean (heapSibling% 3) horizontal,
    atomStyle lean (fun c : List Nat => c.length == 3) (fillStyle "#fde68a"),
    atomStyle lean (heapViolation% 3) (borderStyle "#dc2626" 3)
  ]
  trivial

end ClrsHeapCase
