import SpytialLean

/-!
# CLRS-Lean: a list-backed max-heap and its implicit tree

Source: https://github.com/TankTechnology/CLRS-Lean at 9352a92, chapter 6.
- `fig62a`–`fig62c`: three steps of `MAX-HEAPIFY` on CLRS figure 6.2, the tree computed from
  the whole heap by index arithmetic (`Spytial.Sel`).
- `fig62.cells`: the same list without the spec.
- First mid-proof example: a symbolic array. The attached spec fails here, since a `Spytial.Sel`
  needs the whole value.
- Second mid-proof example: the tree with symbolic keys, through Lean predicates.
-/


namespace ClrsHeapCase

/-- CLRS-Lean's `left`. -/
def left (i : Nat) : Nat := 2 * i + 1
def right (i : Nat) : Nat := 2 * i + 2

/-- CLRS-Lean's `valAt`. -/
def valAt (a : List Nat) (i : Nat) : Nat := a.getD i 0

def swapAt (a : List Nat) (i j : Nat) : List Nat :=
  match a[i]?, a[j]? with
  | some ai, some aj => (a.set i aj).set j ai
  | _, _ => a

/-- CLRS-Lean's `largerIndex`. -/
def largerIndex (a : List Nat) (heapSize current candidate : Nat) : Nat :=
  if candidate < heapSize then
    if valAt a current < valAt a candidate then candidate else current
  else
    current

def maxChildIndex (a : List Nat) (heapSize i : Nat) : Nat :=
  largerIndex a heapSize (largerIndex a heapSize i (left i)) (right i)

/-- CLRS-Lean's `maxHeapifyFuel`. -/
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
each slot is its own atom even when two keys are equal. -/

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

/-! ## Mid-proof, on a symbolic array -/

set_option linter.unusedVariables false in
example (x y z : Nat) (a : List Nat) (ha : a = [x, y, z]) (hyx : y ≤ x) : True := by
  spytial (Heap.mk a 3 0) with [hideAtom Heap + {c : List | @:c = nil}, attribute head]
  fail_if_success spytial (Heap.mk a 3 0)
  trivial

/-! These predicates name slot `i` of `n` cells by its length `n - i`: a call to `left` stays
unfolded when the predicate is decided, and selects nothing. -/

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

/-! `MAX-HEAPIFY`'s precondition at the root: the left child in order (`hyx`), the right
not (`hxz`). -/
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
