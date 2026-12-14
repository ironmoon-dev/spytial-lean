import SpytialLean

/-!
# CLRS-Lean: a list-backed max-heap and its implicit tree

Source: https://github.com/TankTechnology/CLRS-Lean at 9352a92, chapter 6.
- `fig62a`–`fig62c`: three steps of `MAX-HEAPIFY` on CLRS figure 6.2. The attached spec draws
  the tree by index arithmetic in core's relational selectors and fills the focus slot.
  `Heap.violations` outlines a slot whose key is below a child's: index 1 in `fig62a`, index 3
  in `fig62b`, none in `fig62c`.
- `fig62.cells`: the same list without the spec.
- Mid-proof, on a symbolic array: the attached spec draws the same tree. `Heap.violations`
  reads keys with `@num:`, which raises `Cannot convert label "y" to number` on a symbolic key,
  so this inspection reads the violation off the context's `lt` facts instead.

The spec is relational rather than `Spytial.Sel` so that it also draws mid-proof: a
`Spytial.Sel` runs on the whole value, which a proof context does not determine
(`LeanSelector.lean:196-199`; sidprasad/spytial-lean#60).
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
each slot is its own atom even when two keys are equal. A slot's index is the number of cells
before it, `#(c.^~tail)`, and `left i = 2 * i + 1` becomes `j = add[multiply[i, 2], 1]` over
those counts, as in spytial-clrs's `src/heaps.ipynb`. A slot's level is its number of
ancestors. -/

spytial_spec Heap [
  hideAtom Heap + Nat + {c : List | @:c = nil},
  attribute head,
  edgeStyle tail (lineStyle "#cbd5e1" dotted) noLabels,
  inferredEdge l {p, c : List | let i = #(p.^~tail), j = #(c.^~tail) |
    j = add[multiply[i, 2], 1] and j < @num:(inspectedRoot.heapSize)} (lineStyle "#334155" solid),
  inferredEdge r {p, c : List | let i = #(p.^~tail), j = #(c.^~tail) |
    j = add[multiply[i, 2], 2] and j < @num:(inspectedRoot.heapSize)} (lineStyle "#334155" solid),
  orientation {p, c : List | let i = #(p.^~tail), j = #(c.^~tail) |
    j = add[multiply[i, 2], 1] and j < @num:(inspectedRoot.heapSize)} left below,
  orientation {p, c : List | let i = #(p.^~tail), j = #(c.^~tail) |
    j = add[multiply[i, 2], 2] and j < @num:(inspectedRoot.heapSize)} right below,
  orientation {x, y : List | let n = @num:(inspectedRoot.heapSize),
      kid = {p, c : List | let i = #(p.^~tail), j = #(c.^~tail) |
        j < n and (j = add[multiply[i, 2], 1] or j = add[multiply[i, 2], 2])} |
    x->y in tail and #(y.^~tail) < n and #(x.^~kid) = #(y.^~kid)} directlyRight,
  atomStyle {c : List | #(c.^~tail) = @num:(inspectedRoot.focus)} (fillStyle "#fde68a")
]

spytial_ops Heap.violations : Heap [
  atomStyle {p : List | some c : List | let i = #(p.^~tail), j = #(c.^~tail) |
    j < @num:(inspectedRoot.heapSize) and
    (j = add[multiply[i, 2], 1] or j = add[multiply[i, 2], 2]) and @num:(c.head) > @num:(p.head)}
    (borderStyle "#dc2626" 3)
]

def fig62a : Heap := fig62
def fig62b : Heap := fig62.step
def fig62c : Heap := fig62.step.step

#spytial fig62a with [.., ..Heap.violations]
#spytial fig62b with [.., ..Heap.violations]
#spytial fig62c with [.., ..Heap.violations]

/-! ## The same heap as Lean holds it, without the spec -/

#spytial fig62.cells

/-! ## Mid-proof, on a symbolic array

`MAX-HEAPIFY`'s precondition at the root: the left child in order (`hyx`), the right
not (`hxz`). -/
set_option linter.unusedVariables false in
example (x y z : Nat) (a : List Nat) (ha : a = [x, y, z]) (hyx : y ≤ x) (hxz : x < z) :
    True := by
  spytial (Heap.mk a 3 0) with [..,
    atomStyle {p : List | some c : List | let i = #(p.^~tail), j = #(c.^~tail) |
      j < @num:(inspectedRoot.heapSize) and
      (j = add[multiply[i, 2], 1] or j = add[multiply[i, 2], 2]) and p.head->c.head in lt}
      (borderStyle "#dc2626" 3)
  ]
  trivial

end ClrsHeapCase
