import SpytialLean
import ProofWidgets.Demos.RbTree

/-!
# ProofWidgets' red-black tree demo, drawn by Spytial

Source: `ProofWidgets/Demos/RbTree.lean` in ProofWidgets4 v0.0.105, the version this package
already depends on, imported here unchanged. Its `@[expr_presenter]` (`RbTree.lean:127-133`)
draws a selected `Expr` with a hand-written walk (`drawTree?`, `:105-125`) and a React
component (`widget/src/rbTree.tsx`).

Sid's two questions: what happens on a bad instance, and what about values that are only
known from the local proof context mid-theorem?

Bad instances: both tools draw any colouring, since `RBTree` admits one. The difference is
that a Spytial spec can mark what is wrong. In `redRed` the red node under a red node gets
an orange border, from a relational selector. In `unbalancedBlack` the root gets a purple
border, from a Lean predicate (`blackHeight?`): black height is a property of whole paths,
which the predicate computes directly.
The marks use borders and the colours use fills because spytial-core rejects two rules that
set the same property on one atom ("Styles never silently override"), even when one is
meant to refine the other.

Mid-theorem, what works:
- The same marks apply to symbolic trees. In every inspection of `input` its root has
  the orange border: `node red a x (node red b y c)` is the red-red violation
  that `balance` exists to repair.
- Equalities in the context expand symbolic subtrees. In the `node black ..` branch, `ha`
  draws `a`'s constructor and children. In the last example, `hb` draws `b` as a black node,
  where the ProofWidgets presenter would draw a leaf labelled `b`.
- A `Bool` fact about a subtree becomes a tuple, though not on the subtree:
  `hc : c.contains 4 = true` is the triple `(4, c, true)`, drawn as an edge from `4` to
  `true` labelled `contains[c]`. The middle column goes into the label.
- `balance black (...) z d`, which does not reduce while `a` is unknown, draws as a `match`
  node with its four scrutinees. The ProofWidgets presenter throws "not a tree :(" on it
  (`RbTree.lean:131-132`).

Mid-theorem, what doesn't:
- The hypothesis that makes the demo's proof go through draws nothing by default. `h : ¬ ∃ e
  w f, a = node red e w f` is a negation, which produces no tuple
  (`SpytialLean/InContext.lean:23-39`), and Lean's `contradiction` does not instantiate the
  existential, so the red branch, which `h` rules out, draws an ordinary red `a` with no
  warning. The second view draws `h` with a Lean predicate over the negation: `a` gets a blue
  border.
- In the `empty` branch the diagram is identical to the input's: `a` keeps its name as its
  label and `empty` has no fields, so nothing shows that `ha : a = empty` was used.
-/

namespace RbTreeCase

open RBTree RBColour

spytial_spec RBTree [
  attribute a,
  orientation l - RBTree->{t : RBTree | @:t = empty} left below,
  orientation r - RBTree->{t : RBTree | @:t = empty} right below,
  hideAtom RBColour + univ.a + {t : RBTree | @:t = empty},
  atomStyle {t : RBTree | @:(t.color) = red} (fillStyle "#fecaca"),
  atomStyle {t : RBTree | @:(t.color) = black} (fillStyle "#cbd5e1"),
  atomStyle {t : RBTree | @:(t.color) = red && (some u : t.(l + r) | @:(u.color) = red)}
    (borderStyle "#f59e0b" 5)
]

/-! ## A valid tree, built by the demo's own `insert` -/

def valid : RBTree Nat := [5, 2, 8, 1, 9, 3].foldl (fun t k => t.insert k) .empty

#spytial valid

/-! ## Bad instances -/

def redRed : RBTree Nat := node black (node red (node red empty 1 empty) 2 empty) 3 empty

/-- `none` when two paths from the root disagree on the number of black nodes. -/
def blackHeight? : RBTree α → Option Nat
  | empty => some 0
  | node c l _ r => do
    let hl ← blackHeight? l
    let hr ← blackHeight? r
    if hl = hr then some (hl + if c matches black then 1 else 0) else none

def unbalancedBlack : RBTree Nat := node black (node black empty 1 empty) 2 empty

#spytial redRed

#spytial unbalancedBlack with [..,
  atomStyle lean (fun t : RBTree Nat => blackHeight? t matches none) (borderStyle "#7c3aed" 5)
]

/-! ## Mid-theorem: the demo's own example

The statement and case split are the demo's (`RbTree.lean:137-148`), with a named case split
so Spytial can relate `a` to its constructor in each branch. -/

theorem balance_red_right {α : Type} (x y z : α) (a b c d : RBTree α)
    (h : ¬ ∃ e w f, a = node red e w f) :
    balance black (node red a x (node red b y c)) z d =
    node red (node black a x b) y (node black c z d) := by
  let input := node red a x (node red b y c)
  spytial input titled "balance's input"
  spytial input with [..,
    atomStyle lean (fun t : RBTree α => ¬ ∃ e w f, t = node red e w f) (borderStyle "#2563eb" 4)
  ] titled "h, drawn by a Lean predicate: a is not a red node"
  spytial (balance black input z d) titled "balance's output, unreduced"
  cases ha : a with
  | empty =>
    spytial input titled "a = empty"
    simp [balance]
  | node ca la ka ra =>
    cases ca with
    | black =>
      spytial input titled "a is a black node"
      simp [balance]
    | red =>
      spytial input titled "a is red: contradicts h"
      exact False.elim <| h ⟨_, _, _, ha⟩

/-! ## Mid-theorem: a subtree known only from a hypothesis

The ProofWidgets presenter draws `b` as an opaque leaf here, because it reads only the
selected `Expr` (`drawTree?.go`, `RbTree.lean:114-125`). -/

set_option linter.unusedVariables false in
example (k : Nat) (b c : RBTree Nat) (hb : b = node black empty k empty)
    (hc : c.contains 4 = true) : True := by
  spytial (node red b 7 c)
  trivial

end RbTreeCase
