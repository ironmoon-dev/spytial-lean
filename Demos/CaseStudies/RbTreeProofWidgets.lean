import SpytialLean
import ProofWidgets.Demos.RbTree

/-!
# ProofWidgets' red-black tree demo, drawn by Spytial

Source: `ProofWidgets/Demos/RbTree.lean` in ProofWidgets4 v0.0.105, imported unchanged.
- First view: a valid tree, built by the demo's own `insert`.
- Second view: two bad instances, a red-red violation marked by a relational selector and unequal
  black heights marked by a Lean predicate.
- Third view: the demo's `balance_red_right` mid-proof, with the negated hypothesis `h` drawn
  through a Lean predicate. In the red branch, `fyi` gives Aesop `h` as a rule, so the view is
  the conflict between `h` and `ha`, with one preview, `nvm [ha]`.
- Fourth view: a subtree known only from a hypothesis.

What didn't work (line numbers are spytial-lean `1eaeb14`):
- `h` gives no tuple. The tactic simp-normalises facts (`SpytialLean/Command.lean:372`,
  `SpytialLean/Context.lean:97-101`), so `h` is kept as
  `∀ a_1 a_2 x, ¬a = node red a_1 a_2 x`, and a `∀` names no relation
  (`SpytialLean/InContext.lean:48`, `SpytialLean/TypeShape.lean:79`). Aesop's forward rules
  are the `fyi` terms (`SpytialLean/Context.lean:130-140`); without the `fyi` it finds no
  contradiction, and the red branch draws an ordinary red `a`.
- The `empty` branch draws the same atoms and relations as the input view.
  `labelRefinedLocals` labels the refined `empty` atom `a`
  (`SpytialLean/InContext.lean:139-153`), so the spec's three `@:t = empty` tests miss it.
  Sid's open lean#133 adds constructor relations that hold whatever the label (its
  `SpytialTests/InContextTest.lean:133-141`, for `List_cons`) and keeps `@:` textual. After it,
  rewriting the three tests to `RBTree_empty` should fix this view (inferred, not run).
-/


namespace RbTreeCase

open RBTree RBColour

-- Marks use borders because spytial-core rejects two rules setting one property on an atom.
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

The demo's statement and case split, with the split named (`ha`) so Spytial can relate `a` to
its constructor in each branch. -/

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
      spytial input fyi [fun e w f he => h ⟨e, w, f, he⟩] titled "a is red: contradicts h"
      exact False.elim <| h ⟨_, _, _, ha⟩

/-! ## Mid-theorem: a subtree known only from a hypothesis -/

set_option linter.unusedVariables false in
example (k : Nat) (b c : RBTree Nat) (hb : b = node black empty k empty)
    (hc : c.contains 4 = true) : True := by
  spytial (node red b 7 c)
  trivial

end RbTreeCase
