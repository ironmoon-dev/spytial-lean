import SpytialLean

/-!
# Hasse diagram completeness: Mario Carneiro's frontier sweep on the cube

Source: #Equational, "proving a hasse diagrams to be complete" (Carneiro and Breitner,
2024-10-19), https://leanprover-community.github.io/archive/stream/458659-Equational/topic/proving.20a.20hasse.20diagrams.20to.20be.20complete.html.
The thread has no Lean. This file encodes Mario's 00:22 message.

Line numbers are `SpytialLean/` at upstream `1eaeb14`.

- `#spytial marioRow8`: row 8 of Mario's trace, where `1 !> 6` is asserted.
- `#spytial invalidRow7`: the state Mario calls invalid, where `1 !> 6` is never asserted, so
  there is no red edge. Its "2 spec warnings" are `src` and `dst` resolving to nothing: with
  no `Fact.nonImp` in the value, the data has no `src` or `dst` relation, not even an empty one.
- `#spytial marioDone`: the end of the sweep, with every asserted fact.
- `nonImp_propagates`, first view: the hypotheses of the propagation rule. `hxy : ¬ imp x y`
  is listed under Local context but draws no edge, since a negated proposition gives no tuple
  (`InContext.lean:23-39`, `:47`; `≠` at `TypeShape.lean:93`).
- Second view, `fyi [trans]`: Aesop derives `imp x y`, so the context is inconsistent. The
  widget shows the conflict `trans, hxa, hby, hxy, hab` and five counterfactual previews, one
  per omitted hypothesis, not a diagram of this context (`Command.lean:504-506`). It opens on
  `nvm [trans]`, the first view's drawing; `nvm [hxy]` adds `x ⇒ b`, `a ⇒ y`, `x ⇒ y`.
- Third view: `hxy` drawn by a Lean predicate over the negation. `observing [NotImp imp]`,
  with `def NotImp imp p q := ¬ imp p q`, puts the same tuple in the data as a relation.

What doesn't work:
- The theorem's context is contradictory (`trans hxa (trans hab hby)` refutes `hxy`), and the
  first and third views draw it with no warning: without `fyi`, local `∀` hypotheses are
  never applied (`Context.lean:130-140`). What to show here is Sid's open
  sidprasad/spytial-lean#124.
- Theorem mode adds nothing for the cube itself: the data are closed and finite, so command
  mode draws them. It would matter for a proof of the sweep over arbitrary diagrams, where
  most facts are non-implications (37 of the cube's 64 ordered pairs).
- The spec checker warns on names that resolve at render:
  - `lo`, `hi`, `src`, `dst` at the `inferredEdge` lines. The scope walk queues a field
    type's head constant only (`SelectorElab.lean:116`, `TypeShape.lean:217-219`), so
    `List Fact` reaches `List` and never `Fact`.
  - `imp` at `spytial_spec L`. The tactic checks against the scope of `L` alone
    (`Command.lean:133`), which is empty for a type variable (`Command.lean:33`). A view's
    `with` is checked against the context (`Command.lean:412`) and does not warn.
-/

namespace HasseSweepCase

inductive Law where
  | l0 | l1 | l2 | l3 | l4 | l5 | l6 | l7
  deriving DecidableEq, Repr

open Law

def Law.all : List Law := [l0, l1, l2, l3, l4, l5, l6, l7]

def Law.bits : Law → Nat
  | l0 => 0 | l1 => 1 | l2 => 2 | l3 => 3 | l4 => 4 | l5 => 5 | l6 => 6 | l7 => 7

/-- Number of set bits: the cube's level. -/
def Law.rank : Law → Nat
  | l0 => 0 | l1 | l2 | l4 => 1 | l3 | l5 | l6 => 2 | l7 => 3

def Law.implies (a b : Law) : Bool := a.bits &&& b.bits == a.bits

/-- `hi` sits directly above `lo` in the Hasse diagram. -/
def Law.covers (lo hi : Law) : Bool :=
  let between m := m != lo && m != hi && lo.implies m && m.implies hi
  lo != hi && lo.implies hi && !Law.all.any between

inductive Fact where
  /-- Mario's `hi > lo`: `lo` implies `hi`. -/
  | imp (lo hi : Law)
  /-- Mario's `src !> dst`: `src` does not imply `dst`. -/
  | nonImp (src dst : Law)
  deriving DecidableEq, Repr

/-- `a` implies `b` by a chain of asserted implications. -/
def derivesImp (facts : List Fact) (a b : Law) : Bool :=
  go Law.all.length [a]
where
  go : Nat → List Law → Bool
    | 0, seen => seen.contains b
    | n + 1, seen =>
      seen.contains b || go n (seen ++ Law.all.filter fun m =>
        !seen.contains m && seen.any fun s => facts.contains (.imp s m))

/-- From `x !> y`: anything `x` implies does not imply anything that implies `y`. -/
def derivesNonImp (facts : List Fact) (a b : Law) : Bool :=
  facts.any fun
    | .nonImp x y => derivesImp facts x a && derivesImp facts b y
    | .imp .. => false

def complete (facts : List Fact) : Bool :=
  Law.all.all fun a => Law.all.all fun b =>
    if a.implies b then derivesImp facts a b else derivesNonImp facts a b

/-- One state of the sweep. `laws` is there so every law is drawn, not only the frontier. -/
structure Frontier where
  laws : List Law := Law.all
  upper : List Law
  lower : List Law
  facts : List Fact
  deriving Inhabited

/-- The facts asserted when `a` leaves the lower set. -/
def assertLeaving (upper : List Law) (a : Law) : List Fact :=
  upper.map fun b => if a.implies b then .imp a b else .nonImp a b

/-- Run the sweep over a sequence of `(U, L)` pairs, accumulating facts. -/
def sweep : List (List Law × List Law) → List Frontier
  | [] => []
  | (u, l) :: rest => go ⟨Law.all, u, l, []⟩ rest
where
  go (s : Frontier) : List (List Law × List Law) → List Frontier
    | [] => [s]
    | (u, l) :: rest =>
      let leaving := s.lower.filter (!l.contains ·)
      s :: go ⟨Law.all, u, l, s.facts ++ leaving.flatMap (assertLeaving s.upper)⟩ rest

/-- Mario's 00:22 trace, the `(U, L)` columns. -/
def marioTrace : List (List Law × List Law) := [
  ([l0], [l0]), ([l1], [l0]), ([l1, l2], [l0]), ([l1, l2, l4], [l0]),
  ([l1, l2, l4], [l1, l2, l4]), ([l3, l4], [l1, l2, l4]), ([l3, l5], [l1, l2, l4]),
  ([l3, l5, l6], [l1, l2, l4]), ([l3, l5, l6], [l2, l4]), ([l3, l5, l6], [l2, l5]),
  ([l3, l5, l6], [l3, l5, l6]), ([l7], [l3, l5, l6]), ([l7], [l7])]

/-- The same sweep through the state Mario calls invalid, `U = {3, 5}`, `L = {2, 4}`. -/
def invalidTrace : List (List Law × List Law) := marioTrace.set 7 ([l3, l5], [l2, l4])

def finalFacts (trace : List (List Law × List Law)) : List Fact :=
  ((sweep trace).getLast?.map (·.facts)).getD []

/-- The rule reproduces the facts Mario lists at 00:22, in his order. -/
example : finalFacts marioTrace = [
    .imp l0 l1, .imp l0 l2, .imp l0 l4,
    .imp l1 l3, .imp l1 l5, .nonImp l1 l6,
    .nonImp l4 l3, .imp l4 l5, .imp l4 l6,
    .imp l2 l3, .nonImp l2 l5, .imp l2 l6,
    .imp l3 l7, .imp l5 l7, .imp l6 l7] := by decide

example : complete (finalFacts marioTrace) = true := by decide

/-- Passing through `U = {3, 5}`, `L = {2, 4}`: `l1` leaves `L` before `l6` enters `U`. -/
example : complete (finalFacts invalidTrace) = false := by decide
example : (finalFacts invalidTrace).contains (.nonImp l1 l6) = false := by decide

/-- Mario's `!>` read as the negation of his `>`. -/
def Fact.negationReading : Fact → Fact
  | .nonImp a b => .nonImp b a
  | f => f

example : complete ((finalFacts marioTrace).map Fact.negationReading) = false := by decide

/-! ## Drawing a frontier -/

spytial_spec Frontier [
  hideAtom Frontier + List + Fact,
  orientation lean (fun lo hi : Law => lo.covers hi) above,
  align lean (fun a b : Law => a != b && a.rank == b.rank) horizontal,
  inferredEdge hasse lean (fun lo hi : Law => lo.covers hi) (lineStyle "#cbd5e1" solid),
  inferredEdge proved ~lo.hi (lineStyle "#16a34a" solid 2),
  inferredEdge refuted ~src.dst (lineStyle "#dc2626" dashed 2),
  atomStyle inspectedRoot.upper.*tail.head (fillStyle "#fde68a"),
  atomStyle inspectedRoot.lower.*tail.head (borderStyle "#2563eb" 3)
]

/-- Mario's row 8: `l1` has just left `L` while `l6 ∈ U`, asserting `1 !> 6`. -/
def marioRow8 : Frontier := (sweep marioTrace)[8]!

/-- The invalid state: `l1` has left `L` while `U = {3, 5}`, so `1 !> 6` is never asserted. -/
def invalidRow7 : Frontier := (sweep invalidTrace)[7]!

def marioDone : Frontier := (sweep marioTrace).getLast!

#spytial marioRow8
#spytial invalidRow7
#spytial marioDone

/-! ## Theorem mode: the propagation rule over an abstract order

`derivesNonImp` is this lemma, run on the cube. -/

theorem nonImp_propagates {L : Type} (imp : L → L → Prop)
    (trans : ∀ {a b c}, imp a b → imp b c → imp a c)
    {x y a b : L} (hxa : imp x a) (hby : imp b y) (hxy : ¬ imp x y) : ¬ imp a b := by
  spytial_spec L [hideAtom univ - L, orientation imp below]
  intro hab
  spytial a titled "x ⇒ a ⇒ b ⇒ y beside x ⇏ y"
  spytial a fyi [trans] titled "With trans as a forward rule"
  spytial a with [.., inferredEdge notImp lean (fun p q : L => ¬ imp p q)
      (lineStyle "#dc2626" dashed 2)]
    titled "x ⇏ y, drawn by a Lean predicate over the negation"
  exact hxy (trans hxa (trans hab hby))

end HasseSweepCase
