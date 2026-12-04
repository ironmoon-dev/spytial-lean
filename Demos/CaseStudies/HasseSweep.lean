import SpytialLean

/-!
# Certifying a Hasse diagram complete: Mario's frontier sweep on the cube

Source: #Equational, "proving a hasse diagrams to be complete" (Carneiro and Breitner,
2024-10-19), https://leanprover-community.github.io/archive/stream/458659-Equational/topic/proving.20a.20hasse.20diagrams.20to.20be.20complete.html.
The thread has no Lean; everything below is my encoding of Mario's 00:22 message.

The diagram is the cube: law `i` implies law `j` iff the bits of `i` are a subset of the
bits of `j`, so `l0` (strongest) is at the bottom and `l7` (weakest) at the top. Mario's
sweep moves an upper antichain `U` and a lower antichain `L` up the diagram. When a law `a`
leaves `L`, he asserts one base fact against each `b ∈ U`: `b > a` if `a` implies `b`, else
`a !> b`. The claim is that the asserted facts, closed under transitivity, decide every
pair of laws.

Lean settles the claim for the cube (the `decide` examples): the rule reproduces Mario's
facts in his order, they are complete, and the run through the state he calls invalid
misses `1 !> 6`. His notation is mixed: `a > b` means `b` implies `a`, but `a !> b` means `a`
does not imply `b`. Read as the negation of `>`, his facts are not complete.

What works:
- One spec draws every row: laws are atoms, the layering is a Lean predicate
  (`Law.covers`), `U` and `L` are relational selectors on the root, and asserted facts become
  edges by joining a `Fact`'s two fields (`~lo.hi`, `~src.dst`).
- `invalidRow7` has no red edge, and its view carries "2 spec warnings": no `nonImp` fact
  exists yet, so `src` and `dst` match nothing. The missing `1 !> 6` is visible twice.

What doesn't:
- Non-implications exist in the picture only because they are data here (`Fact.nonImp`).
  As hypotheses they draw nothing by default: a negated proposition produces no tuple
  (`SpytialLean/InContext.lean:23-39`). In `nonImp_propagates`, `hxy : ¬ imp x y` is listed
  under Local context and absent from the first view; the third view draws it with a Lean
  predicate over the negation, which the context proves. In the cube, 37 of the 64 ordered
  pairs of laws are non-implications.
- Inside a proof by contradiction the context is inconsistent by design. With `fyi [trans]`
  Aesop derives `imp x y`, and Spytial shows the conflict instead of a diagram. Without
  `fyi`, local `∀` hypotheses are never applied (`SpytialLean/Context.lean:130-140`).
- Theorem mode adds nothing for the cube itself: the data are closed and finite, so
  command mode draws them. It would matter for a proof of the sweep over arbitrary diagrams,
  where the facts are mostly negative (above).
- The spec checker does not look inside `List`'s type parameter, so `lo`, `hi`, `src` and
  `dst` warn as unknown names at the `inferredEdge` lines. They resolve at render.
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

/-- Ground truth: `a` implies `b`. -/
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

/-- Mario writes `1 !> 6` beside `3 > 1`. Read `!>` as the negation of `>`, `1 !> 6` would
say `l6` does not imply `l1`, and the same facts are not complete. Only the reading
"`src` does not imply `dst`" makes his trace complete. -/
def Fact.negationReading : Fact → Fact
  | .nonImp a b => .nonImp b a
  | f => f

example : complete ((finalFacts marioTrace).map Fact.negationReading) = false := by decide

/-! ## Drawing a frontier

Each law is one atom. Grey edges are the Hasse diagram, laid out bottom to top. `U` is
filled, `L` has a thick border. Green edges are asserted implications, red dashed edges
asserted non-implications. -/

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

`derivesNonImp` above is this lemma, run on the cube. Here the order is arbitrary, so the
only data are the hypotheses. -/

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
