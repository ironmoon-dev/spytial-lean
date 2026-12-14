# Case studies

Six case studies of Spytial, one Lean file each. Builds against upstream `1eaeb14`.

| Case | File | Source |
|---|---|---|
| Diamond confluence | [`DiamondConfluence.lean`](DiamondConfluence.lean) | [Rocq Discourse thread](https://discourse.rocq-prover.org/t/diamond-property-implies-confluence/620) |
| Hasse diagram completeness | [`HasseSweep.lean`](HasseSweep.lean) | [#Equational thread](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/proving.20a.20hasse.20diagrams.20to.20be.20complete.html) |
| Lean-HoG certificates | [`LeanHoG.lean`](LeanHoG.lean) | [Lean-HoG](https://github.com/katjabercic/Lean-HoG) at `5570915` |
| Red-black trees | [`RbTreeProofWidgets.lean`](RbTreeProofWidgets.lean) | ProofWidgets4 v0.0.105, `Demos/RbTree.lean` |
| CLRS max-heap | [`ClrsHeap.lean`](ClrsHeap.lean) | [CLRS-Lean](https://github.com/TankTechnology/CLRS-Lean) at `9352a92`, chapter 6 |
| Spanning tree | [`SpanningTree.lean`](SpanningTree.lean) | [Zulip graph-theory thread](https://leanprover-community.github.io/archive/stream/252551-graph-theory/topic/Every.20connected.20graph.20has.20a.20spanning.20tree.html) |

## Triads

Left to right: the domain's own picture, Spytial with no spec, Spytial with the case's spec. The Spytial panels are from unpatched spytial-lean.

### Diamond confluence
![Diamond confluence](img/DiamondConfluence-triad.png)

### Hasse diagram completeness
![Hasse diagram completeness](img/HasseSweep-triad.png)

### Lean-HoG certificates
![Lean-HoG certificates](img/LeanHoG-triad.png)

### Red-black trees
![Red-black trees](img/RbTreeProofWidgets-triad.png)

### CLRS max-heap
![CLRS max-heap](img/ClrsHeap-triad.png)

### Spanning tree
![Spanning tree](img/SpanningTree-triad.png)

## Patches potentially needed

| Patch | Repo | Change | Case | Status |
|---|---|---|---|---|
| identity-key | spytial-lean | key an atom's type with its arguments reduced, not only its head | Lean-HoG: walk and graph share no vertices | prototype |
| value-leaves | spytial-lean | draw a value with proof fields beside one data field as that field (`Fin` as `3`, not `mk`) | Lean-HoG, CLRS | prototype |
| negative-facts | spytial-lean | draw a negated relational hypothesis as a tuple of the complement relation | Hasse, red-black, spanning tree | prototype |
| predicate-decide | spytial-lean | evaluate a predicate's closed subterms in a proof context | CLRS: a predicate calling `left` selects nothing mid-proof | prototype |
| macro-widget | spytial-lean | show the widget for an inspection a macro expands to | diamond: Sid's drawing macro shows nothing | prototype |
| inferred-edge labels | spytial-core | apply `noLabels` to inferred edges | Lean-HoG | not written |
| labels and attributes | spytial-core | hide an atom's label without hiding its attributes | Lean-HoG | not written |
| proof-blind keys | spytial-lean | key atoms up to their proof arguments | diamond: one value drawn as two boxes | not written |
| compiled evaluation | spytial-lean | evaluate closed computed fields by compilation, not `whnf` | Lean-HoG: computed edge sets hit the recursion limit at 75 edges | not written |

Prototype: written on a local branch, not pushed.
