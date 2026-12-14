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

## Patches

Each patch is one commit on `1eaeb14`, on a branch of this fork, with a test that fails before it and passes after.

| Patch | Change | Case |
|---|---|---|
| [identity-key](https://github.com/ironmoon-dev/spytial-lean/commits/patch/identity-key) | key an atom's type up to definitional equality, not by its spelling after `whnf` | Lean-HoG: the walk's vertices (`Fin petersen.vertexSize`) and the graph's (`Fin 10`) are separate atoms, 15 for 10 vertices |
| [proof-blind keys](https://github.com/ironmoon-dev/spytial-lean/commits/patch/proof-blind-keys) | key open terms with their proof arguments erased | Diamond: inspecting `diamond_confluent` with `fyi [ih, hstrip]` draws one `Classical.choose` witness as two boxes, whose terms differ only in a proof argument |
| [macro-widget](https://github.com/ironmoon-dev/spytial-lean/commits/patch/macro-widget) | show the widget of an inspection that a macro expands to | Diamond: `Demos/Confluence.lean`'s drawing macro shows no widget |

## Open question

In the Lean-HoG case, Spytial draws a `Fin` vertex as `mk` with `val: 3`. Labelling it by its value would break reification, which since 294a5c6 decodes a `Fin` from an `mk` atom with a `val` field. If lean#133 lands, reification reads constructors from membership relations instead of labels. Would you take a label-only change then?

## Inferred-edge labels

No directive hides an inferred edge's label: the renderer draws it whatever `showLabel` says (spytial-core #298). The Lean-HoG file names its edges `" "`, which draws an empty label. The directive lookup matches names as substrings (`layoutinstance.ts:3268`), so a spec can hold only one blank name, and `""` listed first restyles every other inferred edge.
