import Demos.Confluence

/-!
# Diamond implies confluence: the induction that gets stuck

DonaldKellett's Rocq proof from https://discourse.rocq-prover.org/t/diamond-property-implies-confluence/620,
stopped where the post is stuck. Vertices keep the post's names; hypotheses are renamed,
`h` for a single `step` and `p` for a path (`Steps`).
-/

namespace ConfluenceDemo.Steps

variable {α : Type} {step : α → α → Prop}

theorem trans {a b c : α} (pab : Steps step a b) (pbc : Steps step b c) : Steps step a c := by
  induction pab with
  | refl => exact pbc
  | cons h _ ih => exact .cons h (ih pbc)

end ConfluenceDemo.Steps

namespace DiamondConfluenceCase

open ConfluenceDemo

variable {α : Type} {step : α → α → Prop}

theorem confluent_by_first_path (diamond : Diamond step) : Confluent step := by
  intro x z z0 pxz pxz0
  induction pxz generalizing z0 with
  | refl => exact ⟨z0, pxz0, .refl z0⟩
  | @cons x y z hxy pyz ih =>
    cases pxz0 with
    | refl => exact ⟨z, .refl z, .cons hxy pyz⟩
    | @cons _ y0 _ hxy0 py0z0 =>
      obtain ⟨x0, hyx0, hy0x0⟩ := diamond hxy hxy0
      spytial x titled "no spec"
      spytial_spec α [
        edgeStyle step (lineStyle solid) noLabels,
        edgeStyle Steps (lineStyle dashed) noLabels]
      spytial x titled "steps solid, paths dashed"
      spytial_spec α [..,
        orientation step - iden below,
        orientation lean (fun p q : α => Steps step p q) right]
      spytial x titled "the post's stuck context"
      have pyx0 : Steps step y x0 := .cons hyx0 (.refl x0)
      spytial x fyi [ih] titled "ih fires on paths out of y"
      obtain ⟨w, pzw, px0w⟩ := ih pyx0
      spytial x fyi [ih] titled "the fork at y0 stays open"
      obtain ⟨v, pwv, pz0v⟩ := diamond_confluent diamond (.cons hy0x0 px0w) py0z0
      spytial x titled "closed by confluence at y0"
      exact ⟨v, pzw.trans pwv, pz0v⟩

end DiamondConfluenceCase
