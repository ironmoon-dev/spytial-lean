module

public meta import Lean.Widget.UserWidget

namespace SpytialLean

open Lean Widget

/-- The Spytial widget module, rendering relational data as a spatial diagram.
    The JS is built from `widget/src/spytialWidget.tsx` via rollup. -/
@[widget_module]
public meta def SpytialWidget : Widget.Module where
  javascript := include_str ".." / ".lake" / "build" / "js" / "spytialWidget.js"

/-- Lean shows a widget only at a canonical position. Syntax a macro wrote carries its call
    site's range only as synthetic information, so its widget anchors at that range marked
    canonical. -/
public meta def saveWidget (props : Json) (stx : Syntax) : CoreM Unit :=
  savePanelWidgetInfo SpytialWidget.javascriptHash (return props) <|
    if (stx.getPos? (canonicalOnly := true)).isSome then stx else
    match stx.getPos?, stx.getTailPos? with
    | some pos, some tailPos => .node (.synthetic pos tailPos (canonical := true)) nullKind #[]
    | _, _ => stx

end SpytialLean
