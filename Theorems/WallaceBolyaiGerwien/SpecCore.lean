import Theorems.WallaceBolyaiGerwien.Basic
import Theorems.WallaceBolyaiGerwien.SpecCong

/-! Interface (statement only) of Core.lean; see PLAN.md.  Not part of the final build. -/

namespace TuriMath.WallaceBolyaiGerwien.P

theorem core {X : Set Pt} (hX : Tri X) (hne : X.Nonempty) : ∃ a : ℝ, 0 < a ∧ Cong X (Rect a) :=
  sorry

end TuriMath.WallaceBolyaiGerwien.P
