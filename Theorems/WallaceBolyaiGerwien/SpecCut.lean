import Theorems.WallaceBolyaiGerwien.Basic

/-! Interface (statements only) of Cut.lean; see PLAN.md.  Not part of the final build. -/

namespace TuriMath.WallaceBolyaiGerwien.P

theorem Tri_of_Poly {X : Set Pt} (h : Poly X) : Tri X := sorry

theorem Tri_inter {X Y : Set Pt} (hX : Tri X) (hY : Tri Y) :
    ∃ Z, Tri Z ∧ Z ⊆ X ∩ Y ∧ interior X ∩ interior Y ⊆ Z := sorry

end TuriMath.WallaceBolyaiGerwien.P
