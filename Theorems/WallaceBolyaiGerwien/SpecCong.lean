import Theorems.WallaceBolyaiGerwien.Basic

/-! Interface (statements only) of Cong.lean; see PLAN.md.  Not part of the final build. -/

namespace TuriMath.WallaceBolyaiGerwien.P

theorem Cong.left_Tri {X Y : Set Pt} (h : Cong X Y) : Tri X := sorry

theorem Cong.right_Tri {X Y : Set Pt} (h : Cong X Y) : Tri Y := sorry

theorem Cong.symm {X Y : Set Pt} (h : Cong X Y) : Cong Y X := sorry

theorem Cong.trans {X Y Z : Set Pt} (h1 : Cong X Y) (h2 : Cong Y Z) : Cong X Z := sorry

theorem Cong.of_rigid {X : Set Pt} {g : Pt → Pt} (hX : Tri X) (hg : B.IsRigidMotion g) :
    Cong X (g '' X) := sorry

theorem Cong.refl {X : Set Pt} (hX : Tri X) : Cong X X := sorry

/-- Sums of congruences over a finite family; both sides have pairwise disjoint interiors. -/
theorem Cong.sum {κ : Type} [Fintype κ] (X Y : κ → Set Pt) (h : ∀ k, Cong (X k) (Y k))
    (hX : ∀ k l, k ≠ l → Disjoint (interior (X k)) (interior (X l)))
    (hY : ∀ k l, k ≠ l → Disjoint (interior (Y k)) (interior (Y l))) :
    Cong (⋃ k, X k) (⋃ k, Y k) := sorry

end TuriMath.WallaceBolyaiGerwien.P
