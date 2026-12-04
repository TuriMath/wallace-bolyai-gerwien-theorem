import Theorems.WallaceBolyaiGerwien.Basic

/-! Interface (statements only) of Rigid.lean / Measure.lean; see PLAN.md.  Not part of the final build. -/

namespace TuriMath.WallaceBolyaiGerwien.P

open MeasureTheory

theorem rigid_id : B.IsRigidMotion id := sorry

theorem rigid_comp {g h : Pt → Pt} (hg : B.IsRigidMotion g) (hh : B.IsRigidMotion h) :
    B.IsRigidMotion (g ∘ h) := sorry

theorem rigid_symm {g : Pt → Pt} (hg : B.IsRigidMotion g) :
    ∃ g' : Pt → Pt, B.IsRigidMotion g' ∧ (∀ x, g' (g x) = x) ∧ (∀ x, g (g' x) = x) := sorry

theorem rigid_translate (v : Pt) : B.IsRigidMotion (fun p => p + v) := sorry

theorem rigid_pointRefl (c : Pt) : B.IsRigidMotion (fun p => c - p) := sorry

theorem interior_image_rigid {g : Pt → Pt} (hg : B.IsRigidMotion g) (S : Set Pt) :
    interior (g '' S) = g '' interior S := sorry

theorem Tri_image {X : Set Pt} {g : Pt → Pt} (hX : Tri X) (hg : B.IsRigidMotion g) :
    Tri (g '' X) := sorry

theorem volume_image_rigid {g : Pt → Pt} (hg : B.IsRigidMotion g) (S : Set Pt) :
    volume (g '' S) = volume S := sorry

theorem volume_iUnion_Tri {κ : Type} [Fintype κ] (X : κ → Set Pt) (h : ∀ k, Tri (X k))
    (hd : ∀ k l, k ≠ l → Disjoint (interior (X k)) (interior (X l))) :
    volume (⋃ k, X k) = ∑ k, volume (X k) := sorry

theorem volume_Rect {a : ℝ} (ha : 0 ≤ a) : volume (Rect a) = ENNReal.ofReal a := sorry

end TuriMath.WallaceBolyaiGerwien.P
