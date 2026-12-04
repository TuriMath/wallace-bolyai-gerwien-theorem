import Theorems.WallaceBolyaiGerwien.Basic
import Theorems.WallaceBolyaiGerwien.Rigid

/-! # Volume: invariance under rigid motions, additivity for `Tri` sets, rectangles. -/

namespace TuriMath.WallaceBolyaiGerwien.P

open MeasureTheory

theorem volume_isometry (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (U : Set (EuclideanSpace ℝ (Fin 2))) : volume (f '' U) = volume U := by
  have := f.isometry.euclideanHausdorffMeasure_image (d := 2) U
  rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at this

theorem volume_image_rigid {g : Pt → Pt} (hg : B.IsRigidMotion g) (S : Set Pt) :
    volume (g '' S) = volume S := by
  obtain ⟨f, hf⟩ := Equiv.isometry_of_rigid g hg
  have key : ∀ x : Pt, Equiv.e (f (Equiv.e.symm x)) = g x := by
    intro x
    have := hf (Equiv.e.symm x)
    rw [Equiv.e.apply_symm_apply] at this
    rw [this]; simp
  have h1 : g '' S = Equiv.e '' (f '' (Equiv.e.symm '' S)) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f (Equiv.e.symm x), ⟨Equiv.e.symm x, ⟨x, hx, rfl⟩, rfl⟩, key x⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, (key x).symm⟩
  rw [h1, Equiv.volume_image, volume_isometry]
  have := Equiv.volume_image (Equiv.e.symm '' S)
  rwa [Equiv.image_symm'] at this

end TuriMath.WallaceBolyaiGerwien.P
