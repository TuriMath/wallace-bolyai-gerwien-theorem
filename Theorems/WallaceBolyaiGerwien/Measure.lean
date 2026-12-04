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
  rw [Equiv.image_symm'] at this
  exact this.symm

theorem volume_Rect {a : ℝ} (ha : 0 ≤ a) : volume (Rect a) = ENNReal.ofReal a := by
  rw [Rect, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc]

theorem Tri.volume_diff_interior {X : Set Pt} (h : Tri X) : volume (X \ interior X) = 0 := by
  obtain ⟨ι, _, T, _, _, rfl⟩ := h
  refine measure_mono_null (t := ⋃ i, frontier (tri (T i))) ?_ (measure_iUnion_null fun i => ?_)
  · rintro p ⟨hp, hpi⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    have hc : IsClosed (tri (T i)) := isClosed_triangle _ _ _
    rw [frontier, hc.closure_eq]
    refine ⟨hi, fun hint => hpi ?_⟩
    exact interior_mono (Set.subset_iUnion (fun i => tri (T i)) i) hint
  · exact Convex.addHaar_frontier (μ := volume) (convex_triangle (T i).1 (T i).2.1 (T i).2.2)

theorem Tri.volume_eq_interior {X : Set Pt} (h : Tri X) : volume X = volume (interior X) := by
  apply le_antisymm
  · calc volume X ≤ volume (interior X ∪ (X \ interior X)) := by
          apply measure_mono; intro p hp
          by_cases hi : p ∈ interior X
          · exact Or.inl hi
          · exact Or.inr ⟨hp, hi⟩
      _ ≤ volume (interior X) + volume (X \ interior X) := measure_union_le _ _
      _ = volume (interior X) := by rw [h.volume_diff_interior, add_zero]
  · exact measure_mono interior_subset

theorem volume_iUnion_Tri {κ : Type} [Fintype κ] (X : κ → Set Pt) (h : ∀ k, Tri (X k))
    (hd : ∀ k l, k ≠ l → Disjoint (interior (X k)) (interior (X l))) :
    volume (⋃ k, X k) = ∑ k, volume (X k) := by
  apply le_antisymm
  · exact measure_iUnion_fintype_le _ _
  · calc ∑ k, volume (X k) = ∑ k, volume (interior (X k)) :=
          Finset.sum_congr rfl fun k _ => (h k).volume_eq_interior
      _ = volume (⋃ k, interior (X k)) := by
          rw [measure_iUnion (fun k l hkl => hd k l hkl) (fun k => isOpen_interior.measurableSet),
            tsum_fintype]
      _ ≤ volume (⋃ k, X k) :=
          measure_mono (Set.iUnion_mono fun k => interior_subset)

end TuriMath.WallaceBolyaiGerwien.P
