import Theorems.WallaceBolyaiGerwien.Basic
import Theorems.WallaceBolyaiGerwien.Cong
import Theorems.WallaceBolyaiGerwien.SpecCore
import Theorems.WallaceBolyaiGerwien.SpecCut
import Theorems.WallaceBolyaiGerwien.SpecRM

/-!
# Wallace–Bolyai–Gerwien: assembly of the proof.
See PLAN.md.  Statement B is proved in `ℝ × ℝ`, then transferred to A by `equiv`.
-/

namespace TuriMath.WallaceBolyaiGerwien.P

open MeasureTheory

theorem Poly_of_IsPolygon {X : Set Pt} (h : B.IsPolygon X) : Poly X := by
  obtain ⟨n, a, b, c, hn, hc, rfl⟩ := h
  exact ⟨Fin n, inferInstance, fun i => (a i, b i, c i), fun i => hc i, rfl⟩

theorem Nonempty_of_IsPolygon {X : Set Pt} (h : B.IsPolygon X) : X.Nonempty := by
  obtain ⟨n, a, b, c, hn, hc, rfl⟩ := h
  exact ⟨a ⟨0, hn⟩, Set.mem_iUnion.2 ⟨⟨0, hn⟩, left_mem_triangle _ _ _⟩⟩

theorem isPolygon_of_Tri {X : Set Pt} (h : Tri X) (hne : X.Nonempty) : B.IsPolygon X := by
  obtain ⟨ι, inst, T, hg, _, rfl⟩ := h
  have hι : Nonempty ι := by
    obtain ⟨p, hp⟩ := hne
    obtain ⟨i, _⟩ := Set.mem_iUnion.1 hp
    exact ⟨i⟩
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => (T (e.symm j)).1, fun j => (T (e.symm j)).2.1,
    fun j => (T (e.symm j)).2.2, Fintype.card_pos, fun j => hg _, ?_⟩
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e i, by simpa [tri] using hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨e.symm j, hj⟩

theorem volume_eq_of_SC {S S' : Set Pt} (h : B.ScissorsCongruent S S') : volume S = volume S' := by
  obtain ⟨k, Ps, Qs, ⟨hPs, hPeq, hPd⟩, ⟨hQs, hQeq, hQd⟩, hf⟩ := h
  have hTP : ∀ i, Tri (Ps i) := fun i => Tri_of_Poly (Poly_of_IsPolygon (hPs i))
  have hTQ : ∀ i, Tri (Qs i) := fun i => Tri_of_Poly (Poly_of_IsPolygon (hQs i))
  rw [hPeq, hQeq, volume_iUnion_Tri Ps hTP hPd, volume_iUnion_Tri Qs hTQ hQd]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨f, hf1, hf2⟩ := hf i
  rw [hf2, volume_image_rigid hf1]

theorem Cong.volume_eq {X Y : Set Pt} (h : Cong X Y) : volume X = volume Y := by
  obtain ⟨ι, _, P, Q, hP, hQ, rfl, rfl, dP, dQ, hg⟩ := h
  rw [volume_iUnion_Tri P hP dP, volume_iUnion_Tri Q hQ dQ]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨f, hf1, hf2⟩ := hg i
  rw [hf2, volume_image_rigid hf1]

theorem SC_of_Cong {X Y : Set Pt} (h : Cong X Y) : B.ScissorsCongruent X Y := by
  classical
  obtain ⟨ι, _, P, Q, hP, hQ, hX, hY, dP, dQ, hg⟩ := h
  let ι' := {i : ι // (P i).Nonempty}
  let e : ι' ≃ Fin (Fintype.card ι') := Fintype.equivFin ι'
  have hQne : ∀ i, (P i).Nonempty → (Q i).Nonempty := by
    intro i ⟨x, hx⟩
    obtain ⟨g, _, hg2⟩ := hg i
    exact ⟨g x, by rw [hg2]; exact ⟨x, hx, rfl⟩⟩
  refine ⟨Fintype.card ι', fun j => P (e.symm j).1, fun j => Q (e.symm j).1,
    ⟨fun j => isPolygon_of_Tri (hP _) (e.symm j).2, ?_, ?_⟩,
    ⟨fun j => isPolygon_of_Tri (hQ _) (hQne _ (e.symm j).2), ?_, ?_⟩, fun j => hg _⟩
  · ext x
    simp only [hX, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e ⟨i, ⟨x, hi⟩⟩, by simpa using hi⟩
    · rintro ⟨j, hj⟩
      exact ⟨_, hj⟩
  · intro i j hij
    exact dP _ _ (fun h => hij (e.symm.injective (Subtype.ext h)))
  · ext x
    simp only [hY, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      have hne : (P i).Nonempty := by
        obtain ⟨g, _, hg2⟩ := hg i
        rw [hg2] at hi
        obtain ⟨y, hy, _⟩ := hi
        exact ⟨y, hy⟩
      exact ⟨e ⟨i, hne⟩, by simpa using hi⟩
    · rintro ⟨j, hj⟩
      exact ⟨_, hj⟩
  · intro i j hij
    exact dQ _ _ (fun h => hij (e.symm.injective (Subtype.ext h)))

theorem mainB : B.Statement := by
  intro S S' hS hS'
  constructor
  · exact volume_eq_of_SC
  · intro hv
    have hTS : Tri S := Tri_of_Poly (Poly_of_IsPolygon hS)
    have hTS' : Tri S' := Tri_of_Poly (Poly_of_IsPolygon hS')
    obtain ⟨a, ha, h1⟩ := core hTS (Nonempty_of_IsPolygon hS)
    obtain ⟨a', ha', h2⟩ := core hTS' (Nonempty_of_IsPolygon hS')
    have e1 : volume S = ENNReal.ofReal a := by rw [h1.volume_eq, volume_Rect ha.le]
    have e2 : volume S' = ENNReal.ofReal a' := by rw [h2.volume_eq, volume_Rect ha'.le]
    have haa : a = a' := by
      have := (ENNReal.ofReal_eq_ofReal_iff ha.le ha'.le).1 (e1.symm.trans (hv.trans e2))
      exact this
    subst haa
    exact SC_of_Cong (h1.trans h2.symm)

end TuriMath.WallaceBolyaiGerwien.P

theorem TuriMath.WallaceBolyaiGerwien.main : TuriMath.WallaceBolyaiGerwien.A.Statement :=
  TuriMath.WallaceBolyaiGerwien.equiv.2 TuriMath.WallaceBolyaiGerwien.P.mainB
