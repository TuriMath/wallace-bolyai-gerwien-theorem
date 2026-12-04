import Theorems.WallaceBolyaiGerwien.Basic
import Theorems.WallaceBolyaiGerwien.SpecRM
import Theorems.WallaceBolyaiGerwien.SpecCong

/-!
# Core: every non-empty `Tri` set is `Cong` to a rectangle `Rect a`, `0 < a`.
-/

namespace TuriMath.WallaceBolyaiGerwien.P

open MeasureTheory

/-- The parallelogram `{a + x e + y f | x, y ∈ [0,1]}`. -/
def Par (a e f : Pt) : Set Pt :=
  {p | ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
    p.1 = a.1 + x * e.1 + y * f.1 ∧ p.2 = a.2 + x * e.2 + y * f.2}

theorem par_swap (a e f : Pt) : Par a e f = Par a f e := by
  ext p; constructor
  · rintro ⟨x, y, h1, h2, h3, h4, h5, h6⟩
    exact ⟨y, x, h3, h4, h1, h2, by rw [h5]; ring, by rw [h6]; ring⟩
  · rintro ⟨x, y, h1, h2, h3, h4, h5, h6⟩
    exact ⟨y, x, h3, h4, h1, h2, by rw [h5]; ring, by rw [h6]; ring⟩

theorem par_add (a e f v : Pt) : Par (a + v) e f = (fun p => p + v) '' Par a e f := by
  ext p; constructor
  · rintro ⟨x, y, h1, h2, h3, h4, h5, h6⟩
    refine ⟨p - v, ⟨x, y, h1, h2, h3, h4, ?_, ?_⟩, by simp⟩
    · simp only [Prod.fst_sub]; rw [h5]; simp only [Prod.fst_add]; ring
    · simp only [Prod.snd_sub]; rw [h6]; simp only [Prod.snd_add]; ring
  · rintro ⟨q, ⟨x, y, h1, h2, h3, h4, h5, h6⟩, rfl⟩
    refine ⟨x, y, h1, h2, h3, h4, ?_, ?_⟩
    · dsimp only; simp only [Prod.fst_add]; rw [h5]; ring
    · dsimp only; simp only [Prod.snd_add]; rw [h6]; ring

/-- cross product of two vectors -/
theorem cross_vec (a e f : Pt) : B.cross a (a + e) (a + f) = e.1 * f.2 - f.1 * e.2 := by
  simp only [B.cross, Prod.fst_add, Prod.snd_add]; ring

theorem par_diag1 (a e f : Pt) :
    Par a e f = B.triangle a (a + e) (a + f) ∪ B.triangle (a + e) (a + e + f) (a + f) := by
  ext p; constructor
  · rintro ⟨x, y, h1, h2, h3, h4, h5, h6⟩
    by_cases hxy : x + y ≤ 1
    · left
      exact mem_triangle (s := 1 - x - y) (t := x) (u := y) (by linarith) h1 h3 (by ring)
        (by rw [h5]; simp only [Prod.fst_add]; ring) (by rw [h6]; simp only [Prod.snd_add]; ring)
    · right
      push Not at hxy
      exact mem_triangle (s := 1 - y) (t := x + y - 1) (u := 1 - x) (by linarith) (by linarith)
        (by linarith) (by ring)
        (by rw [h5]; simp only [Prod.fst_add]; ring) (by rw [h6]; simp only [Prod.snd_add]; ring)
  · rintro (⟨s, t, u, hs, ht, hu, h, h1, h2⟩ | ⟨s, t, u, hs, ht, hu, h, h1, h2⟩)
    · refine ⟨t, u, ht, by linarith, hu, by linarith, ?_, ?_⟩
      · rw [h1]; simp only [Prod.fst_add]
        have : s = 1 - t - u := by linarith
        rw [this]; ring
      · rw [h2]; simp only [Prod.snd_add]
        have : s = 1 - t - u := by linarith
        rw [this]; ring
    · refine ⟨s + t, t + u, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
      · rw [h1]; simp only [Prod.fst_add]
        have : s = 1 - t - u := by linarith
        rw [this]; ring
      · rw [h2]; simp only [Prod.snd_add]
        have : s = 1 - t - u := by linarith
        rw [this]; ring

theorem par_diag1_good {a e f : Pt} (hc : e.1 * f.2 - f.1 * e.2 ≠ 0) :
    B.cross a (a + e) (a + f) ≠ 0 ∧ B.cross (a + e) (a + e + f) (a + f) ≠ 0 := by
  have h2 : B.cross (a + e) (a + e + f) (a + f) = e.1 * f.2 - f.1 * e.2 := by
    simp only [B.cross, Prod.fst_add, Prod.snd_add]; ring
  rw [cross_vec, h2]; exact ⟨hc, hc⟩

theorem par_diag1_disj {a e f : Pt} (hc : e.1 * f.2 - f.1 * e.2 ≠ 0) :
    Disjoint (interior (B.triangle a (a + e) (a + f)))
      (interior (B.triangle (a + e) (a + e + f) (a + f))) := by
  have hne : a + e ≠ a + f := by
    intro h
    apply hc
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    have e1 : e.1 = f.1 := by linarith
    have e2 : e.2 = f.2 := by linarith
    rw [e1, e2]; ring
  have c1 : B.cross (a + e) (a + f) a = e.1 * f.2 - f.1 * e.2 := by
    simp only [B.cross, Prod.fst_add, Prod.snd_add]; ring
  have c2 : B.cross (a + e) (a + f) (a + e) = 0 := by
    simp only [B.cross]; ring
  have c3 : B.cross (a + e) (a + f) (a + f) = 0 := by
    simp only [B.cross]; ring
  have c4 : B.cross (a + e) (a + f) (a + e + f) = -(e.1 * f.2 - f.1 * e.2) := by
    simp only [B.cross, Prod.fst_add, Prod.snd_add]; ring
  rcases lt_or_gt_of_ne hc with h | h
  · exact (disjoint_triangles_of_cross hne (by rw [c2]) (by rw [c4]; linarith) (by rw [c3])
      (by rw [c1]; linarith) (by rw [c2]) (by rw [c3])).symm
  · exact disjoint_triangles_of_cross hne (by rw [c1]; linarith) (by rw [c2]) (by rw [c3])
      (by rw [c2]) (by rw [c4]; linarith) (by rw [c3])

end TuriMath.WallaceBolyaiGerwien.P
