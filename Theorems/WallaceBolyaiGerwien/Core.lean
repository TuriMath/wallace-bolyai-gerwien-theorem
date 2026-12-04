import Theorems.WallaceBolyaiGerwien.Basic
import Theorems.WallaceBolyaiGerwien.Measure
import Theorems.WallaceBolyaiGerwien.Cong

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


theorem par_diag2 (a e f : Pt) :
    Par a e f = B.triangle a (a + e) (a + e + f) ∪ B.triangle a (a + e + f) (a + f) := by
  ext p; constructor
  · rintro ⟨x, y, h1, h2, h3, h4, h5, h6⟩
    by_cases hxy : y ≤ x
    · left
      exact mem_triangle (s := 1 - x) (t := x - y) (u := y) (by linarith) (by linarith) h3
        (by ring) (by rw [h5]; simp only [Prod.fst_add]; ring)
        (by rw [h6]; simp only [Prod.snd_add]; ring)
    · right
      push Not at hxy
      exact mem_triangle (s := 1 - y) (t := x) (u := y - x) (by linarith) h1 (by linarith)
        (by ring) (by rw [h5]; simp only [Prod.fst_add]; ring)
        (by rw [h6]; simp only [Prod.snd_add]; ring)
  · rintro (⟨s, t, u, hs, ht, hu, h, h1, h2⟩ | ⟨s, t, u, hs, ht, hu, h, h1, h2⟩)
    · refine ⟨t + u, u, by linarith, by linarith, hu, by linarith, ?_, ?_⟩
      · rw [h1]; simp only [Prod.fst_add]
        have : s = 1 - t - u := by linarith
        rw [this]; ring
      · rw [h2]; simp only [Prod.snd_add]
        have : s = 1 - t - u := by linarith
        rw [this]; ring
    · refine ⟨t, t + u, ht, by linarith, by linarith, by linarith, ?_, ?_⟩
      · rw [h1]; simp only [Prod.fst_add]
        have : s = 1 - t - u := by linarith
        rw [this]; ring
      · rw [h2]; simp only [Prod.snd_add]
        have : s = 1 - t - u := by linarith
        rw [this]; ring

theorem par_diag2_good {a e f : Pt} (hc : e.1 * f.2 - f.1 * e.2 ≠ 0) :
    B.cross a (a + e) (a + e + f) ≠ 0 ∧ B.cross a (a + e + f) (a + f) ≠ 0 := by
  have h1 : B.cross a (a + e) (a + e + f) = e.1 * f.2 - f.1 * e.2 := by
    simp only [B.cross, Prod.fst_add, Prod.snd_add]; ring
  have h2 : B.cross a (a + e + f) (a + f) = e.1 * f.2 - f.1 * e.2 := by
    simp only [B.cross, Prod.fst_add, Prod.snd_add]; ring
  rw [h1, h2]; exact ⟨hc, hc⟩

theorem par_diag2_disj {a e f : Pt} (hc : e.1 * f.2 - f.1 * e.2 ≠ 0) :
    Disjoint (interior (B.triangle a (a + e) (a + e + f)))
      (interior (B.triangle a (a + e + f) (a + f))) := by
  have hne : a ≠ a + e + f := by
    intro h
    apply hc
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    have e1 : e.1 = -f.1 := by linarith
    have e2 : e.2 = -f.2 := by linarith
    rw [e1, e2]; ring
  have c1 : B.cross a (a + e + f) (a + e) = -(e.1 * f.2 - f.1 * e.2) := by
    simp only [B.cross, Prod.fst_add, Prod.snd_add]; ring
  have c2 : B.cross a (a + e + f) a = 0 := by
    simp only [B.cross]; ring
  have c3 : B.cross a (a + e + f) (a + e + f) = 0 := by
    simp only [B.cross]; ring
  have c4 : B.cross a (a + e + f) (a + f) = e.1 * f.2 - f.1 * e.2 := by
    simp only [B.cross, Prod.fst_add, Prod.snd_add]; ring
  rcases lt_or_gt_of_ne hc with h | h
  · exact disjoint_triangles_of_cross hne (by rw [c2]) (by rw [c1]; linarith) (by rw [c3])
      (by rw [c2]) (by rw [c3]) (by rw [c4]; linarith)
  · have := disjoint_triangles_of_cross (x := a) (y := a + e + f) (z := a + f) (x' := a)
      (y' := a + e) (z' := a + e + f) hne (by rw [c2]) (by rw [c3]) (by rw [c4]; linarith)
      (by rw [c2]) (by rw [c1]; linarith) (by rw [c3])
    exact this.symm


/-! ## Helpers -/

theorem Tri_tri {a b c : Pt} (h : B.cross a b c ≠ 0) : Tri (B.triangle a b c) :=
  Tri_triangle (x := (a, b, c)) h

theorem triangle_cyc (a b c : Pt) : B.triangle a b c = B.triangle b c a := by
  rw [triangle_swap12, triangle_swap23]

theorem triangle_cyc' (a b c : Pt) : B.triangle a b c = B.triangle c a b := by
  rw [triangle_cyc, triangle_cyc]

theorem cross_cyc' (a b c : Pt) : B.cross c a b = B.cross a b c := by
  rw [cross_cycle, cross_cycle]

theorem Tri_par {a e f : Pt} (hc : e.1 * f.2 - f.1 * e.2 ≠ 0) : Tri (Par a e f) := by
  rw [par_diag1]
  exact Tri_union (Tri_tri (par_diag1_good hc).1) (Tri_tri (par_diag1_good hc).2)
    (par_diag1_disj hc)

theorem iUnion_fin3 (f : Fin 3 → Set Pt) : ⋃ i, f i = f 0 ∪ (f 1 ∪ f 2) := by
  ext p; simp [Fin.exists_fin_succ]

theorem cong_of_pieces {κ : Type} [Fintype κ] (P Q : κ → Set Pt) (g : κ → Pt → Pt)
    (hP : ∀ i, Tri (P i)) (hg : ∀ i, B.IsRigidMotion (g i)) (hQ : ∀ i, Q i = g i '' P i)
    (hdP : ∀ i j, i ≠ j → Disjoint (interior (P i)) (interior (P j)))
    (hdQ : ∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) :
    Cong (⋃ i, P i) (⋃ i, Q i) :=
  Cong.sum P Q (fun k => by rw [hQ k]; exact Cong.of_rigid (hP k) (hg k)) hdP hdQ

theorem cong3 {P0 P1 P2 Q0 Q1 Q2 : Set Pt} {g0 g1 g2 : Pt → Pt}
    (hP0 : Tri P0) (hP1 : Tri P1) (hP2 : Tri P2)
    (hg0 : B.IsRigidMotion g0) (hg1 : B.IsRigidMotion g1) (hg2 : B.IsRigidMotion g2)
    (hQ0 : Q0 = g0 '' P0) (hQ1 : Q1 = g1 '' P1) (hQ2 : Q2 = g2 '' P2)
    (dP01 : Disjoint (interior P0) (interior P1)) (dP02 : Disjoint (interior P0) (interior P2))
    (dP12 : Disjoint (interior P1) (interior P2))
    (dQ01 : Disjoint (interior Q0) (interior Q1)) (dQ02 : Disjoint (interior Q0) (interior Q2))
    (dQ12 : Disjoint (interior Q1) (interior Q2)) :
    Cong (P0 ∪ (P1 ∪ P2)) (Q0 ∪ (Q1 ∪ Q2)) := by
  have := cong_of_pieces (κ := Fin 3) ![P0, P1, P2] ![Q0, Q1, Q2] ![g0, g1, g2]
    (by intro i; fin_cases i <;> simpa) (by intro i; fin_cases i <;> simpa)
    (by intro i; fin_cases i <;> simpa)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simpa | simpa using Disjoint.symm ‹_›)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simpa | simpa using Disjoint.symm ‹_›)
  rwa [iUnion_fin3, iUnion_fin3] at this

theorem disjoint_interior_union2 {A B W : Set Pt} (hA : A ⊆ closure (interior A))
    (hB : B ⊆ closure (interior B)) (hAW : Disjoint (interior A) (interior W))
    (hBW : Disjoint (interior B) (interior W)) : Disjoint (interior (A ∪ B)) (interior W) := by
  have := disjoint_interior_iUnion (κ := Bool) (fun b => if b then A else B)
    (by intro k; cases k <;> simpa) W (by intro k; cases k <;> simpa)
  convert this using 2
  ext p; simp [Set.mem_iUnion, Bool.exists_bool, or_comm]

theorem image_translate_triangle (a b c v : Pt) :
    (fun p => p + v) '' B.triangle a b c = B.triangle (a + v) (b + v) (c + v) := by
  ext p; constructor
  · rintro ⟨q, ⟨s, t, u, hs, ht, hu, h, h1, h2⟩, rfl⟩
    refine ⟨s, t, u, hs, ht, hu, h, ?_, ?_⟩
    · simp only [Prod.fst_add]; linear_combination h1 - v.1 * h
    · simp only [Prod.snd_add]; linear_combination h2 - v.2 * h
  · rintro ⟨s, t, u, hs, ht, hu, h, h1, h2⟩
    refine ⟨p - v, ⟨s, t, u, hs, ht, hu, h, ?_, ?_⟩, by simp⟩
    · simp only [Prod.fst_sub]; simp only [Prod.fst_add] at h1; linear_combination h1 + v.1 * h
    · simp only [Prod.snd_sub]; simp only [Prod.snd_add] at h2; linear_combination h2 + v.2 * h

theorem image_pointRefl_triangle (c a b d : Pt) :
    (fun p => c - p) '' B.triangle a b d = B.triangle (c - a) (c - b) (c - d) := by
  ext p; constructor
  · rintro ⟨q, ⟨s, t, u, hs, ht, hu, h, h1, h2⟩, rfl⟩
    refine ⟨s, t, u, hs, ht, hu, h, ?_, ?_⟩
    · simp only [Prod.fst_sub]; linear_combination (-1) * h1 - c.1 * h
    · simp only [Prod.snd_sub]; linear_combination (-1) * h2 - c.2 * h
  · rintro ⟨s, t, u, hs, ht, hu, h, h1, h2⟩
    refine ⟨c - p, ⟨s, t, u, hs, ht, hu, h, ?_, ?_⟩, by simp⟩
    · simp only [Prod.fst_sub]; simp only [Prod.fst_sub] at h1; linear_combination (-1) * h1 - c.1 * h
    · simp only [Prod.snd_sub]; simp only [Prod.snd_sub] at h2; linear_combination (-1) * h2 - c.2 * h


theorem quad_swap {p q r s o : Pt} {τ t : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht0 : 0 < t)
    (ht1 : t < 1)
    (ho1 : o.1 = (1 - τ) * p.1 + τ * r.1) (ho2 : o.2 = (1 - τ) * p.2 + τ * r.2)
    (hp1 : o.1 = (1 - t) * q.1 + t * s.1) (hp2 : o.2 = (1 - t) * q.2 + t * s.2)
    (g1 : B.cross q p r ≠ 0) (g2 : B.cross s p r ≠ 0) (g3 : B.cross p q s ≠ 0)
    (g4 : B.cross r q s ≠ 0) :
    B.triangle p q r ∪ B.triangle p r s = B.triangle p q s ∪ B.triangle q r s := by
  have S1 := (split_edge g1 hτ0 hτ1 ho1 ho2).2.2.1
  have S2 := (split_edge g2 hτ0 hτ1 ho1 ho2).2.2.1
  have S3 := (split_edge g3 ht0 ht1 hp1 hp2).2.2.1
  have S4 := (split_edge g4 ht0 ht1 hp1 hp2).2.2.1
  have L1 : B.triangle p q r = B.triangle q p r := triangle_swap12 p q r
  have L2 : B.triangle p r s = B.triangle s p r := by
    rw [triangle_swap13, triangle_swap23]
  have R2 : B.triangle q r s = B.triangle r q s := triangle_swap12 q r s
  have e1 : B.triangle q p o = B.triangle p q o := triangle_swap12 q p o
  have e2 : B.triangle q o r = B.triangle r q o := by rw [triangle_swap13, triangle_swap23]
  have e3 : B.triangle s p o = B.triangle p o s := by rw [triangle_swap13, triangle_swap12]
  have e4 : B.triangle s o r = B.triangle r o s := triangle_swap13 s o r
  rw [L1, L2, R2, S1, S2, S3, S4, e1, e2, e3, e4]
  ext x; simp only [Set.mem_union]; tauto


/-! ## Triangle to parallelogram -/

theorem tri_to_par (a e f : Pt) (hc : e.1 * f.2 - f.1 * e.2 ≠ 0) :
    Cong (B.triangle a (a + e) (a + (2 : ℝ) • f)) (Par a e f) := by
  set C : Pt := a + (2 : ℝ) • f with hC
  set M1 : Pt := a + f with hM1
  set M2 : Pt := a + (1 / 2 : ℝ) • e + f with hM2
  have gC : B.cross (a + e) a C ≠ 0 := by
    have : B.cross (a + e) a C = -2 * (e.1 * f.2 - f.1 * e.2) := by
      simp only [hC, B.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [this]; exact mul_ne_zero (by norm_num) hc
  -- first split
  obtain ⟨gA, gB, T1, d1⟩ := split_edge (a := a + e) (b := a) (c := C) (m := M1) gC
    (θ := 1 / 2) (by norm_num) (by norm_num)
    (by simp only [hC, hM1, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [hC, hM1, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)
  have gB' : B.cross M1 (a + e) C ≠ 0 := by
    rw [cross_swap12]; exact neg_ne_zero.2 gB
  obtain ⟨gP1, gP2, T2, d2⟩ := split_edge (a := M1) (b := a + e) (c := C) (m := M2) gB'
    (θ := 1 / 2) (by norm_num) (by norm_num)
    (by simp only [hC, hM1, hM2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [hC, hM1, hM2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)
  -- parallelogram side
  have gU := (par_diag1_good (a := a) hc).2
  obtain ⟨gQ1, gQ2, T3, d3⟩ := split_edge (a := a + e) (b := a + e + f) (c := a + f) (m := M2) gU
    (θ := 1 / 2) (by norm_num) (by norm_num)
    (by simp only [hM2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [hM2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)
  have dd := par_diag1_disj (a := a) hc
  -- the reflected piece
  set c0 : Pt := a + a + e + (2 : ℝ) • f with hc0
  have r1 : c0 - M1 = a + e + f := Prod.ext
    (by simp only [hc0, hM1, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [hc0, hM1, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)
  have r2 : c0 - M2 = M2 := Prod.ext
    (by simp only [hc0, hM2, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [hc0, hM2, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)
  have r3 : c0 - C = a + e := Prod.ext
    (by simp only [hc0, hC, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [hc0, hC, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)
  have himg := image_pointRefl_triangle c0 M1 M2 C
  rw [r1, r2, r3] at himg
  have hsw : B.triangle M1 (a + e) C = B.triangle (a + e) M1 C := triangle_swap12 _ _ _
  have hX : B.triangle a (a + e) C = B.triangle (a + e) a M1 ∪ (B.triangle M1 (a + e) M2 ∪
      B.triangle M1 M2 C) := by
    rw [triangle_swap12 a (a + e) C, T1, ← hsw, T2]
  have hY : Par a e f = B.triangle a (a + e) M1 ∪ (B.triangle (a + e) M2 M1 ∪
      B.triangle (a + e) (a + e + f) M2) := by
    rw [par_diag1, T3, Set.union_comm (B.triangle (a + e) (a + e + f) M2)]
  have hcyc : B.triangle (a + e) M2 M1 = B.triangle M1 (a + e) M2 := by
    rw [triangle_cyc M1 (a + e) M2]
  have hcyc2 : B.triangle (a + e + f) M2 (a + e) = B.triangle (a + e) (a + e + f) M2 :=
    (triangle_cyc (a + e) (a + e + f) M2).symm
  have hQ0 : B.triangle a (a + e) M1 = id '' B.triangle (a + e) a M1 := by
    rw [Set.image_id, triangle_swap12]
  have hQ1 : B.triangle (a + e) M2 M1 = id '' B.triangle M1 (a + e) M2 := by
    rw [Set.image_id, hcyc]
  have hQ2 : B.triangle (a + e) (a + e + f) M2 =
      (fun p => c0 - p) '' B.triangle M1 M2 C := by
    rw [himg, hcyc2]
  have sub1 : B.triangle M1 (a + e) M2 ⊆ B.triangle (a + e) M1 C := by
    rw [← hsw, T2]; exact Set.subset_union_left
  have sub2 : B.triangle M1 M2 C ⊆ B.triangle (a + e) M1 C := by
    rw [← hsw, T2]; exact Set.subset_union_right
  have sub3 : B.triangle (a + e) M2 M1 ⊆ B.triangle (a + e) (a + e + f) M1 := by
    rw [T3]; exact Set.subset_union_right
  have sub4 : B.triangle (a + e) (a + e + f) M2 ⊆ B.triangle (a + e) (a + e + f) M1 := by
    rw [T3]; exact Set.subset_union_left
  have := cong3 (P0 := B.triangle (a + e) a M1) (P1 := B.triangle M1 (a + e) M2)
    (P2 := B.triangle M1 M2 C) (Q0 := B.triangle a (a + e) M1) (Q1 := B.triangle (a + e) M2 M1)
    (Q2 := B.triangle (a + e) (a + e + f) M2) (g0 := id) (g1 := id) (g2 := fun p => c0 - p)
    (Tri_tri gA) (Tri_tri gP1) (Tri_tri gP2) rigid_id rigid_id (rigid_pointRefl c0)
    hQ0 hQ1 hQ2
    (d1.mono_right (interior_mono sub1)) (d1.mono_right (interior_mono sub2)) d2
    (dd.mono_right (interior_mono sub3)) (dd.mono_right (interior_mono sub4)) d3.symm
  rw [hX, hY]
  exact this


/-! ## Parallelogram shear -/

theorem shear_core (a e f : Pt) (l : ℝ) (h0 : 0 < l) (h1 : l < 1)
    (hc : e.1 * f.2 - f.1 * e.2 ≠ 0) : Cong (Par a e (f + l • e)) (Par (a + l • e) e f) := by
  have hc' : e.1 * (f + l • e).2 - (f + l • e).1 * e.2 ≠ 0 := by
    have : e.1 * (f + l • e).2 - (f + l • e).1 * e.2 = e.1 * f.2 - f.1 * e.2 := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; exact hc
  set f' : Pt := f + l • e with hf'
  set b : Pt := a + l • e with hb
  set F : Pt := a + f' with hF
  set G : Pt := a + e + f' with hG
  set H : Pt := b + e with hH
  have hG1 : b + e + f = G := Prod.ext
    (by simp only [hb, hG, hf', Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [hb, hG, hf', Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)
  have hF1 : b + f = F := Prod.ext
    (by simp only [hb, hF, hf', Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [hb, hF, hf', Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)
  have hFe : F + e = G := Prod.ext
    (by simp only [hG, hF, Prod.fst_add]; ring)
    (by simp only [hG, hF, Prod.snd_add]; ring)
  -- decomposition of the source parallelogram
  have gD := (par_diag1_good (a := a) hc')
  have dd := par_diag1_disj (a := a) hc'
  have gD1 : B.cross F a (a + e) ≠ 0 := by rw [cross_cyc']; exact gD.1
  obtain ⟨gDa, gM, T1, d1⟩ := split_edge (a := F) (b := a) (c := a + e) (m := b) gD1
    (θ := l) h0 h1
    (by simp only [hb, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [hb, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)
  -- decomposition of the target parallelogram
  have P2eq : Par b e f = B.triangle b H G ∪ B.triangle b G F := by
    rw [par_diag2, hG1, hF1]
  have gE : B.cross b H G ≠ 0 := by
    have : B.cross b H G = e.1 * f.2 - f.1 * e.2 := by
      simp only [hH, hG, hb, hf', B.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; exact hc
  have gE' : B.cross G b H ≠ 0 := by rw [cross_cyc']; exact gE
  have dd2 : Disjoint (interior (B.triangle b H G)) (interior (B.triangle b G F)) := by
    have := par_diag2_disj (a := b) hc
    rw [hG1, hF1] at this
    exact this
  obtain ⟨gM2, gDa2, T2, d2⟩ := split_edge (a := G) (b := b) (c := H) (m := a + e) gE'
    (θ := 1 - l) (by linarith) (by linarith)
    (by simp only [hb, hH, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [hb, hH, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)
  -- quad swap
  have h2l : (2 : ℝ) - l ≠ 0 := by linarith
  have gq1 : B.cross b F (a + e) ≠ 0 := by
    have : B.cross b F (a + e) = -(1 - l) * (e.1 * f.2 - f.1 * e.2) := by
      simp only [hb, hF, hf', B.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; exact mul_ne_zero (by linarith) hc
  have gq2 : B.cross G F (a + e) ≠ 0 := by
    have : B.cross G F (a + e) = e.1 * f.2 - f.1 * e.2 := by
      simp only [hG, hF, hf', B.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; exact hc
  have gq3 : B.cross F b G ≠ 0 := by
    have : B.cross F b G = e.1 * f.2 - f.1 * e.2 := by
      simp only [hG, hF, hb, hf', B.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; exact hc
  have gq4 : B.cross (a + e) b G ≠ 0 := by
    have : B.cross (a + e) b G = (l - 1) * (e.1 * f.2 - f.1 * e.2) := by
      simp only [hG, hb, hf', B.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; exact mul_ne_zero (by linarith) hc
  have hQS := quad_swap (p := F) (q := b) (r := a + e) (s := G)
    (o := (1 - 1 / (2 - l)) • F + (1 / (2 - l)) • (a + e)) (τ := 1 / (2 - l))
    (t := (1 - l) / (2 - l)) (by apply div_pos <;> linarith)
    (by rw [div_lt_one (by linarith)]; linarith) (by apply div_pos <;> linarith)
    (by rw [div_lt_one (by linarith)]; linarith)
    (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul])
    (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul])
    (by
      simp only [hG, hF, hb, hf', Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp; ring)
    (by
      simp only [hG, hF, hb, hf', Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp; ring)
    gq1 gq2 gq3 gq4
  have hN : B.triangle (a + e) G F = B.triangle F (a + e) G := triangle_cyc' _ _ _
  have hM'' : B.triangle G b (a + e) = B.triangle b (a + e) G := triangle_cyc _ _ _
  have hN'' : B.triangle b G F = B.triangle F b G := triangle_cyc' _ _ _
  have hMN : B.triangle F b (a + e) ∪ B.triangle (a + e) G F =
      B.triangle G b (a + e) ∪ B.triangle b G F := by
    rw [hN, hQS, hM'', hN'', Set.union_comm]
  have hX : Par a e f' = B.triangle F a b ∪ (B.triangle F b (a + e) ∪ B.triangle (a + e) G F) := by
    rw [par_diag1, triangle_cyc' a (a + e) F, T1, Set.union_assoc]
  have hY : Par b e f = B.triangle G (a + e) H ∪ (B.triangle F b (a + e) ∪
      B.triangle (a + e) G F) := by
    rw [P2eq, triangle_cyc' b H G, T2, hMN]
    ext x; simp only [Set.mem_union]; tauto
  have himg := image_translate_triangle F a b e
  rw [hFe] at himg
  have hQ0 : B.triangle G (a + e) H = (fun p => p + e) '' B.triangle F a b := himg.symm
  have subD : B.triangle F a b ⊆ B.triangle a (a + e) F := by
    rw [triangle_cyc' a (a + e) F, T1]; exact Set.subset_union_left
  have subM : B.triangle F b (a + e) ⊆ B.triangle a (a + e) F := by
    rw [triangle_cyc' a (a + e) F, T1]; exact Set.subset_union_right
  have subDa : B.triangle G (a + e) H ⊆ B.triangle b H G := by
    rw [triangle_cyc' b H G, T2]; exact Set.subset_union_right
  have gN'' : B.cross b G F ≠ 0 := by
    have := cross_cyc' b G F
    rw [← this]; exact gq3
  have dN : Disjoint (interior (B.triangle b G F)) (interior (B.triangle G (a + e) H)) :=
    (dd2.mono_left (interior_mono subDa)).symm
  have dU := disjoint_interior_union2 (triangle_subset_closure_interior gM2)
    (triangle_subset_closure_interior gN'') d2 dN
  rw [← hMN] at dU
  have dP12 : Disjoint (interior (B.triangle F b (a + e))) (interior (B.triangle (a + e) G F)) :=
    dd.mono_left (interior_mono subM)
  have := cong3 (P0 := B.triangle F a b) (P1 := B.triangle F b (a + e))
    (P2 := B.triangle (a + e) G F) (Q0 := B.triangle G (a + e) H)
    (Q1 := B.triangle F b (a + e)) (Q2 := B.triangle (a + e) G F)
    (g0 := fun p => p + e) (g1 := id) (g2 := id)
    (Tri_tri gDa) (Tri_tri gM) (Tri_tri gD.2) (rigid_translate e) rigid_id rigid_id
    hQ0 (by simp) (by simp)
    d1 (dd.mono_left (interior_mono subD)) dP12
    (dU.symm.mono_right (interior_mono Set.subset_union_left))
    (dU.symm.mono_right (interior_mono Set.subset_union_right)) dP12
  rw [hX, hY]
  exact this


/-! ## Shear by an arbitrary real -/

theorem cong_par_translate {a e f : Pt} (v : Pt) (hc : e.1 * f.2 - f.1 * e.2 ≠ 0) :
    Cong (Par a e f) (Par (a + v) e f) := by
  rw [par_add]; exact Cong.of_rigid (Tri_par hc) (rigid_translate v)

theorem cr_shear (e f : Pt) (t : ℝ) :
    e.1 * (f + t • e).2 - (f + t • e).1 * e.2 = e.1 * f.2 - f.1 * e.2 := by
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Shearing a parallelogram along the side `e` by `l` preserves it up to `Cong`. -/
def SH (l : ℝ) : Prop :=
  ∀ a e f : Pt, e.1 * f.2 - f.1 * e.2 ≠ 0 → Cong (Par a e (f + l • e)) (Par a e f)

theorem SH_unit {l : ℝ} (h0 : 0 < l) (h1 : l < 1) : SH l := by
  intro a e f hc
  have h := shear_core a e f l h0 h1 hc
  have h2 := (cong_par_translate (a := a) (e := e) (f := f) (l • e) hc).symm
  exact h.trans h2

theorem SH_zero : SH 0 := by
  intro a e f hc
  have : f + (0 : ℝ) • e = f := by simp
  rw [this]; exact Cong.refl (Tri_par hc)

theorem SH_add {l m : ℝ} (hl : SH l) (hm : SH m) : SH (l + m) := by
  intro a e f hc
  have hc2 : e.1 * (f + m • e).2 - (f + m • e).1 * e.2 ≠ 0 := by rw [cr_shear]; exact hc
  have h1 := hl a e (f + m • e) hc2
  have h2 := hm a e f hc
  have : f + (l + m) • e = f + m • e + l • e := Prod.ext
    (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)
  rw [this]; exact h1.trans h2

theorem SH_neg {l : ℝ} (hl : SH l) : SH (-l) := by
  intro a e f hc
  have hc' : e.1 * (f + (-l) • e).2 - (f + (-l) • e).1 * e.2 ≠ 0 := by rw [cr_shear]; exact hc
  have h1 := hl a e (f + (-l) • e) hc'
  have : f + (-l) • e + l • e = f := Prod.ext
    (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)
  rw [this] at h1; exact h1.symm

theorem SH_nat {m : ℝ} (hm : SH m) (n : ℕ) : SH (n * m) := by
  induction n with
  | zero => simpa using SH_zero
  | succ n ih =>
    have : ((n + 1 : ℕ) : ℝ) * m = n * m + m := by push_cast; ring
    rw [this]; exact SH_add ih hm

theorem SH_pos {l : ℝ} (hl : 0 < l) : SH l := by
  set n : ℕ := ⌈l⌉₊ + 1 with hn
  have hn1 : l < n := by
    have := Nat.le_ceil l
    rw [hn]; push_cast; linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hu : SH (l / n) := SH_unit (div_pos hl hnpos) (by rw [div_lt_one hnpos]; exact hn1)
  have := SH_nat hu n
  have e : (n : ℝ) * (l / n) = l := by field_simp
  rwa [e] at this

theorem SH_all (l : ℝ) : SH l := by
  rcases lt_trichotomy l 0 with h | h | h
  · have := SH_neg (SH_pos (neg_pos.2 h)); simpa using this
  · rw [h]; exact SH_zero
  · exact SH_pos h

/-- Shearing along the other side. -/
theorem shear_f {a e f : Pt} (m : ℝ) (hc : e.1 * f.2 - f.1 * e.2 ≠ 0) :
    Cong (Par a (e + m • f) f) (Par a e f) := by
  rw [par_swap a (e + m • f) f, par_swap a e f]
  have hc' : f.1 * e.2 - e.1 * f.2 ≠ 0 := by
    intro h; apply hc; linarith
  exact SH_all m a f e hc'


/-! ## Parallelogram to rectangle -/

theorem par_pos1 (a e f : Pt) (α : ℝ) (hα : e.1 * f.2 - f.1 * e.2 = α) (hpos : 0 < α)
    (he2 : e.2 ≠ 0) : Cong (Par a e f) (Par a (α, 0) (0, 1)) := by
  have hc : e.1 * f.2 - f.1 * e.2 ≠ 0 := by rw [hα]; exact hpos.ne'
  set l : ℝ := (1 - f.2) / e.2 with hl
  set f1 : Pt := f + l • e with hf1
  have hf1_2 : f1.2 = 1 := by
    simp only [hf1, hl, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring
  have hc1 : e.1 * f1.2 - f1.1 * e.2 = α := by rw [hf1, cr_shear]; exact hα
  have hc1' : e.1 * f1.2 - f1.1 * e.2 ≠ 0 := by rw [hc1]; exact hpos.ne'
  have stepA : Cong (Par a e f1) (Par a e f) := SH_all l a e f hc
  set e' : Pt := e + (-e.2) • f1 with he'
  have he'eq : e' = (α, 0) := by
    refine Prod.ext ?_ ?_
    · simp only [he', Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [hf1_2] at hc1; linarith
    · simp only [he', Prod.snd_add, Prod.smul_snd, smul_eq_mul, hf1_2]; ring
  have stepB : Cong (Par a e' f1) (Par a e f1) := shear_f (-e.2) hc1'
  have hc2 : e'.1 * f1.2 - f1.1 * e'.2 ≠ 0 := by
    rw [he'eq]; simp only [hf1_2]; simpa using hpos.ne'
  set ν : ℝ := -f1.1 / α with hν
  have stepC : Cong (Par a e' (f1 + ν • e')) (Par a e' f1) := SH_all ν a e' f1 hc2
  have hf2 : f1 + ν • e' = (0, 1) := by
    rw [he'eq]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hν]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hf1_2]; ring
  rw [hf2, he'eq] at stepC
  rw [he'eq] at stepB
  exact stepA.symm.trans (stepB.symm.trans stepC.symm)

theorem par_pos (a e f : Pt) (α : ℝ) (hα : e.1 * f.2 - f.1 * e.2 = α) (hpos : 0 < α) :
    Cong (Par a e f) (Par a (α, 0) (0, 1)) := by
  by_cases he2 : e.2 = 0
  · have hf2 : f.2 ≠ 0 := by
      intro h; rw [he2, h] at hα; linarith
    have hc : e.1 * f.2 - f.1 * e.2 ≠ 0 := by rw [hα]; exact hpos.ne'
    have h1 : Cong (Par a (e + (1 : ℝ) • f) f) (Par a e f) := shear_f 1 hc
    have hα' : (e + (1 : ℝ) • f).1 * f.2 - f.1 * (e + (1 : ℝ) • f).2 = α := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [← hα]; ring
    have hne : (e + (1 : ℝ) • f).2 ≠ 0 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, he2]; simpa using hf2
    exact h1.symm.trans (par_pos1 a _ f α hα' hpos hne)
  · exact par_pos1 a e f α hα hpos he2

theorem rect_eq_par {α : ℝ} (hα : 0 < α) : Rect α = Par 0 (α, 0) (0, 1) := by
  ext p; constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨p.1 / α, p.2, by positivity, ?_, h3, h4, ?_, ?_⟩
    · rw [div_le_one hα]; exact h2
    · simp only [Prod.fst_zero]; field_simp; ring
    · simp only [Prod.snd_zero]; ring
  · rintro ⟨x, y, hx0, hx1, hy0, hy1, e1, e2⟩
    simp only [Prod.fst_zero, Prod.snd_zero] at e1 e2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [e1]; nlinarith
    · rw [e1]; nlinarith
    · rw [e2]; linarith
    · rw [e2]; linarith

theorem par_to_rect (a e f : Pt) (α : ℝ) (hα : e.1 * f.2 - f.1 * e.2 = α) (hpos : 0 < α) :
    Cong (Par a e f) (Rect α) := by
  refine (par_pos a e f α hα hpos).trans ?_
  have hc : (α, (0 : ℝ)).1 * ((0 : ℝ), (1 : ℝ)).2 - ((0 : ℝ), (1 : ℝ)).1 * (α, (0 : ℝ)).2 ≠ 0 := by
    simpa using hpos.ne'
  have := cong_par_translate (a := 0) (e := (α, (0 : ℝ))) (f := ((0 : ℝ), (1 : ℝ))) a hc
  rw [zero_add] at this
  rw [rect_eq_par hpos]
  exact this.symm


/-! ## Triangles are congruent to rectangles -/

theorem tri_to_rect (x : T3) (hx : Good x) : ∃ α : ℝ, 0 < α ∧ Cong (tri x) (Rect α) := by
  obtain ⟨a, b, c⟩ := x
  have hx' : B.cross a b c ≠ 0 := hx
  set e : Pt := b - a with he
  set f : Pt := (1 / 2 : ℝ) • (c - a) with hf
  have hcr : e.1 * f.2 - f.1 * e.2 = (1 / 2) * B.cross a b c := by
    simp only [he, hf, B.cross, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  have hne : e.1 * f.2 - f.1 * e.2 ≠ 0 := by
    rw [hcr]; exact mul_ne_zero (by norm_num) hx'
  have hb : a + e = b := by simp [he]
  have hc : a + (2 : ℝ) • f = c := Prod.ext
    (by simp only [hf, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring)
    (by simp only [hf, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring)
  have h := tri_to_par a e f hne
  rw [hb, hc] at h
  show ∃ α : ℝ, 0 < α ∧ Cong (B.triangle a b c) (Rect α)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨-(e.1 * f.2 - f.1 * e.2), by linarith, ?_⟩
    refine h.trans ?_
    rw [par_swap]
    exact par_to_rect a f e _ (by ring) (by linarith)
  · exact ⟨_, hpos, h.trans (par_to_rect a e f _ rfl hpos)⟩

theorem cong_union2 {X1 X2 Y1 Y2 : Set Pt} (h1 : Cong X1 Y1) (h2 : Cong X2 Y2)
    (dX : Disjoint (interior X1) (interior X2)) (dY : Disjoint (interior Y1) (interior Y2)) :
    Cong (X1 ∪ X2) (Y1 ∪ Y2) := by
  have := Cong.sum (κ := Bool) (fun b => if b then X1 else X2) (fun b => if b then Y1 else Y2)
    (by intro k; cases k <;> simpa)
    (by intro k l hkl; cases k <;> cases l <;> simp_all [dX.symm])
    (by intro k l hkl; cases k <;> cases l <;> simp_all [dY.symm])
  convert this using 1 <;> (ext p; simp [Set.mem_iUnion, Bool.exists_bool, or_comm])

theorem rect_union {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    Rect a ∪ (fun p : Pt => p + (a, 0)) '' Rect α = Rect (a + α) := by
  ext p; constructor
  · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩)
    · exact ⟨⟨h1, by linarith⟩, h3, h4⟩
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add] <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    by_cases hp : p.1 ≤ a
    · exact Or.inl ⟨⟨h1, hp⟩, h3, h4⟩
    · right
      push Not at hp
      refine ⟨p - (a, 0), ⟨⟨?_, ?_⟩, ?_, ?_⟩, by simp⟩ <;> simp only [Prod.fst_sub, Prod.snd_sub] <;>
        linarith

theorem rect_disj {a α : ℝ} :
    Disjoint (interior (Rect a)) (interior ((fun p : Pt => p + (a, 0)) '' Rect α)) := by
  have hu : ((1 : ℝ), (0 : ℝ)) ≠ (0 : Pt) := by simp
  refine (disjoint_interior_of_sides hu (-a) (X := (fun p : Pt => p + (a, 0)) '' Rect α)
    (Y := Rect a) ?_ ?_).symm
  · rintro p ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    simp only [aff, Set.mem_ofPred_eq, Prod.fst_add]; linarith
  · rintro p ⟨⟨h1, h2⟩, h3, h4⟩
    simp only [aff, Set.mem_ofPred_eq]; linarith

theorem core {X : Set Pt} (hX : Tri X) (hne : X.Nonempty) :
    ∃ a : ℝ, 0 < a ∧ Cong X (Rect a) := by
  classical
  obtain ⟨ι, _, T, hg, hd, rfl⟩ := hX
  have key : ∀ s : Finset ι, s.Nonempty →
      ∃ a : ℝ, 0 < a ∧ Cong (⋃ i ∈ s, tri (T i)) (Rect a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro h; exact absurd h (by simp)
    | insert j s hj ih =>
      intro _
      rw [Finset.set_biUnion_insert]
      obtain ⟨α, hα, hcj⟩ := tri_to_rect (T j) (hg j)
      by_cases hs : s.Nonempty
      · obtain ⟨a', ha', hcs⟩ := ih hs
        refine ⟨a' + α, by linarith, ?_⟩
        have hRα : Tri (Rect α) := hcj.right_Tri
        have hcj' : Cong (tri (T j)) ((fun p : Pt => p + (a', 0)) '' Rect α) :=
          hcj.trans (Cong.of_rigid hRα (rigid_translate (a', 0)))
        have hdis : Disjoint (interior (tri (T j))) (interior (⋃ i ∈ s, tri (T i))) := by
          have : (⋃ i ∈ s, tri (T i)) = ⋃ i : {i // i ∈ s}, tri (T i.1) := by
            ext p; simp
          rw [this]
          refine (disjoint_interior_iUnion (fun i : {i // i ∈ s} => tri (T i.1))
            (fun i => triangle_subset_closure_interior (hg i.1)) (tri (T j)) ?_).symm
          intro i
          exact hd i.1 j (by rintro h; exact hj (h ▸ i.2))
        have hc := cong_union2 hcj' hcs (by
          exact (hdis)) (by
          exact (rect_disj (a := a') (α := α)).symm)
        have e := rect_union ha' hα
        rw [Set.union_comm] at e
        rw [e] at hc
        exact hc
      · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
        subst this
        rw [show (⋃ i ∈ (∅ : Finset ι), tri (T i)) = ∅ by simp, Set.union_empty]
        exact ⟨α, hα, hcj⟩
  have hne' : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨p, hp⟩ := hne
    obtain ⟨i, _⟩ := Set.mem_iUnion.1 hp
    exact ⟨i, Finset.mem_univ i⟩
  obtain ⟨a, ha, h⟩ := key Finset.univ hne'
  refine ⟨a, ha, ?_⟩
  simpa using h

end TuriMath.WallaceBolyaiGerwien.P
