import Mathlib
import Theorems.WallaceBolyaiGerwien.B
import Theorems.WallaceBolyaiGerwien.Equiv

/-!
# Proof infrastructure (see PLAN.md): definitions and elementary triangle geometry in `ℝ × ℝ`.
-/

namespace TuriMath.WallaceBolyaiGerwien.P

open MeasureTheory

abbrev Pt := ℝ × ℝ

/-- Triple of vertices. -/
abbrev T3 := Pt × Pt × Pt

/-- The closed triangle of a vertex triple. -/
def tri (x : T3) : Set Pt := B.triangle x.1 x.2.1 x.2.2

/-- A vertex triple is a non-degenerate triangle. -/
def Good (x : T3) : Prop := B.cross x.1 x.2.1 x.2.2 ≠ 0

/-- `X` is a finite union of non-degenerate triangles with pairwise disjoint interiors (possibly none). -/
def Tri (X : Set Pt) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → T3), (∀ i, Good (T i)) ∧
    (∀ i j, i ≠ j → Disjoint (interior (tri (T i))) (interior (tri (T j)))) ∧ X = ⋃ i, tri (T i)

/-- `X` is a finite union of non-degenerate triangles (overlaps allowed, possibly none). -/
def Poly (X : Set Pt) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → T3), (∀ i, Good (T i)) ∧ X = ⋃ i, tri (T i)

/-- Generalised scissors congruence between `Tri` sets (pieces may be empty). -/
def Cong (X Y : Set Pt) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (P Q : ι → Set Pt), (∀ i, Tri (P i)) ∧ (∀ i, Tri (Q i)) ∧
    X = ⋃ i, P i ∧ Y = ⋃ i, Q i ∧
    (∀ i j, i ≠ j → Disjoint (interior (P i)) (interior (P j))) ∧
    (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
    ∀ i, ∃ g, B.IsRigidMotion g ∧ Q i = g '' P i

/-- The rectangle `[0,a] × [0,1]`. -/
def Rect (a : ℝ) : Set Pt := Set.Icc (0 : ℝ) a ×ˢ Set.Icc (0 : ℝ) 1

/-! ## Elementary facts on `B.triangle` -/

theorem mem_triangle {a b c p : Pt} {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h : s + t + u = 1) (h1 : p.1 = s * a.1 + t * b.1 + u * c.1)
    (h2 : p.2 = s * a.2 + t * b.2 + u * c.2) : p ∈ B.triangle a b c :=
  ⟨s, t, u, hs, ht, hu, h, h1, h2⟩

theorem left_mem_triangle (a b c : Pt) : a ∈ B.triangle a b c :=
  mem_triangle (s := 1) (t := 0) (u := 0) (by norm_num) le_rfl le_rfl (by norm_num) (by simp) (by simp)

theorem mid_mem_triangle (a b c : Pt) : b ∈ B.triangle a b c :=
  mem_triangle (s := 0) (t := 1) (u := 0) le_rfl (by norm_num) le_rfl (by norm_num) (by simp) (by simp)

theorem right_mem_triangle (a b c : Pt) : c ∈ B.triangle a b c :=
  mem_triangle (s := 0) (t := 0) (u := 1) le_rfl le_rfl (by norm_num) (by norm_num) (by simp) (by simp)

theorem triangle_swap12 (a b c : Pt) : B.triangle a b c = B.triangle b a c := by
  ext p; constructor
  · rintro ⟨s, t, u, hs, ht, hu, h, h1, h2⟩
    exact ⟨t, s, u, ht, hs, hu, by linarith, by rw [h1]; ring, by rw [h2]; ring⟩
  · rintro ⟨s, t, u, hs, ht, hu, h, h1, h2⟩
    exact ⟨t, s, u, ht, hs, hu, by linarith, by rw [h1]; ring, by rw [h2]; ring⟩

theorem triangle_swap23 (a b c : Pt) : B.triangle a b c = B.triangle a c b := by
  ext p; constructor
  · rintro ⟨s, t, u, hs, ht, hu, h, h1, h2⟩
    exact ⟨s, u, t, hs, hu, ht, by linarith, by rw [h1]; ring, by rw [h2]; ring⟩
  · rintro ⟨s, t, u, hs, ht, hu, h, h1, h2⟩
    exact ⟨s, u, t, hs, hu, ht, by linarith, by rw [h1]; ring, by rw [h2]; ring⟩

theorem triangle_swap13 (a b c : Pt) : B.triangle a b c = B.triangle c b a := by
  rw [triangle_swap12, triangle_swap23, triangle_swap12]

theorem cross_swap12 (a b c : Pt) : B.cross b a c = - B.cross a b c := by
  simp only [B.cross]; ring

theorem cross_swap23 (a b c : Pt) : B.cross a c b = - B.cross a b c := by
  simp only [B.cross]; ring

theorem cross_cycle (a b c : Pt) : B.cross b c a = B.cross a b c := by
  simp only [B.cross]; ring

theorem convex_triangle (a b c : Pt) : Convex ℝ (B.triangle a b c) := by
  rw [Equiv.triangle_eq_hull]; exact convex_convexHull ℝ _

theorem isCompact_triangle (a b c : Pt) : IsCompact (B.triangle a b c) := by
  rw [Equiv.triangle_eq_hull]
  exact (Set.toFinite ({a, b, c} : Set Pt)).isCompact_convexHull ℝ

theorem isClosed_triangle (a b c : Pt) : IsClosed (B.triangle a b c) :=
  (isCompact_triangle a b c).isClosed

theorem triangle_subset_of_mem {S : Set Pt} (hS : Convex ℝ S) {a b c : Pt}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : B.triangle a b c ⊆ S := by
  rw [Equiv.triangle_eq_hull]
  apply convexHull_min _ hS
  intro p hp
  rcases hp with rfl | rfl | rfl <;> assumption


/-! ## Affine functionals and half-planes -/

/-- The affine functional `p ↦ u.1 * p.1 + u.2 * p.2 + w`. -/
def aff (u : Pt) (w : ℝ) (p : Pt) : ℝ := u.1 * p.1 + u.2 * p.2 + w

theorem aff_comb (u : Pt) (w : ℝ) {a b c p : Pt} {s t r : ℝ} (h : s + t + r = 1)
    (h1 : p.1 = s * a.1 + t * b.1 + r * c.1) (h2 : p.2 = s * a.2 + t * b.2 + r * c.2) :
    aff u w p = s * aff u w a + t * aff u w b + r * aff u w c := by
  simp only [aff, h1, h2]
  linear_combination (-w) * h

theorem triangle_aff_nonneg (u : Pt) (w : ℝ) {a b c : Pt} (ha : 0 ≤ aff u w a) (hb : 0 ≤ aff u w b)
    (hc : 0 ≤ aff u w c) : B.triangle a b c ⊆ {p | 0 ≤ aff u w p} := by
  rintro p ⟨s, t, r, hs, ht, hr, h, h1, h2⟩
  show 0 ≤ aff u w p
  rw [aff_comb u w h h1 h2]
  positivity

theorem triangle_aff_nonpos (u : Pt) (w : ℝ) {a b c : Pt} (ha : aff u w a ≤ 0) (hb : aff u w b ≤ 0)
    (hc : aff u w c ≤ 0) : B.triangle a b c ⊆ {p | aff u w p ≤ 0} := by
  rintro p ⟨s, t, r, hs, ht, hr, h, h1, h2⟩
  show aff u w p ≤ 0
  rw [aff_comb u w h h1 h2]
  have := mul_nonpos_of_nonneg_of_nonpos hs ha
  have := mul_nonpos_of_nonneg_of_nonpos ht hb
  have := mul_nonpos_of_nonneg_of_nonpos hr hc
  linarith


theorem sq_pos_of_ne_zero {u : Pt} (hu : u ≠ 0) : 0 < u.1 ^ 2 + u.2 ^ 2 := by
  by_contra h
  apply hu
  have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  exact Prod.ext h1 h2

theorem interior_nonneg_pos {u : Pt} (hu : u ≠ 0) (w : ℝ) {A : Set Pt}
    (hA : A ⊆ {p | 0 ≤ aff u w p}) {p : Pt} (hp : p ∈ interior A) : 0 < aff u w p := by
  by_contra h
  push Not at h
  have hnh : A ∈ nhds p := mem_interior_iff_mem_nhds.1 hp
  have hc : Continuous fun t : ℝ => p - t • u := by fun_prop
  have ht : Filter.Tendsto (fun t : ℝ => p - t • u) (nhds 0) (nhds p) := by
    simpa using hc.tendsto 0
  have hev := ht.eventually hnh
  obtain ⟨t, htA, htpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  have h1 := hA htA
  have hpos := sq_pos_of_ne_zero hu
  simp only [Set.mem_ofPred_eq, aff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h1 h
  have : 0 < t * (u.1 ^ 2 + u.2 ^ 2) := mul_pos htpos hpos
  nlinarith

theorem interior_nonpos_neg {u : Pt} (hu : u ≠ 0) (w : ℝ) {A : Set Pt}
    (hA : A ⊆ {p | aff u w p ≤ 0}) {p : Pt} (hp : p ∈ interior A) : aff u w p < 0 := by
  have hu' : -u ≠ 0 := neg_ne_zero.2 hu
  have := interior_nonneg_pos hu' (-w) (A := A) (fun q hq => by
    have := hA hq
    simp only [Set.mem_ofPred_eq, aff, Prod.fst_neg, Prod.snd_neg] at this ⊢
    linarith) hp
  simp only [aff, Prod.fst_neg, Prod.snd_neg] at this ⊢
  linarith

theorem disjoint_interior_of_sides {u : Pt} (hu : u ≠ 0) (w : ℝ) {X Y : Set Pt}
    (hX : X ⊆ {p | 0 ≤ aff u w p}) (hY : Y ⊆ {p | aff u w p ≤ 0}) :
    Disjoint (interior X) (interior Y) := by
  rw [Set.disjoint_left]
  intro p hpX hpY
  have h1 := interior_nonneg_pos hu w hX hpX
  have h2 := interior_nonpos_neg hu w hY hpY
  linarith

/-- The functional `p ↦ cross a m p` as an `aff`. -/
theorem cross_eq_aff (a m p : Pt) :
    B.cross a m p = aff (-(m.2 - a.2), m.1 - a.1) ((m.2 - a.2) * a.1 - (m.1 - a.1) * a.2) p := by
  simp only [B.cross, aff]; ring

theorem disjoint_interior_of_cross {a m : Pt} (hne : a ≠ m) {X Y : Set Pt}
    (hX : ∀ p ∈ X, 0 ≤ B.cross a m p) (hY : ∀ p ∈ Y, B.cross a m p ≤ 0) :
    Disjoint (interior X) (interior Y) := by
  have hu : (-(m.2 - a.2), m.1 - a.1) ≠ (0 : Pt) := by
    intro h
    apply hne
    have h1 : m.2 - a.2 = 0 := by
      have := congrArg Prod.fst h; simp at this; linarith
    have h2 : m.1 - a.1 = 0 := by simpa using congrArg Prod.snd h
    exact Prod.ext (by linarith) (by linarith)
  refine disjoint_interior_of_sides hu ((m.2 - a.2) * a.1 - (m.1 - a.1) * a.2) ?_ ?_
  · intro p hp; have := hX p hp; rw [cross_eq_aff] at this; exact this
  · intro p hp; have := hY p hp; rw [cross_eq_aff] at this; exact this

/-- Two triangles lie on opposite closed sides of the line through `a` and `m` (given by the signs of
`cross a m` at their vertices): their interiors are disjoint. -/
theorem disjoint_triangles_of_cross {a m x y z x' y' z' : Pt} (hne : a ≠ m)
    (hx : 0 ≤ B.cross a m x) (hy : 0 ≤ B.cross a m y) (hz : 0 ≤ B.cross a m z)
    (hx' : B.cross a m x' ≤ 0) (hy' : B.cross a m y' ≤ 0) (hz' : B.cross a m z' ≤ 0) :
    Disjoint (interior (B.triangle x y z)) (interior (B.triangle x' y' z')) := by
  have hu : (-(m.2 - a.2), m.1 - a.1) ≠ (0 : Pt) := by
    intro h
    apply hne
    have h1 : m.2 - a.2 = 0 := by
      have := congrArg Prod.fst h; simp at this; linarith
    have h2 : m.1 - a.1 = 0 := by simpa using congrArg Prod.snd h
    exact Prod.ext (by linarith) (by linarith)
  refine disjoint_interior_of_sides hu ((m.2 - a.2) * a.1 - (m.1 - a.1) * a.2) ?_ ?_
  · refine triangle_aff_nonneg _ _ ?_ ?_ ?_ <;> rwa [← cross_eq_aff]
  · refine triangle_aff_nonpos _ _ ?_ ?_ ?_ <;> rwa [← cross_eq_aff]


/-! ## Non-degenerate triangles are regular closed sets -/

theorem triangle_interior_nonempty {a b c : Pt} (h : B.cross a b c ≠ 0) :
    (interior (B.triangle a b c)).Nonempty := by
  rw [Equiv.triangle_eq_hull, interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have hind := (Equiv.affInd_cross a b c).2 h
  have hr : Set.range ![a, b, c] = {a, b, c} := by
    ext p; simp [Fin.exists_fin_succ]; tauto
  rw [← hr, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one]
  simp

theorem triangle_subset_closure_interior {a b c : Pt} (h : B.cross a b c ≠ 0) :
    B.triangle a b c ⊆ closure (interior (B.triangle a b c)) := by
  rw [(convex_triangle a b c).closure_interior_eq_closure_of_nonempty_interior
    (triangle_interior_nonempty h), (isClosed_triangle a b c).closure_eq]

/-! ## Splitting a triangle along a cevian -/

theorem split_edge {a b c m : Pt} (hg : B.cross a b c ≠ 0) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (hm1 : m.1 = (1 - θ) * b.1 + θ * c.1) (hm2 : m.2 = (1 - θ) * b.2 + θ * c.2) :
    B.cross a b m ≠ 0 ∧ B.cross a m c ≠ 0 ∧
      B.triangle a b c = B.triangle a b m ∪ B.triangle a m c ∧
      Disjoint (interior (B.triangle a b m)) (interior (B.triangle a m c)) := by
  have e1 : B.cross a b m = θ * B.cross a b c := by
    simp only [B.cross, hm1, hm2]; ring
  have e2 : B.cross a m c = (1 - θ) * B.cross a b c := by
    simp only [B.cross, hm1, hm2]; ring
  have n1 : B.cross a b m ≠ 0 := by rw [e1]; exact mul_ne_zero h0.ne' hg
  have n2 : B.cross a m c ≠ 0 := by rw [e2]; exact mul_ne_zero (by linarith) hg
  refine ⟨n1, n2, ?_, ?_⟩
  · have hmT : m ∈ B.triangle a b c :=
      mem_triangle (s := 0) (t := 1 - θ) (u := θ) le_rfl (by linarith) h0.le (by ring)
        (by rw [hm1]; ring) (by rw [hm2]; ring)
    apply Set.Subset.antisymm
    · rintro p ⟨s, t, u, hs, ht, hu, h, hp1, hp2⟩
      by_cases hc : (1 - θ) * u ≤ θ * t
      · left
        refine mem_triangle (s := s) (t := t - (1 - θ) * u / θ) (u := u / θ) hs ?_ (by positivity)
          ?_ ?_ ?_
        · have : (1 - θ) * u / θ ≤ t := by rw [div_le_iff₀ h0]; linarith
          linarith
        · field_simp; linear_combination θ * h
        · rw [hp1, hm1]; field_simp; ring
        · rw [hp2, hm2]; field_simp; ring
      · right
        push Not at hc
        have h1' : 0 < 1 - θ := by linarith
        refine mem_triangle (s := s) (t := t / (1 - θ)) (u := u - θ * t / (1 - θ)) hs
          (by positivity) ?_ ?_ ?_ ?_
        · have : θ * t / (1 - θ) ≤ u := by rw [div_le_iff₀ h1']; linarith
          linarith
        · field_simp; linear_combination (1 - θ) * h
        · rw [hp1, hm1]; field_simp; ring
        · rw [hp2, hm2]; field_simp; ring
    · intro p hp
      rcases hp with hp | hp
      · exact triangle_subset_of_mem (convex_triangle a b c) (left_mem_triangle a b c)
          (mid_mem_triangle a b c) hmT hp
      · exact triangle_subset_of_mem (convex_triangle a b c) (left_mem_triangle a b c)
          hmT (right_mem_triangle a b c) hp
  · have hne : a ≠ m := by
      intro h; apply n1; rw [← h]; simp [B.cross]
    have c1 : B.cross a m b = - (θ * B.cross a b c) := by rw [← e1, cross_swap23]
    have c3 : B.cross a m c = (1 - θ) * B.cross a b c := e2
    have c2 : B.cross a m a = 0 := by simp [B.cross]
    have c4 : B.cross a m m = 0 := by simp [B.cross]
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · have p1 : θ * B.cross a b c ≤ 0 := by nlinarith
      have p2 : (1 - θ) * B.cross a b c ≤ 0 := by nlinarith
      exact disjoint_triangles_of_cross hne (by rw [c2]) (by rw [c1]; linarith) (by rw [c4])
        (by rw [c2]) (by rw [c4]) (by rw [c3]; linarith)
    · have p1 : 0 ≤ (1 - θ) * B.cross a b c := by nlinarith
      have p2 : 0 ≤ θ * B.cross a b c := by nlinarith
      exact (disjoint_triangles_of_cross hne (by rw [c2]) (by rw [c4]) (by rw [c3]; linarith)
        (by rw [c2]) (by rw [c1]; linarith) (by rw [c4])).symm


/-! ## Basic facts on `Tri` -/

theorem Tri.isClosed {X : Set Pt} (h : Tri X) : IsClosed X := by
  obtain ⟨ι, _, T, _, _, rfl⟩ := h
  exact isClosed_iUnion_of_finite fun i => isClosed_triangle _ _ _

theorem Tri.subset_closure_interior {X : Set Pt} (h : Tri X) : X ⊆ closure (interior X) := by
  obtain ⟨ι, _, T, hg, _, rfl⟩ := h
  refine Set.iUnion_subset fun i => ?_
  refine (triangle_subset_closure_interior (hg i)).trans (closure_mono (interior_mono ?_))
  exact Set.subset_iUnion (fun i => tri (T i)) i

theorem Tri_empty : Tri (∅ : Set Pt) :=
  ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun i => i.elim, by simp⟩

theorem Tri_triangle {x : T3} (hx : Good x) : Tri (tri x) :=
  ⟨Unit, inferInstance, fun _ => x, fun _ => hx, fun i j h => absurd (Subsingleton.elim i j) h,
    (Set.iUnion_const _).symm⟩

theorem Tri_iUnion {κ : Type} [Fintype κ] (X : κ → Set Pt) (h : ∀ k, Tri (X k))
    (hd : ∀ k l, k ≠ l → Disjoint (interior (X k)) (interior (X l))) : Tri (⋃ k, X k) := by
  choose ι hι T hg hdisj hX using h
  refine ⟨Σ k, ι k, inferInstance, fun p => T p.1 p.2, fun p => hg p.1 p.2, ?_, ?_⟩
  · rintro ⟨k, i⟩ ⟨l, j⟩ hne
    by_cases hkl : k = l
    · subst hkl
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact hdisj k i j hij
    · have h1 : tri (T k i) ⊆ X k := by
        rw [hX k]; exact Set.subset_iUnion (fun i => tri (T k i)) i
      have h2 : tri (T l j) ⊆ X l := by
        rw [hX l]; exact Set.subset_iUnion (fun i => tri (T l i)) j
      exact (hd k l hkl).mono (interior_mono h1) (interior_mono h2)
  · ext p
    simp only [Set.mem_iUnion, Sigma.exists]
    constructor
    · rintro ⟨k, hp⟩
      rw [hX k] at hp
      simp only [Set.mem_iUnion] at hp
      obtain ⟨i, hi⟩ := hp
      exact ⟨k, i, hi⟩
    · rintro ⟨k, i, hi⟩
      refine ⟨k, ?_⟩
      rw [hX k]
      exact Set.mem_iUnion.2 ⟨i, hi⟩

theorem Tri_union {X Y : Set Pt} (hX : Tri X) (hY : Tri Y)
    (hd : Disjoint (interior X) (interior Y)) : Tri (X ∪ Y) := by
  have := Tri_iUnion (κ := Bool) (fun b => if b then X else Y)
    (fun b => by cases b <;> simpa) (by
      intro k l hkl
      cases k <;> cases l <;> simp_all [hd.symm])
  convert this using 1
  ext p; simp [Set.mem_iUnion, Bool.exists_bool, or_comm]

theorem disjoint_interior_iUnion {κ : Type} (Z : κ → Set Pt) (hZ : ∀ k, Z k ⊆ closure (interior (Z k)))
    (W : Set Pt) (hd : ∀ k, Disjoint (interior (Z k)) (interior W)) :
    Disjoint (interior (⋃ k, Z k)) (interior W) := by
  rw [Set.disjoint_left]
  intro p hp hpW
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (interior_subset hp)
  have hcl := hZ k hk
  rw [mem_closure_iff] at hcl
  obtain ⟨r, hr1, hr2⟩ := hcl (interior (⋃ k, Z k) ∩ interior W) (isOpen_interior.inter isOpen_interior)
    ⟨hp, hpW⟩
  exact Set.disjoint_left.1 (hd k) hr2 hr1.2

theorem Tri_of_Poly_finite_union_closed {X : Set Pt} (h : Poly X) : IsClosed X := by
  obtain ⟨ι, _, T, _, rfl⟩ := h
  exact isClosed_iUnion_of_finite fun i => isClosed_triangle _ _ _

end TuriMath.WallaceBolyaiGerwien.P
