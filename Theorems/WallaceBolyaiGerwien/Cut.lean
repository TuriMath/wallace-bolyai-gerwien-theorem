import Theorems.WallaceBolyaiGerwien.Basic

/-!
# Cutting triangles along lines; triangulation of polygons; intersections of `Tri` sets.
-/

namespace TuriMath.WallaceBolyaiGerwien.P

open MeasureTheory

theorem cut_zero (u : Pt) (w : ℝ) {x y : Pt} (hx : aff u w x < 0) (hy : 0 < aff u w y) :
    ∃ p : Pt, aff u w p = 0 ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ p.1 = (1 - θ) * x.1 + θ * y.1 ∧
      p.2 = (1 - θ) * x.2 + θ * y.2 := by
  have hd : 0 < aff u w y - aff u w x := by linarith
  refine ⟨((1 - (-aff u w x / (aff u w y - aff u w x))) * x.1 +
      (-aff u w x / (aff u w y - aff u w x)) * y.1,
    (1 - (-aff u w x / (aff u w y - aff u w x))) * x.2 +
      (-aff u w x / (aff u w y - aff u w x)) * y.2), ?_, -aff u w x / (aff u w y - aff u w x),
    ?_, ?_, rfl, rfl⟩
  · simp only [aff] at *
    field_simp
    ring
  · exact div_pos (by linarith) hd
  · rw [div_lt_one hd]; linarith

/-- The three outcomes of cutting; used as a shorthand. -/
def CutOK (T : Set Pt) (u : Pt) (w : ℝ) : Prop :=
  ∃ Yp Ym : Set Pt, Tri Yp ∧ Tri Ym ∧ T = Yp ∪ Ym ∧ Yp ⊆ {p | 0 ≤ aff u w p} ∧
    Ym ⊆ {p | aff u w p ≤ 0}

theorem cut_tri_good {a b c : Pt} (hg : B.cross a b c ≠ 0) : Tri (B.triangle a b c) :=
  Tri_triangle (x := (a, b, c)) hg

theorem cut_core {a b c : Pt} (hg : B.cross a b c ≠ 0) {u : Pt} (w : ℝ)
    (ha : aff u w a < 0) (hc : 0 < aff u w c) : CutOK (B.triangle a b c) u w := by
  rcases lt_trichotomy (aff u w b) 0 with hb | hb | hb
  · -- apex at c
    obtain ⟨p, hp, θ, h0, h1, hp1, hp2⟩ := cut_zero u w ha hc
    have hg1 : B.cross b a c ≠ 0 := by rw [cross_swap12]; exact neg_ne_zero.2 hg
    obtain ⟨n1, n2, heq1, hd1⟩ := split_edge (a := b) (b := a) (c := c) (m := p) hg1 h0 h1 hp1 hp2
    obtain ⟨q, hq, σ, s0, s1, hq1, hq2⟩ := cut_zero u w hb hc
    have hg2 : B.cross p b c ≠ 0 := by rw [cross_swap12]; exact neg_ne_zero.2 n2
    obtain ⟨m1, m2, heq2, hd2⟩ := split_edge (a := p) (b := b) (c := c) (m := q) hg2 s0 s1 hq1 hq2
    have hsub : B.triangle p b q ⊆ B.triangle b p c := by
      rw [triangle_swap12 b p c, heq2]; exact Set.subset_union_left
    refine ⟨B.triangle p q c, B.triangle b a p ∪ B.triangle p b q, cut_tri_good m2,
      Tri_union (cut_tri_good n1) (cut_tri_good m1) (hd1.mono_right (interior_mono hsub)), ?_, ?_, ?_⟩
    · rw [triangle_swap12 a b c, heq1, triangle_swap12 b p c, heq2]
      ext x; simp only [Set.mem_union]; tauto
    · exact triangle_aff_nonneg u w (by rw [hp]) (by rw [hq]) hc.le
    · refine Set.union_subset ?_ ?_
      · exact triangle_aff_nonpos u w hb.le ha.le (by rw [hp])
      · exact triangle_aff_nonpos u w (by rw [hp]) hb.le (by rw [hq])
  · -- b on the line
    obtain ⟨p, hp, θ, h0, h1, hp1, hp2⟩ := cut_zero u w ha hc
    have hg1 : B.cross b a c ≠ 0 := by rw [cross_swap12]; exact neg_ne_zero.2 hg
    obtain ⟨n1, n2, heq1, hd1⟩ := split_edge (a := b) (b := a) (c := c) (m := p) hg1 h0 h1 hp1 hp2
    refine ⟨B.triangle b p c, B.triangle b a p, cut_tri_good n2, cut_tri_good n1, ?_, ?_, ?_⟩
    · rw [triangle_swap12 a b c, heq1]; ext x; simp only [Set.mem_union]; tauto
    · exact triangle_aff_nonneg u w hb.ge (by rw [hp]) hc.le
    · exact triangle_aff_nonpos u w hb.le ha.le (by rw [hp])
  · -- apex cut off at a
    obtain ⟨p, hp, θ, h0, h1, hp1, hp2⟩ := cut_zero u w ha hb
    have hg1 : B.cross c a b ≠ 0 := by
      have : B.cross c a b = B.cross a b c := by simp only [B.cross]; ring
      rw [this]; exact hg
    obtain ⟨n1, n2, heq1, hd1⟩ := split_edge (a := c) (b := a) (c := b) (m := p) hg1 h0 h1 hp1 hp2
    obtain ⟨q, hq, σ, s0, s1, hq1, hq2⟩ := cut_zero u w ha hc
    have hg2 : B.cross p a c ≠ 0 := by
      have : B.cross p a c = - B.cross c a p := by simp only [B.cross]; ring
      rw [this]; exact neg_ne_zero.2 n1
    obtain ⟨m1, m2, heq2, hd2⟩ := split_edge (a := p) (b := a) (c := c) (m := q) hg2 s0 s1 hq1 hq2
    have hsub : B.triangle p q c ⊆ B.triangle c a p := by
      rw [triangle_swap13 c a p, heq2]; exact Set.subset_union_right
    refine ⟨B.triangle c p b ∪ B.triangle p q c, B.triangle p a q, ?_, cut_tri_good m1, ?_, ?_, ?_⟩
    · have n2' : B.cross c p b ≠ 0 := n2
      exact Tri_union (cut_tri_good n2') (cut_tri_good m2)
        (hd1.symm.mono_right (interior_mono hsub))
    · have : B.triangle a b c = B.triangle c a b := by
        rw [triangle_swap13 a b c, triangle_swap23]
      rw [this, heq1, triangle_swap13 c a p, heq2]
      ext x; simp only [Set.mem_union]; tauto
    · refine Set.union_subset ?_ ?_
      · exact triangle_aff_nonneg u w hc.le (by rw [hp]) hb.le
      · exact triangle_aff_nonneg u w (by rw [hp]) (by rw [hq]) hc.le
    · exact triangle_aff_nonpos u w (by rw [hp]) ha.le (by rw [hq])


theorem cut_tri {a b c : Pt} (hg : B.cross a b c ≠ 0) (u : Pt) (w : ℝ) :
    CutOK (B.triangle a b c) u w := by
  by_cases hn : aff u w a < 0 ∨ aff u w b < 0 ∨ aff u w c < 0
  swap
  · push Not at hn
    exact ⟨B.triangle a b c, ∅, cut_tri_good hg, Tri_empty, by simp,
      triangle_aff_nonneg u w hn.1 hn.2.1 hn.2.2, Set.empty_subset _⟩
  by_cases hp : 0 < aff u w a ∨ 0 < aff u w b ∨ 0 < aff u w c
  swap
  · push Not at hp
    exact ⟨∅, B.triangle a b c, Tri_empty, cut_tri_good hg, by simp,
      Set.empty_subset _, triangle_aff_nonpos u w hp.1 hp.2.1 hp.2.2⟩
  have c1 : B.cross c b a = - B.cross a b c := by simp only [B.cross]; ring
  have c2 : B.cross c a b = B.cross a b c := by simp only [B.cross]; ring
  rcases hn with hna | hnb | hnc <;> rcases hp with hpa | hpb | hpc
  · linarith
  · -- neg a, pos b
    have hg' : B.cross a c b ≠ 0 := by rw [cross_swap23]; exact neg_ne_zero.2 hg
    rw [triangle_swap23 a b c]; exact cut_core hg' w hna hpb
  · exact cut_core hg w hna hpc
  · -- neg b, pos a
    have hg' : B.cross b c a ≠ 0 := by rw [cross_cycle]; exact hg
    rw [show B.triangle a b c = B.triangle b c a by rw [triangle_swap12, triangle_swap23]]
    exact cut_core hg' w hnb hpa
  · linarith
  · have hg' : B.cross b a c ≠ 0 := by rw [cross_swap12]; exact neg_ne_zero.2 hg
    rw [triangle_swap12 a b c]; exact cut_core hg' w hnb hpc
  · have hg' : B.cross c b a ≠ 0 := by rw [c1]; exact neg_ne_zero.2 hg
    rw [triangle_swap13 a b c]; exact cut_core hg' w hnc hpa
  · have hg' : B.cross c a b ≠ 0 := by rw [c2]; exact hg
    rw [show B.triangle a b c = B.triangle c a b by rw [triangle_swap13, triangle_swap23]]
    exact cut_core hg' w hnc hpb
  · linarith

theorem cut_Tri {X : Set Pt} (hX : Tri X) (u : Pt) (w : ℝ) : CutOK X u w := by
  obtain ⟨ι, _, T, hg, hd, rfl⟩ := hX
  choose Yp Ym hYp hYm heq hp hm using fun i => cut_tri (hg i) u w
  have hsubp : ∀ i, Yp i ⊆ tri (T i) := fun i => by
    show Yp i ⊆ B.triangle (T i).1 (T i).2.1 (T i).2.2
    rw [heq i]; exact Set.subset_union_left
  have hsubm : ∀ i, Ym i ⊆ tri (T i) := fun i => by
    show Ym i ⊆ B.triangle (T i).1 (T i).2.1 (T i).2.2
    rw [heq i]; exact Set.subset_union_right
  refine ⟨⋃ i, Yp i, ⋃ i, Ym i, ?_, ?_, ?_, ?_, ?_⟩
  · exact Tri_iUnion _ hYp fun i j hij =>
      (hd i j hij).mono (interior_mono (hsubp i)) (interior_mono (hsubp j))
  · exact Tri_iUnion _ hYm fun i j hij =>
      (hd i j hij).mono (interior_mono (hsubm i)) (interior_mono (hsubm j))
  · rw [← Set.iUnion_union_distrib]
    exact Set.iUnion_congr fun i => heq i
  · exact Set.iUnion_subset hp
  · exact Set.iUnion_subset hm


theorem cut_edge_aff (K : ℝ) (x y p : Pt) :
    aff (K * -(y.2 - x.2), K * (y.1 - x.1)) (K * ((y.2 - x.2) * x.1 - (y.1 - x.1) * x.2)) p
      = K * B.cross x y p := by
  simp only [aff, B.cross]; ring

theorem cut_edge_ne {x y z : Pt} (hg : B.cross x y z ≠ 0) {K : ℝ} (hK : K ≠ 0) :
    ((K * -(y.2 - x.2), K * (y.1 - x.1)) : Pt) ≠ 0 := by
  intro h
  apply hg
  have h1 : K * -(y.2 - x.2) = 0 := by simpa using congrArg Prod.fst h
  have h2 : K * (y.1 - x.1) = 0 := by simpa using congrArg Prod.snd h
  have e1 : y.2 - x.2 = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hK
    · linarith
  have e2 : y.1 - x.1 = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hK
    · exact h
  simp only [B.cross]; rw [e1, e2]; ring

theorem cut_div_nonneg {K x : ℝ} (hK : K ≠ 0) (h : 0 ≤ K * x) : 0 ≤ x / K := by
  rcases lt_or_gt_of_ne hK with h1 | h1
  · exact div_nonneg_of_nonpos (by nlinarith) h1.le
  · exact div_nonneg (by nlinarith) h1.le

theorem cut_halfplanes {a b c : Pt} (hg : B.cross a b c ≠ 0) :
    ∃ (u1 u2 u3 : Pt) (w1 w2 w3 : ℝ), u1 ≠ 0 ∧ u2 ≠ 0 ∧ u3 ≠ 0 ∧
      B.triangle a b c = {p | 0 ≤ aff u1 w1 p ∧ 0 ≤ aff u2 w2 p ∧ 0 ≤ aff u3 w3 p} := by
  set K := B.cross a b c with hK
  have gb : B.cross b c a ≠ 0 := by rw [cross_cycle]; exact hg
  have gc : B.cross c a b ≠ 0 := by
    have : B.cross c a b = B.cross a b c := by simp only [B.cross]; ring
    rw [this]; exact hg
  refine ⟨(K * -(b.2 - a.2), K * (b.1 - a.1)), (K * -(c.2 - b.2), K * (c.1 - b.1)),
    (K * -(a.2 - c.2), K * (a.1 - c.1)), K * ((b.2 - a.2) * a.1 - (b.1 - a.1) * a.2),
    K * ((c.2 - b.2) * b.1 - (c.1 - b.1) * b.2), K * ((a.2 - c.2) * c.1 - (a.1 - c.1) * c.2),
    cut_edge_ne hg hg, ?_, ?_, ?_⟩
  · exact cut_edge_ne gb hg
  · exact cut_edge_ne gc hg
  · ext p
    simp only [cut_edge_aff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, t, r, hs, ht, hr, h, hp1, hp2⟩
      have e : s = 1 - t - r := by linarith
      subst e
      have k1 : B.cross a b p = r * K := by rw [hK]; simp only [B.cross, hp1, hp2]; ring
      have k2 : B.cross b c p = (1 - t - r) * K := by rw [hK]; simp only [B.cross, hp1, hp2]; ring
      have k3 : B.cross c a p = t * K := by rw [hK]; simp only [B.cross, hp1, hp2]; ring
      rw [k1, k2, k3]
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg K]
    · rintro ⟨h1, h2, h3⟩
      have s1 := cut_div_nonneg hg h1
      have s2 := cut_div_nonneg hg h2
      have s3 := cut_div_nonneg hg h3
      refine mem_triangle (s := B.cross b c p / K) (t := B.cross c a p / K)
        (u := B.cross a b p / K) s2 s3 s1 ?_ ?_ ?_
      · field_simp; simp only [hK, B.cross]; ring
      · field_simp; simp only [hK, B.cross]; ring
      · field_simp; simp only [hK, B.cross]; ring

theorem cut_interior_pos {a b c : Pt} (hg : B.cross a b c ≠ 0) :
    ∃ (u1 u2 u3 : Pt) (w1 w2 w3 : ℝ), u1 ≠ 0 ∧ u2 ≠ 0 ∧ u3 ≠ 0 ∧
      (B.triangle a b c ⊆ {p | 0 ≤ aff u1 w1 p ∧ 0 ≤ aff u2 w2 p ∧ 0 ≤ aff u3 w3 p}) ∧
      (∀ p ∈ interior (B.triangle a b c), 0 < aff u1 w1 p ∧ 0 < aff u2 w2 p ∧ 0 < aff u3 w3 p) ∧
      {p | 0 ≤ aff u1 w1 p ∧ 0 ≤ aff u2 w2 p ∧ 0 ≤ aff u3 w3 p} ⊆ B.triangle a b c := by
  obtain ⟨u1, u2, u3, w1, w2, w3, n1, n2, n3, he⟩ := cut_halfplanes hg
  refine ⟨u1, u2, u3, w1, w2, w3, n1, n2, n3, he.subset, ?_, he.symm.subset⟩
  intro p hp
  refine ⟨interior_nonneg_pos n1 w1 (fun q hq => (he ▸ hq : _).1) hp,
    interior_nonneg_pos n2 w2 (fun q hq => (he ▸ hq : _).2.1) hp,
    interior_nonneg_pos n3 w3 (fun q hq => (he ▸ hq : _).2.2) hp⟩

end TuriMath.WallaceBolyaiGerwien.P
