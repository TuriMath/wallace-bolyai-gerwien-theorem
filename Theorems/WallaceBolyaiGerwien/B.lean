import Mathlib

/-!
# Wallace–Bolyai–Gerwien theorem: statement B (Gauss, blind formalizer B)

Source (Wikipedia, "Wallace–Bolyai–Gerwien theorem", § Formulation, read 2026-12-04):
> Another formulation is in terms of scissors congruence: two polygons are scissors-congruent
> if they can be decomposed into finitely many polygons that are pairwise congruent.
> Scissors-congruence is an equivalence relation. In this case the Wallace–Bolyai–Gerwien
> theorem states that the equivalence classes of this relation contain precisely those
> polygons that have the same area.

This version is deliberately elementary: the plane is `ℝ × ℝ` with explicit coordinates,
triangles are explicit convex combinations, and congruences are written out as explicit
rigid motions `(x, y) ↦ (α x − ε β y + t₁, β x + ε α y + t₂)` with `α² + β² = 1`, `ε = ±1`.

## Mapping from the source to the Lean
* "polygon" (per the issue notes: a nonempty finite union of closed non-degenerate
  triangles) ↦ `IsPolygon P`: `P = ⋃ i : Fin n, triangle (a i) (b i) (c i)` with `0 < n`
  and each `cross (a i) (b i) (c i) ≠ 0` (the three corners are not collinear).
* "closed triangle" ↦ `triangle a b c`: points `s•a + t•b + u•c` with `s, t, u ≥ 0`,
  `s + t + u = 1`, written coordinate by coordinate.
* "decomposed into finitely many polygons" ↦ `IsDecomposition P pieces`: `pieces : Fin k → Set`,
  every piece is a polygon, `P = ⋃ i, pieces i`, and different pieces have disjoint interiors.
* "pairwise congruent" ↦ `Qs i = f '' Ps i` for a rigid motion `f` (`IsRigidMotion f`),
  one motion per pair of pieces, same number `k` of pieces on both sides.
* "two polygons are scissors-congruent" ↦ `ScissorsCongruent P Q`.
* "the equivalence classes … contain precisely those polygons that have the same area"
  ↦ `Statement`: for polygons `P`, `Q`, `ScissorsCongruent P Q ↔ volume P = volume Q`,
  where `volume` on `ℝ × ℝ` is the product Lebesgue measure, i.e. area.
* "Scissors-congruence is an equivalence relation" is background (issue notes), not stated.
-/

namespace TuriMath.WallaceBolyaiGerwien.B

open MeasureTheory

/-- A point of the plane, as a pair of real coordinates. -/
abbrev Pt := ℝ × ℝ

/-- Twice the signed area of the triangle `a b c`; it is zero exactly when `a, b, c`
are collinear. -/
def cross (a b c : Pt) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

/-- The closed triangle with corners `a, b, c`: all convex combinations `s a + t b + u c`. -/
def triangle (a b c : Pt) : Set Pt :=
  {p | ∃ s t u : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧ s + t + u = 1 ∧
    p.1 = s * a.1 + t * b.1 + u * c.1 ∧ p.2 = s * a.2 + t * b.2 + u * c.2}

/-- A polygon: a nonempty finite union of closed non-degenerate triangles. -/
def IsPolygon (P : Set Pt) : Prop :=
  ∃ (n : ℕ) (a b c : Fin n → Pt), 0 < n ∧ (∀ i, cross (a i) (b i) (c i) ≠ 0) ∧
    P = ⋃ i, triangle (a i) (b i) (c i)

/-- The rigid motion `(x, y) ↦ (α x − ε β y + t₁, β x + ε α y + t₂)`. -/
def motion (α β ε t₁ t₂ : ℝ) (p : Pt) : Pt :=
  (α * p.1 - ε * β * p.2 + t₁, β * p.1 + ε * α * p.2 + t₂)

/-- `f` is an isometry of the Euclidean plane: a rotation (`ε = 1`) or a reflection
(`ε = -1`) followed by a translation. -/
def IsRigidMotion (f : Pt → Pt) : Prop :=
  ∃ α β ε t₁ t₂ : ℝ, α ^ 2 + β ^ 2 = 1 ∧ (ε = 1 ∨ ε = -1) ∧ f = motion α β ε t₁ t₂

/-- `pieces` cuts `P` into finitely many polygons with pairwise disjoint interiors. -/
def IsDecomposition (P : Set Pt) {k : ℕ} (pieces : Fin k → Set Pt) : Prop :=
  (∀ i, IsPolygon (pieces i)) ∧ P = ⋃ i, pieces i ∧
    ∀ i j, i ≠ j → Disjoint (interior (pieces i)) (interior (pieces j))

/-- `P` and `Q` are scissors-congruent: they are cut into the same number of polygonal
pieces, and the `i`-th piece of `Q` is a rigid motion of the `i`-th piece of `P`. -/
def ScissorsCongruent (P Q : Set Pt) : Prop :=
  ∃ (k : ℕ) (Ps Qs : Fin k → Set Pt), IsDecomposition P Ps ∧ IsDecomposition Q Qs ∧
    ∀ i, ∃ f : Pt → Pt, IsRigidMotion f ∧ Qs i = f '' Ps i

/-- **Wallace–Bolyai–Gerwien.** Two polygons are scissors-congruent iff they have the same area. -/
def Statement : Prop :=
  ∀ P Q : Set Pt, IsPolygon P → IsPolygon Q → (ScissorsCongruent P Q ↔ volume P = volume Q)

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- The standard triangle with corners `(0,0)`, `(1,0)`, `(0,1)`. -/
def stdTri : Set Pt := triangle (0, 0) (1, 0) (0, 1)

/-- Its corners are not collinear: twice its signed area is `1`. -/
example : cross (0, 0) (1, 0) (0, 1) = 1 := by norm_num [cross]

/-- The standard triangle is a polygon (one triangle). -/
theorem stdTri_isPolygon : IsPolygon stdTri :=
  ⟨1, fun _ => (0, 0), fun _ => (1, 0), fun _ => (0, 1), by norm_num,
    fun _ => by norm_num [cross], by ext p; simp [stdTri]⟩

/-- The identity is a rigid motion (`α = 1`, `β = 0`, `ε = 1`, no translation). -/
theorem id_isRigidMotion : IsRigidMotion id :=
  ⟨1, 0, 1, 0, 0, by norm_num, Or.inl rfl, by funext p; simp [motion]⟩

/-- The scissors-congruence hypothesis is satisfiable: the standard triangle is
scissors-congruent to itself (one piece, identity motion). -/
example : ScissorsCongruent stdTri stdTri := by
  have hd : IsDecomposition stdTri (fun _ : Fin 1 => stdTri) :=
    ⟨fun _ => stdTri_isPolygon, by ext p; simp, fun i j h => absurd (Subsingleton.elim i j) h⟩
  exact ⟨1, _, _, hd, hd, fun _ => ⟨id, id_isRigidMotion, by simp⟩⟩

/-- Both polygon hypotheses can hold together, with two different polygons. -/
example : IsPolygon stdTri ∧ IsPolygon (triangle (0, 0) (2, 0) (0, 1)) :=
  ⟨stdTri_isPolygon, ⟨1, fun _ => (0, 0), fun _ => (2, 0), fun _ => (0, 1), by norm_num,
    fun _ => by norm_num [cross], by ext p; simp⟩⟩

/-! ## Concrete checks -/

/-- The centroid `(1/3, 1/3)` lies in the standard triangle (`s = t = u = 1/3`). -/
example : ((1 / 3 : ℝ), (1 / 3 : ℝ)) ∈ stdTri :=
  ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- `(1, 1)` is not in it: it would force `t = 1`, `u = 1`, so `s = -1 < 0`. -/
example : ((1 : ℝ), (1 : ℝ)) ∉ stdTri := by
  rintro ⟨s, t, u, hs, ht, hu, hsum, h1, h2⟩
  norm_num at h1 h2
  linarith

/-- Collinear corners are excluded: `(0,0), (1,1), (2,2)` give `cross = 0`. -/
example : cross (0, 0) (1, 1) (2, 2) = 0 := by norm_num [cross]

/-- The quarter-turn `α = 0, β = 1, ε = 1` sends `(1, 0)` to `(0, 1)`. -/
example : motion 0 1 1 0 0 (1, 0) = (0, 1) := by norm_num [motion]

/-- The reflection `α = 1, β = 0, ε = -1` (in the x-axis) sends `(2, 3)` to `(2, -3)`. -/
example : motion 1 0 (-1) 0 0 (2, 3) = (2, -3) := by norm_num [motion]

/-- `volume` on `ℝ × ℝ` is area: the unit square has area `1`. -/
example : volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc]

end TuriMath.WallaceBolyaiGerwien.B
