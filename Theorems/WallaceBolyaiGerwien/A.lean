import Mathlib

/-!
# Wallace–Bolyai–Gerwien theorem: statement A (Noether)

Source (Wikipedia, "Wallace–Bolyai–Gerwien theorem", § Formulation, read 2026-12-04):
> two polygons are scissors-congruent if they can be decomposed into finitely many polygons that are
> pairwise congruent. [...] the Wallace–Bolyai–Gerwien theorem states that the equivalence classes of
> this relation contain precisely those polygons that have the same area.
-/

namespace TuriMath.WallaceBolyaiGerwien.A

open MeasureTheory

/-- The Euclidean plane ℝ². -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A closed non-degenerate triangle: the convex hull of three affinely independent points. -/
def IsTriangle (T : Set Plane) : Prop :=
  ∃ a b c : Plane, AffineIndependent ℝ ![a, b, c] ∧ T = convexHull ℝ {a, b, c}

/-- A polygon (polygonal region): a union of finitely many, and at least one, closed non-degenerate
triangles. Non-convex, non-simple and disconnected regions are allowed. -/
def IsPolygon (S : Set Plane) : Prop :=
  ∃ (n : ℕ) (T : Fin n → Set Plane), 0 < n ∧ (∀ i, IsTriangle (T i)) ∧ S = ⋃ i, T i

/-- `S` and `S'` are scissors-congruent: `S = S₁ ∪ … ∪ S_k` and `S' = S'₁ ∪ … ∪ S'_k`, with all pieces
polygons, the pieces of each side having pairwise disjoint interiors, and each `S'ᵢ` the image of `Sᵢ`
under an isometry of the plane. -/
def ScissorsCongruent (S S' : Set Plane) : Prop :=
  ∃ (k : ℕ) (X Y : Fin k → Set Plane),
    (∀ i, IsPolygon (X i)) ∧ (∀ i, IsPolygon (Y i)) ∧
    S = (⋃ i, X i) ∧ S' = (⋃ i, Y i) ∧
    Pairwise (fun i j => Disjoint (interior (X i)) (interior (X j))) ∧
    Pairwise (fun i j => Disjoint (interior (Y i)) (interior (Y j))) ∧
    ∀ i, ∃ f : Plane ≃ᵢ Plane, f '' X i = Y i

/-- **Wallace–Bolyai–Gerwien.** Mapping from the source quote:
- "polygons" → `S S' : Set Plane` with `IsPolygon S`, `IsPolygon S'` (Plane = `EuclideanSpace ℝ (Fin 2)`;
  polygon = nonempty finite union of closed non-degenerate triangles, as the issue specifies).
- "decomposed into finitely many polygons" → `k : ℕ`, `X Y : Fin k → Set Plane`, each piece `IsPolygon`,
  `S = ⋃ X i`, `S' = ⋃ Y i`, interiors pairwise disjoint on each side.
- "pairwise congruent" → for each `i`, an isometry `f : Plane ≃ᵢ Plane` (reflections allowed) with
  `f '' X i = Y i`.
- "scissors-congruent" → `ScissorsCongruent S S'`.
- "the equivalence classes ... contain precisely those polygons that have the same area" → `↔` with
  `volume S = volume S'` (2-dimensional Lebesgue measure). Both directions are kept.
- "Scissors-congruence is an equivalence relation" is background and is not stated. -/
def Statement : Prop :=
  ∀ S S' : Set Plane, IsPolygon S → IsPolygon S' →
    (ScissorsCongruent S S' ↔ volume S = volume S')

/-! ## Sanity section
The hypotheses of `Statement` are `IsPolygon S` and `IsPolygon S'`; they hold together, e.g. for the
standard triangle `conv {0, e₀, e₁}` taken twice. The witness relation is also satisfiable. -/

/-- The standard triangle with vertices `0`, `e₀`, `e₁`. -/
noncomputable def stdTriangle : Set Plane :=
  convexHull ℝ {0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1}

theorem isTriangle_stdTriangle : IsTriangle stdTriangle := by
  refine ⟨0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, ?_, rfl⟩
  rw [affineIndependent_iff_not_collinear_set]
  intro h
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := (0 : Plane)) (by simp)).1 h
  obtain ⟨r, hr⟩ := hv (EuclideanSpace.single 0 1) (by simp)
  obtain ⟨s, hs⟩ := hv (EuclideanSpace.single 1 1) (by simp)
  have a0 := congrArg (fun w : Plane => w 0) hr
  have a1 := congrArg (fun w : Plane => w 1) hr
  have b1 := congrArg (fun w : Plane => w 1) hs
  simp at a0 a1 b1
  rcases a1 with h | h
  · simp [h] at a0
  · simp [h] at b1

theorem isPolygon_stdTriangle : IsPolygon stdTriangle :=
  ⟨1, fun _ => stdTriangle, Nat.one_pos, fun _ => isTriangle_stdTriangle, (Set.iUnion_const _).symm⟩

/-- Both hypotheses of `Statement` hold at once. -/
example : ∃ S S' : Set Plane, IsPolygon S ∧ IsPolygon S' :=
  ⟨stdTriangle, stdTriangle, isPolygon_stdTriangle, isPolygon_stdTriangle⟩

/-- `ScissorsCongruent` is satisfiable on polygons (one piece, identity isometry). -/
example : ScissorsCongruent stdTriangle stdTriangle :=
  ⟨1, fun _ => stdTriangle, fun _ => stdTriangle, fun _ => isPolygon_stdTriangle,
    fun _ => isPolygon_stdTriangle, (Set.iUnion_const _).symm, (Set.iUnion_const _).symm,
    fun i j h => absurd (Subsingleton.elim i j) h, fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ => ⟨IsometryEquiv.refl Plane, Set.image_id _⟩⟩

end TuriMath.WallaceBolyaiGerwien.A
