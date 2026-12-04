# Proof plan for `TuriMath.WallaceBolyaiGerwien.main : A.Statement` (Euler)

Everything is proved for statement B (plane = `ℝ × ℝ`, explicit rigid motions), then transferred with
`TuriMath.WallaceBolyaiGerwien.equiv` (Equiv.lean).  `main := equiv.2 mainB`.

Namespace of all proof files: `TuriMath.WallaceBolyaiGerwien.P`.  Work in `ℝ × ℝ` coordinates; use `B.triangle`,
`B.cross`, `B.IsRigidMotion`, `B.motion` directly.  Words forbidden anywhere in `.lean` files (gate check 3): the
whole words `elab`, `macro`, `syntax`, `extern`, `native_decide`, `guard_msgs`, `implemented_by`, `run_cmd`,
`sorry`, `admit`, `axiom` (also inside comments!).

## Vocabulary (Defs.lean)
* `Tri X`: `X` is a finite union of *good* triangles (`B.cross ≠ 0`) with pairwise disjoint interiors (empty family allowed).
* `Poly X`: finite union of good triangles, overlap allowed.
* `Cong X Y`: generalised scissors congruence between *Tri* sets (pieces may be empty).
* `Rect a = Icc 0 a ×ˢ Icc 0 1`.

## Mathematical route
(→) scissors congruent ⇒ equal volume: pieces are Tri sets with null frontier (convex pieces), interiors disjoint ⇒
volume adds; rigid motions preserve volume.
(←) 1. `Poly → Tri` (disjointify by cutting along edge lines; `cut_tri` below).
    2. `Cong` is an equivalence (trans needs `Tri_inter`: for Tri X, Y there is a Tri Z with Z ⊆ X ∩ Y and
       interior X ∩ interior Y ⊆ Z; refinement of decompositions is a topological argument using regularity
       `X ⊆ closure (interior X)`).
    3. Each good triangle is `Cong` to `Rect α` (α > 0): triangle → parallelogram (midline cut + point reflection),
       parallelogram shear `Par a e (f + λ e) ≈ Par a e f` (λ ∈ (0,1) by cevian splits, then all λ by additivity),
       three shears turn `Par a e f` (cross = α) into `Par a (α,0) (0,1)` (translation of `Rect α`).
    4. Tri X nonempty ⇒ ∃ a > 0, `Cong X (Rect a)`: induct over the pieces, stacking rectangles side by side.
    5. equal volumes ⇒ equal `a` (Cong preserves volume, `volume (Rect a) = ofReal a`) ⇒ `Cong S S'` ⇒ `B.ScissorsCongruent`.

Key trick for all explicit dissections: **`split_edge`** (Basic.lean): a triangle is the union of two triangles cut by
a cevian to a point of the opposite side, interiors disjoint.  Parallelogram = two triangles via a diagonal.
Convex quadrilateral diagonal swap = four triangles around the diagonal intersection point.  No point-location algebra.

Triangle cut lemma: for a good triangle and an affine functional `ℓ ≠ const`: `T = Y⁺ ∪ Y⁻`, both Tri, `Y⁺ ⊆ {ℓ ≥ 0}`,
`Y⁻ ⊆ {ℓ ≤ 0}`.  Cases on vertex signs; the crossing case (one vertex `<0`, one `>0`) is two cevian splits.

## Files
* `Basic.lean`  — defs, triangle geometry, split_edge, separation, Tri basics (Euler).
* `Spec.lean`   — statements of lemmas that other files consume, so the parts can be developed in parallel.
* `Cut.lean`    — cut lemma, Poly→Tri, Tri_inter.
* `Rigid.lean`, `Measure.lean` — rigid-motion facts, volume additivity/invariance.
* `Cong.lean`   — Cong API (refl, symm, trans, sum, single, to/from B.ScissorsCongruent).
* `Core.lean`   — triangle ≈ Rect, `core`.
* `Proof.lean`  — assembly: `mainB`, `main`.
