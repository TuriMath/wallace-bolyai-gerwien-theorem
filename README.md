# Wallace–Bolyai–Gerwien theorem

Two polygons in the plane (finite unions of non-degenerate triangles) are scissors-congruent, meaning they can be cut into finitely many polygonal pieces with pairwise disjoint interiors that match up by isometries (reflections allowed), if and only if they have the same area.

**Source:** Wikipedia, "Wallace–Bolyai–Gerwien theorem"; Boltianskii, *Hilbert's Third Problem*, Ch. 1.
**Status:** verified, Tier 3. Proof PR: [wallace-bolyai-gerwien-theorem#3](https://github.com/TuriMath/wallace-bolyai-gerwien-theorem/pull/3).

## What is checked

`Theorems/WallaceBolyaiGerwien/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Proved for statement B in ℝ × ℝ and transferred to A via `Equiv`. Every polygon is cut into triangles with disjoint interiors (cutting along edge lines, with cevian splits). Scissors-congruence is an equivalence relation (refinement uses triangle intersections). Each triangle is congruent to a parallelogram and then to a rectangle by shears (translations only); rectangles of equal area are stacked to match. The converse compares Lebesgue measure, using that isometries preserve it and that boundaries of convex hulls are null. Mathlib lemmas include `convexHull_min`, `Convex.addHaar_frontier`, `LinearIsometryEquiv.measurePreserving` and `IsometryEquiv.toRealAffineIsometryEquiv`; the full list is in `data/tasks/WallaceBolyaiGerwien.json`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
