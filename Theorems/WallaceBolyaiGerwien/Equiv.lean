import Theorems.WallaceBolyaiGerwien.A
import Theorems.WallaceBolyaiGerwien.B

namespace TuriMath.WallaceBolyaiGerwien.Equiv

open MeasureTheory

theorem triangle_eq_hull (x y z : ℝ × ℝ) :
    B.triangle x y z = convexHull ℝ {x, y, z} := by
  apply Set.Subset.antisymm
  · rintro p ⟨s, t, u, hs, ht, hu, h1, hp1, hp2⟩
    have : p = s • x + t • y + u • z := by
      ext <;> simp [hp1, hp2]
    rw [this]
    have hc := convex_convexHull ℝ ({x, y, z} : Set (ℝ × ℝ))
    have hx : x ∈ convexHull ℝ ({x, y, z} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hy : y ∈ convexHull ℝ ({x, y, z} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hz : z ∈ convexHull ℝ ({x, y, z} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    exact hc.sum_mem (t := Finset.univ) (w := ![s, t, u]) (z := ![x, y, z])
      (by intro i _; fin_cases i <;> simpa) (by simpa [Fin.sum_univ_succ, add_assoc] using h1)
      (by intro i _; fin_cases i <;> simpa) |> fun h => by
        simpa [Fin.sum_univ_succ, add_assoc] using h
  · apply convexHull_min
    · intro p hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp, by simp⟩
    · intro p ⟨s, t, u, hs, ht, hu, h1, hp1, hp2⟩ q ⟨s', t', u', hs', ht', hu', h1', hq1, hq2⟩ a b ha hb hab
      refine ⟨a*s+b*s', a*t+b*t', a*u+b*u', by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
      · linear_combination a * h1 + b * h1' + hab
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, hp1, hq1]; ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, hp2, hq2]; ring


/-! ## Identifying the two planes -/

/-- coordinates as a linear equivalence -/
def eL : A.Plane ≃ₗ[ℝ] ℝ × ℝ where
  toFun p := (p 0, p 1)
  invFun q := !₂[q.1, q.2]
  map_add' p q := by simp
  map_smul' c p := by simp
  left_inv p := by
    ext i; fin_cases i <;> simp
  right_inv q := by simp

/-- coordinates as a measurable equivalence (the product of Lebesgue measures) -/
noncomputable def eM : A.Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem eM_apply (p : A.Plane) : eM p = (p 0, p 1) := rfl

theorem eM_vol : MeasurePreserving eM volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

/-- coordinates as a homeomorphism -/
noncomputable def e : A.Plane ≃ₜ ℝ × ℝ :=
  (eL.toContinuousLinearEquiv).toHomeomorph

theorem e_apply (p : A.Plane) : e p = (p 0, p 1) := rfl

theorem volume_image (S : Set A.Plane) : volume (e '' S) = volume S := by
  have : (e '' S) = eM.symm ⁻¹' S := by
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩
      show eM.symm (eM p) ∈ S
      rw [eM.symm_apply_apply]; exact hp
    · intro h; exact ⟨eM.symm q, h, eM.apply_symm_apply q⟩
  rw [this, (eM_vol.symm).measure_preimage_equiv]


theorem image_hull (a b c : A.Plane) :
    e '' convexHull ℝ {a, b, c} = B.triangle (e a) (e b) (e c) := by
  rw [triangle_eq_hull]
  have := eL.toLinearMap.image_convexHull ({a, b, c} : Set A.Plane)
  have h2 : (⇑eL.toLinearMap '' {a, b, c} : Set (ℝ × ℝ)) = {e a, e b, e c} := by
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]; rfl
  rw [h2] at this
  exact this

theorem collinear_iff_cross (x y z : ℝ × ℝ) :
    Collinear ℝ {x, y, z} ↔ B.cross x y z = 0 := by
  rw [collinear_iff_of_mem (p₀ := x) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv y (by simp)
    obtain ⟨s, hs⟩ := hv z (by simp)
    have h1 : y.1 = r * v.1 + x.1 := by simpa using congrArg Prod.fst hr
    have h2 : y.2 = r * v.2 + x.2 := by simpa using congrArg Prod.snd hr
    have h3 : z.1 = s * v.1 + x.1 := by simpa using congrArg Prod.fst hs
    have h4 : z.2 = s * v.2 + x.2 := by simpa using congrArg Prod.snd hs
    simp only [B.cross, h1, h2, h3, h4]; ring
  · intro h
    simp only [B.cross] at h
    by_cases hy : y = x
    · refine ⟨z - x, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hy]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨y - x, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · have hne : y.1 - x.1 ≠ 0 ∨ y.2 - x.2 ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hy (Prod.ext (by linarith [hc.1]) (by linarith [hc.2]))
        rcases hne with hne | hne
        · refine ⟨(p.1 - x.1) / (y.1 - x.1), ?_⟩
          ext
          · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
            field_simp; ring
          · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
            field_simp
            linear_combination h
        · refine ⟨(p.2 - x.2) / (y.2 - x.2), ?_⟩
          ext
          · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
            field_simp
            linear_combination -h
          · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
            field_simp; ring

theorem affInd_cross (x y z : ℝ × ℝ) :
    AffineIndependent ℝ ![x, y, z] ↔ B.cross x y z ≠ 0 := by
  rw [affineIndependent_iff_not_collinear_set, ne_eq, ← collinear_iff_cross]

theorem affInd_iff (a b c : A.Plane) :
    AffineIndependent ℝ ![a, b, c] ↔ B.cross (e a) (e b) (e c) ≠ 0 := by
  rw [← affInd_cross, ← (eL.toAffineEquiv).affineIndependent_iff]
  have : (eL.toAffineEquiv ∘ ![a, b, c]) = ![e a, e b, e c] := by
    funext i; fin_cases i <;> rfl
  rw [this]

theorem isPolygon_iff (S : Set A.Plane) : A.IsPolygon S ↔ B.IsPolygon (e '' S) := by
  constructor
  · rintro ⟨n, T, hn, hT, rfl⟩
    choose a b c hind hTe using hT
    refine ⟨n, fun i => e (a i), fun i => e (b i), fun i => e (c i), hn, ?_, ?_⟩
    · intro i; exact (affInd_iff _ _ _).1 (hind i)
    · rw [Set.image_iUnion]
      refine Set.iUnion_congr fun i => ?_
      rw [hTe i, image_hull]
  · rintro ⟨n, a, b, c, hn, hc, hP⟩
    refine ⟨n, fun i => convexHull ℝ {e.symm (a i), e.symm (b i), e.symm (c i)}, hn, ?_, ?_⟩
    · intro i
      exact ⟨_, _, _, (affInd_iff _ _ _).2 (by simpa using hc i), rfl⟩
    · apply e.injective.image_injective
      rw [hP, Set.image_iUnion]
      refine Set.iUnion_congr fun i => ?_
      rw [image_hull]; simp


/-! ## Isometries versus rigid motions -/

theorem rigid_of_isometry (f : A.Plane ≃ᵢ A.Plane) :
    B.IsRigidMotion (fun q => e (f (e.symm q))) := by
  let T := f.toRealAffineIsometryEquiv
  let L := T.linearIsometryEquiv
  have hf : ∀ p, f p = L p + f 0 := by
    intro p
    have := T.map_vadd 0 p
    simpa [T, L] using this
  set u : A.Plane := EuclideanSpace.single 0 1 with hu
  set v : A.Plane := EuclideanSpace.single 1 1 with hv
  have n0 : ‖L u‖ = 1 := by simp [hu]
  have n1 : ‖L v‖ = 1 := by simp [hv]
  have o : inner ℝ (L u) (L v) = 0 := by
    rw [LinearIsometryEquiv.inner_map_map]; simp [hu, hv, PiLp.inner_apply, Fin.sum_univ_two]
  have h1 : L u 0 ^ 2 + L u 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (L u)
    simp [n0, Fin.sum_univ_two] at this
    linarith
  have h3 : L v 0 ^ 2 + L v 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (L v)
    simp [n1, Fin.sum_univ_two] at this
    linarith
  have h2 : L u 0 * L v 0 + L u 1 * L v 1 = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at o
    linarith
  set α := L u 0
  set β := L u 1
  set γ := L v 0
  set δ := L v 1
  have hγ : γ = -(α * δ - β * γ) * β := by linear_combination α * h2 - γ * h1
  have hδ : δ = (α * δ - β * γ) * α := by linear_combination β * h2 - δ * h1
  have hε : (α * δ - β * γ) ^ 2 = 1 := by
    linear_combination (γ ^ 2 + δ ^ 2) * h1 + h3 - (α * γ + β * δ) * h2
  refine ⟨α, β, α * δ - β * γ, f 0 0, f 0 1, h1, ?_, ?_⟩
  · have : (α * δ - β * γ - 1) * (α * δ - β * γ + 1) = 0 := by linear_combination hε
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  · funext q
    have hq : e.symm q = q.1 • u + q.2 • v := by
      ext i; fin_cases i <;> simp [e, eL, hu, hv]
    have hfq : f (e.symm q) = L (q.1 • u + q.2 • v) + f 0 := by rw [← hq]; exact hf _
    rw [map_add, map_smul, map_smul] at hfq
    have c0 := congrArg (fun w : A.Plane => w 0) hfq
    have c1 := congrArg (fun w : A.Plane => w 1) hfq
    simp at c0 c1
    have c0' : (f (e.symm q)).ofLp 0 = _ := c0
    have c1' : (f (e.symm q)).ofLp 1 = _ := c1
    ext
    · simp only [e_apply, B.motion]
      change _ = q.1 * α + q.2 * γ + (f 0).ofLp 0 at c0'
      rw [c0']
      linear_combination q.2 * hγ
    · simp only [e_apply, B.motion]
      change _ = q.1 * β + q.2 * δ + (f 0).ofLp 1 at c1'
      rw [c1']
      linear_combination q.2 * hδ


theorem isometry_of_rigid (g : ℝ × ℝ → ℝ × ℝ) (hg : B.IsRigidMotion g) :
    ∃ f : A.Plane ≃ᵢ A.Plane, ∀ p, f p = e.symm (g (e p)) := by
  obtain ⟨α, β, ε, t₁, t₂, h1, hε, rfl⟩ := hg
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  let F : A.Plane → A.Plane := fun p => e.symm (B.motion α β ε t₁ t₂ (e p))
  let G : A.Plane → A.Plane := fun q =>
    !₂[α * (q 0 - t₁) + β * (q 1 - t₂), -ε * β * (q 0 - t₁) + ε * α * (q 1 - t₂)]
  have hFe : ∀ p, F p = !₂[α * p 0 - ε * β * p 1 + t₁, β * p 0 + ε * α * p 1 + t₂] := by
    intro p; ext i; fin_cases i <;> rfl
  have hGF : ∀ p, G (F p) = p := by
    intro p; rw [hFe]; ext i; fin_cases i <;> simp [G]
    · linear_combination (p 0) * h1
    · linear_combination ε ^ 2 * p 1 * h1 + p 1 * hε2
  have hFG : ∀ q, F (G q) = q := by
    intro q; rw [hFe]; ext i; fin_cases i <;> simp [G]
    · linear_combination (q 0 - t₁) * (h1 + β ^ 2 * hε2) - (q 1 - t₂) * α * β * hε2
    · linear_combination (q 1 - t₂) * (h1 + α ^ 2 * hε2) - (q 0 - t₁) * α * β * hε2
  have hiso : Isometry F := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp only [hFe, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    simp
    linear_combination ((x 0 - y 0) ^ 2) * h1 + ((x 1 - y 1) ^ 2) * (ε ^ 2 * h1 + hε2)
  refine ⟨⟨⟨F, G, hGF, hFG⟩, hiso⟩, fun p => rfl⟩


/-! ## Scissors congruence and the main equivalence -/

theorem piece_iff (X Y : Set A.Plane) :
    (∃ f : A.Plane ≃ᵢ A.Plane, f '' X = Y) ↔
      ∃ g, B.IsRigidMotion g ∧ e '' Y = g '' (e '' X) := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun q => e (f (e.symm q)), rigid_of_isometry f, ?_⟩
    rw [← Set.image_comp, ← Set.image_comp]
    simp [Function.comp_def]
  · rintro ⟨g, hg, h⟩
    obtain ⟨f, hf⟩ := isometry_of_rigid g hg
    refine ⟨f, ?_⟩
    apply e.injective.image_injective
    rw [h, ← Set.image_comp, ← Set.image_comp]
    congr 1
    funext p
    simp [Function.comp_def, hf]

theorem image_symm' (P : Set (ℝ × ℝ)) : e '' (e.symm '' P) = P := by
  rw [← Set.image_comp]; simp

theorem sc_iff (S S' : Set A.Plane) :
    A.ScissorsCongruent S S' ↔ B.ScissorsCongruent (e '' S) (e '' S') := by
  constructor
  · rintro ⟨k, X, Y, hX, hY, rfl, rfl, dX, dY, hf⟩
    refine ⟨k, fun i => e '' X i, fun i => e '' Y i, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun i => (isPolygon_iff _).1 (hX i)
    · rw [Set.image_iUnion]
    · intro i j hij
      rw [← e.image_interior, ← e.image_interior, Set.disjoint_image_iff e.injective]
      exact dX hij
    · exact fun i => (isPolygon_iff _).1 (hY i)
    · rw [Set.image_iUnion]
    · intro i j hij
      rw [← e.image_interior, ← e.image_interior, Set.disjoint_image_iff e.injective]
      exact dY hij
    · exact fun i => (piece_iff _ _).1 (hf i)
  · rintro ⟨k, P, Q, ⟨hP, hS, dP⟩, ⟨hQ, hS', dQ⟩, hg⟩
    refine ⟨k, fun i => e.symm '' P i, fun i => e.symm '' Q i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rw [isPolygon_iff, image_symm']; exact hP i
    · intro i; rw [isPolygon_iff, image_symm']; exact hQ i
    · apply e.injective.image_injective
      rw [hS, Set.image_iUnion]; simp only [image_symm']
    · apply e.injective.image_injective
      rw [hS', Set.image_iUnion]; simp only [image_symm']
    · intro i j hij
      simp only
      rw [← e.symm.image_interior, ← e.symm.image_interior, Set.disjoint_image_iff e.symm.injective]
      exact dP i j hij
    · intro i j hij
      simp only
      rw [← e.symm.image_interior, ← e.symm.image_interior, Set.disjoint_image_iff e.symm.injective]
      exact dQ i j hij
    · intro i
      rw [piece_iff, image_symm', image_symm']
      exact hg i

end TuriMath.WallaceBolyaiGerwien.Equiv

namespace TuriMath.WallaceBolyaiGerwien

open MeasureTheory Equiv in
/-- The two formalizations of Wallace–Bolyai–Gerwien are equivalent: the identification of the two
planes by coordinates carries polygons to polygons, decompositions to decompositions, isometries to
rigid motions and Lebesgue measure to Lebesgue measure. -/
theorem equiv : A.Statement ↔ B.Statement := by
  unfold A.Statement B.Statement
  constructor
  · intro h P Q hP hQ
    have hP' : A.IsPolygon (e.symm '' P) := (isPolygon_iff _).2 (by rwa [image_symm'])
    have hQ' : A.IsPolygon (e.symm '' Q) := (isPolygon_iff _).2 (by rwa [image_symm'])
    have := h _ _ hP' hQ'
    have hv : ∀ R : Set (ℝ × ℝ), volume (e.symm '' R) = volume R := fun R => by
      rw [← volume_image, image_symm']
    rw [sc_iff, image_symm', image_symm', hv, hv] at this
    exact this
  · intro h S S' hS hS'
    rw [sc_iff, ← volume_image S, ← volume_image S']
    exact h _ _ ((isPolygon_iff _).1 hS) ((isPolygon_iff _).1 hS')

end TuriMath.WallaceBolyaiGerwien
