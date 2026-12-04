import Theorems.WallaceBolyaiGerwien.Basic

/-! # Rigid motions of `ℝ × ℝ`: closure properties, images of triangles. -/

namespace TuriMath.WallaceBolyaiGerwien.P

open MeasureTheory

theorem rigid_id : B.IsRigidMotion id := B.id_isRigidMotion

theorem rigid_comp {g h : Pt → Pt} (hg : B.IsRigidMotion g) (hh : B.IsRigidMotion h) :
    B.IsRigidMotion (g ∘ h) := by
  obtain ⟨α, β, ε, t₁, t₂, h1, hε, rfl⟩ := hg
  obtain ⟨α', β', ε', s₁, s₂, h1', hε', rfl⟩ := hh
  refine ⟨α * α' - ε * β * β', β * α' + ε * α * β', ε * ε', α * s₁ - ε * β * s₂ + t₁,
    β * s₁ + ε * α * s₂ + t₂, ?_, ?_, ?_⟩
  all_goals rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
  all_goals first
    | (linear_combination (α' ^ 2 + β' ^ 2) * h1 + h1')
    | (norm_num; done)
    | (funext p; simp only [Function.comp, B.motion, Prod.mk.injEq]; constructor <;> ring)

theorem rigid_symm {g : Pt → Pt} (hg : B.IsRigidMotion g) :
    ∃ g' : Pt → Pt, B.IsRigidMotion g' ∧ (∀ x, g' (g x) = x) ∧ (∀ x, g (g' x) = x) := by
  obtain ⟨α, β, ε, t₁, t₂, h1, hε, rfl⟩ := hg
  refine ⟨B.motion α (-ε * β) ε (-(α * t₁ + β * t₂)) (ε * β * t₁ - ε * α * t₂), ?_, ?_, ?_⟩
  · refine ⟨α, -ε * β, ε, _, _, ?_, hε, rfl⟩
    rcases hε with rfl | rfl <;> linear_combination h1
  · intro x
    rcases hε with rfl | rfl <;> (ext <;> simp only [B.motion] <;>
      first | linear_combination (x.1) * h1 | linear_combination (x.2) * h1)
  · intro x
    rcases hε with rfl | rfl <;> (ext <;> simp only [B.motion] <;> first | linear_combination (x.1 - t₁) * h1 | linear_combination (x.2 - t₂) * h1)

theorem rigid_translate (v : Pt) : B.IsRigidMotion (fun p => p + v) :=
  ⟨1, 0, 1, v.1, v.2, by norm_num, Or.inl rfl, by funext p; exact Prod.ext (by simp [B.motion]) (by simp [B.motion])⟩

theorem rigid_pointRefl (c : Pt) : B.IsRigidMotion (fun p => c - p) :=
  ⟨-1, 0, 1, c.1, c.2, by norm_num, Or.inl rfl, by funext p; exact Prod.ext (by simp [B.motion]; ring) (by simp [B.motion]; ring)⟩

theorem continuous_motion (α β ε t₁ t₂ : ℝ) : Continuous (B.motion α β ε t₁ t₂) := by
  unfold B.motion; fun_prop

theorem rigid_continuous {g : Pt → Pt} (hg : B.IsRigidMotion g) : Continuous g := by
  obtain ⟨α, β, ε, t₁, t₂, _, _, rfl⟩ := hg
  exact continuous_motion _ _ _ _ _

theorem rigid_injective {g : Pt → Pt} (hg : B.IsRigidMotion g) : Function.Injective g := by
  obtain ⟨g', _, h1, _⟩ := rigid_symm hg
  intro x y h
  have := congrArg g' h
  rwa [h1, h1] at this

/-- A rigid motion as a homeomorphism. -/
noncomputable def rigidHomeo {g : Pt → Pt} (hg : B.IsRigidMotion g) : Pt ≃ₜ Pt :=
  have h := rigid_symm hg
  { toFun := g
    invFun := h.choose
    left_inv := h.choose_spec.2.1
    right_inv := h.choose_spec.2.2
    continuous_toFun := rigid_continuous hg
    continuous_invFun := rigid_continuous h.choose_spec.1 }

theorem interior_image_rigid {g : Pt → Pt} (hg : B.IsRigidMotion g) (S : Set Pt) :
    interior (g '' S) = g '' interior S :=
  ((rigidHomeo hg).image_interior S).symm

theorem motion_image_triangle {g : Pt → Pt} (hg : B.IsRigidMotion g) (a b c : Pt) :
    g '' B.triangle a b c = B.triangle (g a) (g b) (g c) := by
  obtain ⟨α, β, ε, t₁, t₂, _, _, rfl⟩ := hg
  ext q; constructor
  · rintro ⟨p, ⟨s, t, u, hs, ht, hu, hsum, h1, h2⟩, rfl⟩
    refine ⟨s, t, u, hs, ht, hu, hsum, ?_, ?_⟩
    · simp only [B.motion, h1, h2]; linear_combination (-t₁) * hsum
    · simp only [B.motion, h1, h2]; linear_combination (-t₂) * hsum
  · rintro ⟨s, t, u, hs, ht, hu, hsum, h1, h2⟩
    refine ⟨(s * a.1 + t * b.1 + u * c.1, s * a.2 + t * b.2 + u * c.2),
      ⟨s, t, u, hs, ht, hu, hsum, rfl, rfl⟩, ?_⟩
    exact Prod.ext (by simp only [B.motion, h1]; linear_combination (-t₁) * hsum)
      (by simp only [B.motion, h2]; linear_combination (-t₂) * hsum)

theorem cross_rigid {g : Pt → Pt} (hg : B.IsRigidMotion g) (a b c : Pt) :
    B.cross (g a) (g b) (g c) ≠ 0 ↔ B.cross a b c ≠ 0 := by
  obtain ⟨α, β, ε, t₁, t₂, h1, hε, rfl⟩ := hg
  have : B.cross (B.motion α β ε t₁ t₂ a) (B.motion α β ε t₁ t₂ b) (B.motion α β ε t₁ t₂ c)
      = ε * B.cross a b c := by
    simp only [B.cross, B.motion]
    linear_combination (ε * ((b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2))) * h1
  rw [this]
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  exact ⟨fun h h' => h (by rw [h']; ring), fun h => mul_ne_zero hε0 h⟩

theorem Tri_image {X : Set Pt} {g : Pt → Pt} (hX : Tri X) (hg : B.IsRigidMotion g) :
    Tri (g '' X) := by
  obtain ⟨ι, _, T, hgood, hd, rfl⟩ := hX
  refine ⟨ι, inferInstance, fun i => (g (T i).1, g (T i).2.1, g (T i).2.2), ?_, ?_, ?_⟩
  · intro i
    exact (cross_rigid hg _ _ _).2 (hgood i)
  · intro i j hij
    have key : ∀ k, tri (g (T k).1, g (T k).2.1, g (T k).2.2) = g '' tri (T k) := fun k =>
      (motion_image_triangle hg _ _ _).symm
    rw [key, key, interior_image_rigid hg, interior_image_rigid hg,
      Set.disjoint_image_iff (rigid_injective hg)]
    exact hd i j hij
  · rw [Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    exact (motion_image_triangle hg _ _ _)

end TuriMath.WallaceBolyaiGerwien.P
