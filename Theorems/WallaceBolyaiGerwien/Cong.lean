import Theorems.WallaceBolyaiGerwien.Basic
import Theorems.WallaceBolyaiGerwien.SpecCut
import Theorems.WallaceBolyaiGerwien.SpecRM

/-!
# The congruence relation `Cong`: reflexive, symmetric, transitive, additive.
-/

namespace TuriMath.WallaceBolyaiGerwien.P

open MeasureTheory

theorem rigid_injective {g : Pt → Pt} (hg : B.IsRigidMotion g) : Function.Injective g := by
  obtain ⟨g', _, h1, _⟩ := rigid_symm hg
  intro x y h
  have := congrArg g' h
  rwa [h1, h1] at this

theorem rigid_image_image {g g' : Pt → Pt} (h1 : ∀ x, g' (g x) = x) (S : Set Pt) :
    g' '' (g '' S) = S := by
  rw [Set.image_image]; simp [h1]

theorem disjoint_interior_image_rigid {g : Pt → Pt} (hg : B.IsRigidMotion g) {A C : Set Pt}
    (h : Disjoint (interior A) (interior C)) :
    Disjoint (interior (g '' A)) (interior (g '' C)) := by
  rw [interior_image_rigid hg, interior_image_rigid hg]
  exact (Set.disjoint_image_iff (rigid_injective hg)).2 h

/-- Refining a decomposition: if `Qi` is covered by the regular sets `Qj`, and `W j` contains the
overlap of interiors, then the `W j` cover `Qi`. -/
theorem cover_refine {κ : Type} [Fintype κ] {Qi : Set Pt} {Qj W : κ → Set Pt} (hQi : Tri Qi)
    (hQj : ∀ j, Tri (Qj j)) (hW : ∀ j, Tri (W j)) (hcov : Qi ⊆ ⋃ j, Qj j)
    (hWint : ∀ j, interior Qi ∩ interior (Qj j) ⊆ W j) : Qi ⊆ ⋃ j, W j := by
  have hF : IsClosed (⋃ j, W j) := isClosed_iUnion_of_finite fun j => (hW j).isClosed
  have h1 : interior Qi ⊆ ⋃ j, W j := by
    intro q hq
    by_contra hqF
    have hU : IsOpen (interior Qi ∩ (⋃ j, W j)ᶜ) := isOpen_interior.inter hF.isOpen_compl
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (interior_subset hq))
    have hcl := (hQj j).subset_closure_interior hj
    rw [mem_closure_iff] at hcl
    obtain ⟨r, hr1, hr2⟩ := hcl _ hU ⟨hq, hqF⟩
    exact hr1.2 (Set.mem_iUnion.2 ⟨j, hWint j ⟨hr1.1, hr2⟩⟩)
  intro p hp
  have := hQi.subset_closure_interior hp
  have h2 : closure (interior Qi) ⊆ ⋃ j, W j := closure_minimal h1 hF
  exact h2 this

theorem Cong.left_Tri {X Y : Set Pt} (h : Cong X Y) : Tri X := by
  obtain ⟨ι, _, P, Q, hP, hQ, rfl, rfl, dP, dQ, _⟩ := h
  exact Tri_iUnion P hP dP

theorem Cong.right_Tri {X Y : Set Pt} (h : Cong X Y) : Tri Y := by
  obtain ⟨ι, _, P, Q, hP, hQ, rfl, rfl, dP, dQ, _⟩ := h
  exact Tri_iUnion Q hQ dQ

theorem Cong.symm {X Y : Set Pt} (h : Cong X Y) : Cong Y X := by
  obtain ⟨ι, inst, P, Q, hP, hQ, hX, hY, dP, dQ, hg⟩ := h
  refine ⟨ι, inst, Q, P, hQ, hP, hY, hX, dQ, dP, fun i => ?_⟩
  obtain ⟨g, hg1, hg2⟩ := hg i
  obtain ⟨g', hg', h1, h2⟩ := rigid_symm hg1
  exact ⟨g', hg', by rw [hg2, rigid_image_image h1]⟩

theorem Cong.refl {X : Set Pt} (hX : Tri X) : Cong X X :=
  ⟨Unit, inferInstance, fun _ => X, fun _ => X, fun _ => hX, fun _ => hX,
    (Set.iUnion_const _).symm, (Set.iUnion_const _).symm,
    fun i j h => absurd (Subsingleton.elim i j) h, fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ => ⟨id, rigid_id, by simp⟩⟩

theorem Cong.of_rigid {X : Set Pt} {g : Pt → Pt} (hX : Tri X) (hg : B.IsRigidMotion g) :
    Cong X (g '' X) :=
  ⟨Unit, inferInstance, fun _ => X, fun _ => g '' X, fun _ => hX, fun _ => Tri_image hX hg,
    (Set.iUnion_const _).symm, (Set.iUnion_const _).symm,
    fun i j h => absurd (Subsingleton.elim i j) h, fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ => ⟨g, hg, rfl⟩⟩

theorem disj_sigma {κ : Type} (ι : κ → Type) (X : κ → Set Pt) (P : (k : κ) → ι k → Set Pt)
    (hsub : ∀ k i, P k i ⊆ X k)
    (hin : ∀ k i j, i ≠ j → Disjoint (interior (P k i)) (interior (P k j)))
    (hd : ∀ k l, k ≠ l → Disjoint (interior (X k)) (interior (X l))) :
    ∀ p q : (Σ k, ι k), p ≠ q → Disjoint (interior (P p.1 p.2)) (interior (P q.1 q.2)) := by
  rintro ⟨k, i⟩ ⟨l, j⟩ hne
  by_cases hkl : k = l
  · subst hkl
    have hij : i ≠ j := fun h => hne (by rw [h])
    exact hin k i j hij
  · exact (hd k l hkl).mono (interior_mono (hsub k i)) (interior_mono (hsub l j))

theorem Cong.sum {κ : Type} [Fintype κ] (X Y : κ → Set Pt) (h : ∀ k, Cong (X k) (Y k))
    (hX : ∀ k l, k ≠ l → Disjoint (interior (X k)) (interior (X l)))
    (hY : ∀ k l, k ≠ l → Disjoint (interior (Y k)) (interior (Y l))) :
    Cong (⋃ k, X k) (⋃ k, Y k) := by
  choose ι hι P Q hP hQ hXe hYe dP dQ hg using h
  refine ⟨Σ k, ι k, inferInstance, fun p => P p.1 p.2, fun p => Q p.1 p.2, fun p => hP p.1 p.2,
    fun p => hQ p.1 p.2, ?_, ?_, ?_, ?_, fun p => hg p.1 p.2⟩
  · exact (Set.iUnion_congr hXe).trans (Set.iUnion_sigma (fun p => P p.1 p.2)).symm
  · exact (Set.iUnion_congr hYe).trans (Set.iUnion_sigma (fun p => Q p.1 p.2)).symm
  · exact disj_sigma ι X P (fun k i => by rw [hXe k]; exact Set.subset_iUnion (P k) i) dP hX
  · exact disj_sigma ι Y Q (fun k i => by rw [hYe k]; exact Set.subset_iUnion (Q k) i) dQ hY


theorem Cong.trans {X Y Z : Set Pt} (h1 : Cong X Y) (h2 : Cong Y Z) : Cong X Z := by
  obtain ⟨ι, _, P, Q, hP, hQ, hX, hY, dP, dQ, hg⟩ := h1
  obtain ⟨ι', _, Q', R, hQ', hR, hY', hZ, dQ', dR, hh⟩ := h2
  choose W hWT hWsub hWint using
    (fun p : ι × ι' => Tri_inter (hQ p.1) (hQ' p.2))
  have hQeq : ∀ i, Q i = ⋃ j, W (i, j) := by
    intro i
    apply Set.Subset.antisymm
    · have hcov : Q i ⊆ ⋃ j, Q' j := by
        rw [← hY', hY]; exact Set.subset_iUnion Q i
      exact cover_refine (hQ i) hQ' (fun j => hWT (i, j)) hcov (fun j => hWint (i, j))
    · exact Set.iUnion_subset fun j => (hWsub (i, j)).trans Set.inter_subset_left
  have hQ'eq : ∀ j, Q' j = ⋃ i, W (i, j) := by
    intro j
    apply Set.Subset.antisymm
    · have hcov : Q' j ⊆ ⋃ i, Q i := by
        rw [← hY, hY']; exact Set.subset_iUnion Q' j
      refine cover_refine (hQ' j) hQ (fun i => hWT (i, j)) hcov (fun i => ?_)
      rw [Set.inter_comm]; exact hWint (i, j)
    · exact Set.iUnion_subset fun i => (hWsub (i, j)).trans Set.inter_subset_right
  choose g hgr hgQ using hg
  choose h' hhr hhR using hh
  choose gi hgir hgi1 hgi2 using fun i => rigid_symm (hgr i)
  have hPeq : ∀ i, P i = gi i '' Q i := by
    intro i; rw [hgQ i, rigid_image_image (hgi1 i)]
  refine ⟨ι × ι', inferInstance, fun p => gi p.1 '' W p, fun p => h' p.2 '' W p,
    fun p => Tri_image (hWT p) (hgir p.1), fun p => Tri_image (hWT p) (hhr p.2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hX, Set.iUnion_prod']
    refine Set.iUnion_congr fun i => ?_
    rw [hPeq i, hQeq i, Set.image_iUnion]
  · have : (⋃ j, R j) = ⋃ j, ⋃ i, h' j '' W (i, j) :=
      Set.iUnion_congr fun j => by rw [hhR j, hQ'eq j, Set.image_iUnion]
    rw [hZ, this, Set.iUnion_prod']
    exact Set.iUnion_comm _
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    simp only
    by_cases hii : i = i'
    · subst hii
      have hjj : j ≠ j' := fun h => hne (by rw [h])
      apply disjoint_interior_image_rigid (hgir i)
      exact (dQ' j j' hjj).mono
        (interior_mono ((hWsub (i, j)).trans Set.inter_subset_right))
        (interior_mono ((hWsub (i, j')).trans Set.inter_subset_right))
    · have s1 : gi i '' W (i, j) ⊆ P i := by
        rw [hPeq i]; exact Set.image_mono ((hWsub (i, j)).trans Set.inter_subset_left)
      have s2 : gi i' '' W (i', j') ⊆ P i' := by
        rw [hPeq i']; exact Set.image_mono ((hWsub (i', j')).trans Set.inter_subset_left)
      exact (dP i i' hii).mono (interior_mono s1) (interior_mono s2)
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    simp only
    by_cases hjj : j = j'
    · subst hjj
      have hii : i ≠ i' := fun h => hne (by rw [h])
      apply disjoint_interior_image_rigid (hhr j)
      exact (dQ i i' hii).mono
        (interior_mono ((hWsub (i, j)).trans Set.inter_subset_left))
        (interior_mono ((hWsub (i', j)).trans Set.inter_subset_left))
    · have s1 : h' j '' W (i, j) ⊆ R j := by
        rw [hhR j]; exact Set.image_mono ((hWsub (i, j)).trans Set.inter_subset_right)
      have s2 : h' j' '' W (i', j') ⊆ R j' := by
        rw [hhR j']; exact Set.image_mono ((hWsub (i', j')).trans Set.inter_subset_right)
      exact (dR j j' hjj).mono (interior_mono s1) (interior_mono s2)
  · rintro ⟨i, j⟩
    refine ⟨h' j ∘ g i, rigid_comp (hhr j) (hgr i), ?_⟩
    simp only
    rw [Set.image_comp, rigid_image_image (hgi2 i)]

end TuriMath.WallaceBolyaiGerwien.P
