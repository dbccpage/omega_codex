import Gln.GaussianModel.Ramanujan.Laminations.Theta.Solutions

noncomputable section

namespace RamanujanBound.Theta

open CategoryTheory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

variable {D D' : Type} [SmallCategory D] [Abelian D] [SmallCategory D'] [Abelian D'] {ι κ : Type} [Fintype ι] [Fintype κ] {W P Q P' Q' : D}
  {R : Type} [Ring R] (U : D ⥤ ModuleCat.{0} R) [U.Additive] {π : ι → (W ⟶ P)} {r : ι → κ → (P ⟶ Q)}

structure KerOn (π : ι → (W ⟶ P)) (r : ι → κ → (P ⟶ Q)) : Prop where
  zero (w) : (∀ i, U.map (π i) w = 0) → w = 0
  sum (w j) : ∑ i, U.map (r i j) (U.map (π i) w) = 0
  lift (q : ι → U.obj P) : (∀ j, ∑ i, U.map (r i j) (q i) = 0) → ∃ w, ∀ i, U.map (π i) w = q i

theorem sumEquiv_comp (u : W ⟶ ⨁ fun _ : ι => P) (w i) : sumEquiv U _ (U.map u w) i = U.map (u ≫ biproduct.π _ i) w := congr($(U.map_comp ..) w).symm

theorem kerOn_kernel [PreservesFiniteLimits U] [PreservesFiniteColimits U] (r : ι → κ → (P ⟶ Q)) :
    KerOn U (fun i => kernel.ι (biproduct.matrix r) ≫ biproduct.π _ i) r := by
  have e : Function.Exact (U.map (kernel.ι _)) (U.map (biproduct.matrix r)) := exact_map_elements U (ShortComplex.exact_kernel (biproduct.matrix r))
  refine ⟨fun w h => ?_, fun w j => ?_, fun q h => ?_⟩
  · exact (map_eq_zero_iff _ ((ModuleCat.mono_iff_injective (U.map (kernel.ι _))).1 inferInstance)).1
      ((sumEquiv U _).map_eq_zero_iff.1 (funext fun i => (sumEquiv_comp ..).trans (h i)))
  · simp only [← sumEquiv_comp]; rw [← sumEquiv_matrix, e.apply_apply_eq_zero, map_zero]; rfl
  · obtain ⟨q, rfl⟩ := (sumEquiv U fun _ => P).surjective q
    obtain ⟨w, rfl⟩ := (e q).1 ((sumEquiv U _).map_eq_zero_iff.1 (funext fun j => (sumEquiv_matrix ..).trans (h j)))
    exact ⟨w, fun i => (sumEquiv_comp ..).symm⟩

variable [SemiLength D] [SemiLength D'] {u : P ⟶ P}

def kerRank (r : ι → κ → (P ⟶ Q)) (u : P ⟶ P) : ℝ := rank (biproduct.lift fun i => (kernel.ι (biproduct.matrix r) ≫ biproduct.π _ i) ≫ u)

theorem KerOn.rank_lift (h : KerOn (FreydMitchellEmbedding D) π r) (u : P ⟶ P) : rank (biproduct.lift fun i => π i ≫ u) = kerRank r u := by
  have z : biproduct.lift π ≫ biproduct.matrix r = 0 :=
    biproduct.hom_ext _ _ fun j => by
      rw [Category.assoc, biproduct.matrix_π, biproduct.lift_desc]; exact hom_ext_elements (FreydMitchellEmbedding D) fun w => by simpa using h.sum w j
  have : Epi (kernel.lift _ _ z) := (epi_iff_elements (FreydMitchellEmbedding D) _).2 fun v => (h.lift _ ((kerOn_kernel (FreydMitchellEmbedding D) r).sum v)).imp fun w e =>
    sub_eq_zero.1 ((kerOn_kernel (FreydMitchellEmbedding D) r).zero _ fun i => by
      rw [map_sub, ← e, ← ModuleCat.comp_apply, ← Functor.map_comp, kernel.lift_ι_assoc, biproduct.lift_π, sub_self])
  rw [kerRank, ← rank_epi_comp (kernel.lift _ _ z)]; congr 1; ext; simp

theorem KerOn.rank_eq (h : KerOn (FreydMitchellEmbedding D) π r) {w : W ⟶ W} (e : ∀ i, w ≫ π i = π i ≫ u) : rank w = kerRank r u := by
  have := (mono_iff_elements (FreydMitchellEmbedding D) (biproduct.lift π)).2 ((injective_iff_map_eq_zero _).2 fun w e => h.zero w (lift_eq_zero e))
  rw [← h.rank_lift, ← rank_comp_mono w (biproduct.lift π)]; congr 1; ext; simp [e]

theorem kerRank_map (T : D ⥤ D') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] {c : ℝ} [Scales T c] (r : ι → κ → (P ⟶ Q)) (u) :
    kerRank (fun i j => T.map (r i j)) (T.map u) = c * kerRank r u := by
  have := comp_preservesFiniteLimits T (FreydMitchellEmbedding D')
  have := comp_preservesFiniteColimits T (FreydMitchellEmbedding D')
  have h := kerOn_kernel (T ⋙ FreydMitchellEmbedding D') r
  rw [← KerOn.rank_lift (π := fun i => T.map (kernel.ι (biproduct.matrix r) ≫ biproduct.π _ i)) ⟨h.1, h.2, h.3⟩, kerRank, ← rank_map T,
    ← rank_comp_mono (T.map _) (T.mapBiproduct _).hom, biproduct.map_lift_mapBiprod]
  simp only [T.map_comp]

theorem kerRank_congr {r' : ι → κ → (P' ⟶ Q')} {u'} (a : P ≅ P') (b : Q ≅ Q') (h : ∀ i j, r i j ≫ b.hom = a.hom ≫ r' i j) (e : u ≫ a.hom = a.hom ≫ u') :
    kerRank r u = kerRank r' u' := by
  refine rank_congr (kernel.mapIso _ _ (biproduct.mapIso fun _ => a) (biproduct.mapIso fun _ => b) (by ext; simp [h])) (biproduct.mapIso fun _ => a) ?_
  ext; simp [e]

theorem System.rank_map {k : Type} [CommRing k] {Y : Variety k} (S : System Y ι κ) {M : Y.Sheaf D} (u : M ⟶ M) (b) :
    rank ((S.map u).app b) = kerRank (fun i j => M.act (b + S.d) (b + S.e) (S.r i j)) (u.app _) :=
  (kerOn_kernel (FreydMitchellEmbedding D) _).rank_eq (S.map_π u b)

theorem System.rank_map_eq_mul_kerRank {k : Type} [CommRing k] {Y : Variety k} (S : System Y ι κ) (T : D ⥤ D') [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] {c : ℝ} [Scales T c] {M : Y.Sheaf D} (u : M ⟶ M) (b) :
    rank ((S.map ((GrMod.mapCoefficientsFunctor _ T).map u)).app b) = c * kerRank (fun i j => M.act (b + S.d) (b + S.e) (S.r i j)) (u.app _) := by
  rw [S.rank_map, ← kerRank_map T]; rfl

end RamanujanBound.Theta
