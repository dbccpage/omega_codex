import Gln.Results.AllFields.TensorMotives.Steps

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

attribute [local irreducible] Variety.Coh Variety.pull Variety.mul Variety.one Variety.integral Variety.degree Motive.π Motive.ρ Motive.Hom.app Alg gal hom

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] {W X Y T : Variety k} {v : Place E}

theorem cross_apply (Q : W.Product X Y) (x y) : Q.cross v x y = W.mul v (Variety.pull Q.fst v x) (Variety.pull Q.snd v y) := rfl

def lift (Q : W.Product X Y) (a : T ⟶ X) (b : T ⟶ Y) : T ⟶ W :=
  ⟨Q.isPullback.lift a.1 b.1 (a.2.trans b.2.symm), (congrArg _ Q.fst.2.symm).trans ((Q.isPullback.lift_fst_assoc _ _ _ _).trans a.2)⟩

theorem lift_fst (Q : W.Product X Y) (a : T ⟶ X) (b : T ⟶ Y) : lift Q a b ≫ Q.fst = a := Subtype.ext (Q.isPullback.lift_fst _ _ _)

theorem lift_snd (Q : W.Product X Y) (a : T ⟶ X) (b : T ⟶ Y) : lift Q a b ≫ Q.snd = b := Subtype.ext (Q.isPullback.lift_snd _ _ _)

def toPoint (X P : Variety k) [IsIso P.f] : X ⟶ P := ⟨X.f ≫ inv P.f, by simp⟩

namespace TensorMotiveProperties

variable (K : TensorMotiveProperties k E)
include K

theorem pull_pull (a : W ⟶ Y) (b : Y ⟶ X) (x) : Variety.pull a v (Variety.pull b v x) = Variety.pull (a ≫ b) v x := by
  rw [K.ring.pull_comp, LinearMap.comp_apply]

theorem pull_lift (Q : W.Product X Y) (a : T ⟶ X) (b : T ⟶ Y) (x y) :
    Variety.pull (lift Q a b) v (Q.cross v x y) = T.mul v (Variety.pull a v x) (Variety.pull b v y) := by
  rw [cross_apply, K.ring.pull_mul, K.pull_pull, K.pull_pull, lift_fst, lift_snd]

theorem cross_ext (Q : W.Product X Y) {A : Type} [AddCommGroup A] [Module (PadicAlgCl v.ℓ) A] {f g : W.Coh v →ₗ[PadicAlgCl v.ℓ] A}
    (h : ∀ x y, f (Q.cross v x y) = g (Q.cross v x y)) : f = g :=
  (LinearMap.cancel_right (K.products.kunneth Q v).2).1 (TensorProduct.ext' h)

theorem degree_ext {A : Type} [AddCommGroup A] [Module (PadicAlgCl v.ℓ) A] {f g : X.Coh v →ₗ[PadicAlgCl v.ℓ] A}
    (h : ∀ i : ℕ, ∀ x ∈ X.degree v i, f x = g x) : f = g := by
  refine LinearMap.eqLocus_eq_top.1 (top_le_iff.1 ((K.ring.internal X v).submodule_iSup_eq_top.ge.trans (iSup_le fun n => ?_)))
  rcases lt_or_ge n 0 with c | c
  · rw [K.ring.degree_bot X v n (.inl c)]
    exact bot_le
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le c
    exact h i

theorem pull_mem (a : Y ⟶ X) {n : ℤ} {x} (h : x ∈ X.degree v n) : Variety.pull a v x ∈ Y.degree v n := by
  simpa using K.ring.graded (K.ring.pull a) v n x h

theorem π_mem (M : Motive k E) {n : ℤ} {x} (h : x ∈ M.X.degree v n) : M.π v x ∈ M.X.degree v n := by
  simpa using K.ring.graded (K.basic.alg M) v n x h

theorem cross_mem (Q : W.Product X Y) {i j : ℤ} {x y} (hx : x ∈ X.degree v i) (hy : y ∈ Y.degree v j) : Q.cross v x y ∈ W.degree v (i + j) :=
  K.ring.mul_mem W v i j _ (K.pull_mem _ hx) _ (K.pull_mem _ hy)

theorem cross_mul (Q : W.Product X Y) {i j : ℕ} (x : X.Coh v) {y : Y.Coh v} {x' : X.Coh v} (y' : Y.Coh v) (hy : y ∈ Y.degree v i) (hx : x' ∈ X.degree v j) :
    W.mul v (Q.cross v x y) (Q.cross v x' y') = (-1) ^ (i * j) • Q.cross v (X.mul v x x') (Y.mul v y y') := by
  simp only [cross_apply, K.ring.pull_mul, K.ring.assoc]
  rw [← K.ring.assoc W v (Variety.pull Q.snd v y), K.ring.comm W v i j _ (K.pull_mem _ hy) _ (K.pull_mem _ hx), map_zsmul, LinearMap.smul_apply, map_zsmul, K.ring.assoc]

theorem gal_cross (Q : W.Product X Y) (g x y) : gal W v g (Q.cross v x y) = Q.cross v (gal X v g x) (gal Y v g y) := by
  rw [cross_apply, cross_apply, K.ring.galois_mul, K.ring.galois_comm (K.ring.pull _), K.ring.galois_comm (K.ring.pull _), zpow_zero, one_smul, one_smul]

theorem π_π (M : Motive k E) (x) : M.π v (M.π v x) = M.π v x := LinearMap.congr_fun (K.basic.idem M v) x

theorem π_app {M N : Motive k E} (u : M.Hom N) (x) : N.π v (u.app v x) = u.app v x := by
  rw [← K.basic.comp_app u v, LinearMap.comp_apply, K.π_π]

theorem app_π {M N : Motive k E} (u : M.Hom N) (x) : u.app v (M.π v x) = u.app v x := by
  rw [← K.basic.comp_app u v, LinearMap.comp_apply, LinearMap.comp_apply, K.π_π, LinearMap.comp_apply, LinearMap.comp_apply]

theorem app_ρ {M N : Motive k E} (u : M.Hom N) (g x) : u.app v (M.ρ v g x) = N.ρ v g (u.app v x) := by
  rw [K.basic.ρ, K.basic.ρ, LinearMap.smul_apply, LinearMap.smul_apply, K.ring.galois_comm (K.basic.alg_app u), smul_smul, ← zpow_add₀ ((K.basic.χ v).2 g g).1,
    add_sub_cancel, map_smul]

theorem exists_hom {M N : Motive k E} {u : Fam E M.X N.X} {r : ℤ} (a : Alg r u) (e : M.m - N.m = r) : ∃ w : M.Hom N, ∀ v x, w.app v x = N.π v (u v (M.π v x)) :=
  ⟨hom (fun v => N.π v ∘ₗ u v ∘ₗ M.π v) (K.ring.comp (K.ring.comp (K.basic.alg M) a rfl) (K.basic.alg N) (by omega))
    fun v => LinearMap.ext fun x => by simp only [LinearMap.comp_apply, K.π_π], fun v x => by rw [K.basic.hom_app]; rfl⟩

end TensorMotiveProperties

namespace Pinned

variable [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]
  {φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N} {Q : ∀ M N : Motive k E, (M ⊗ N).X.Product M.X N.X} (P : Pinned φ Q) (K : TensorMotiveProperties k E) {M N M' N' : Motive k E}

include K in
omit [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)] in
theorem ext (φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N) {u u' : M ⟶ N} (h : ∀ v, (φ _ _ u).app v = (φ _ _ u').app v) : u = u' := (φ _ _).injective (K.basic.ext _ _ h)

include K in
omit [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)] in
theorem exists_hom (φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N) {u : Fam E M.X N.X} {r : ℤ} (a : Alg r u) (e : M.m - N.m = r) :
    ∃ w : M ⟶ N, ∀ v x, (φ _ _ w).app v x = N.π v (u v (M.π v x)) := by
  obtain ⟨w, h⟩ := K.exists_hom a e
  exact ⟨(φ _ _).symm w, fun v x => by rw [Equiv.apply_symm_apply, h]⟩

include P

theorem comp_apply {M N R : Motive k E} (u : M ⟶ N) (w : N ⟶ R) (x) : (φ _ _ (u ≫ w)).app v x = (φ _ _ w).app v ((φ _ _ u).app v x) := by
  rw [P.comp, LinearMap.comp_apply]

theorem app_add (u u' : M ⟶ N) : (φ _ _ (u + u')).app v = (φ _ _ u).app v + (φ _ _ u').app v := by
  simpa using P.add u u' 1 v

theorem app_zero : (φ M N 0).app v = 0 := by
  simpa using P.app_add (v := v) (0 : M ⟶ N) 0

theorem app_smul (a : E) (u : M ⟶ N) : (φ _ _ (a • u)).app v = v.j a • (φ _ _ u).app v := by
  simpa [P.app_zero] using P.add u 0 a v

theorem tensor_m (M N : Motive k E) : (M ⊗ N).m = M.m + N.m := (P.tensor (𝟙 M) (𝟙 N)).1

theorem tensor_π (x y) : (M ⊗ N).π v ((Q M N).cross v x y) = (Q M N).cross v (M.π v x) (N.π v y) := by
  rw [← P.id, ← id_tensorHom_id, (P.tensor _ _).2, P.id, P.id]

theorem whiskerLeft (w : N ⟶ N') (x y) : (φ _ _ (M ◁ w)).app v ((Q M N).cross v x y) = (Q M N').cross v (M.π v x) ((φ _ _ w).app v y) := by
  rw [← id_tensorHom, (P.tensor _ _).2, P.id]

theorem whiskerRight (u : M ⟶ M') (x y) : (φ _ _ (u ▷ N)).app v ((Q M N).cross v x y) = (Q M' N).cross v ((φ _ _ u).app v x) (N.π v y) := by
  rw [← tensorHom_id, (P.tensor _ _).2, P.id]

end Pinned

end MainClauses.ArithmeticGeometry.Chow.Tensor
