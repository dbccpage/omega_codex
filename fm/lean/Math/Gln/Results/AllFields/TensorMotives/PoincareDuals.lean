import Gln.Results.AllFields.TensorMotives.Symmetry

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory TensorProduct

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

theorem Diagonal.exists_motive {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] {X : Variety k} {q : Fam E X X} (a : Alg 0 q) (b : ∀ v, q v ∘ₗ q v = q v) (m : ℤ) :
    ∃ p a b, q = Motive.π ⟨X, p, m, a, b⟩ := ⟨proj q, a, b, rfl⟩

attribute [local irreducible] Variety.Coh Variety.pull Variety.mul Variety.one Variety.integral Variety.degree Motive.π Motive.ρ Motive.Hom.app Alg gal hom Variety.Product.cross

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]
  {φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N} {Q : ∀ M N : Motive k E, (M ⊗ N).X.Product M.X N.X} (K : TensorMotiveProperties k E) (P : Pinned φ Q)

namespace Diagonal

section

omit [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]

variable {W X : Variety k} {v : Place E} {A : Type} [AddCommGroup A] [Module (PadicAlgCl v.ℓ) A] (R : W.Product X X) {δ : W.Coh v}

include K

theorem exists_lift (B : X.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v →ₗ[PadicAlgCl v.ℓ] A) : ∃ L : W.Coh v →ₗ[PadicAlgCl v.ℓ] A, ∀ x y, L (R.cross v x y) = B x y :=
  ⟨TensorProduct.lift B ∘ₗ (LinearEquiv.ofBijective _ (K.products.kunneth R v)).symm.toLinearMap, fun x y =>
    congrArg (TensorProduct.lift B) ((LinearEquiv.ofBijective _ (K.products.kunneth R v)).symm_apply_apply (x ⊗ₜ y))⟩

theorem parity {i j : ℕ} {x y : X.Coh v} (hx : x ∈ X.degree v i) (hy : y ∈ X.degree v j) :
    X.integral v (X.mul v x y) = 0 ∨ (-1 : ℤ) ^ i = (-1) ^ j := by
  by_cases c : (i + j : ℤ) = 2 * X.d
  · exact .inr (neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega))
  · exact .inl (K.ring.integral_zero X v _ c _ (K.ring.mul_mem X v i j x hx y hy))

theorem right (h : ∀ a b, W.integral v (W.mul v δ (R.cross v a b)) = X.integral v (X.mul v a b)) {j : ℕ} {b : X.Coh v} (hb : b ∈ X.degree v j)
    {L : W.Coh v →ₗ[PadicAlgCl v.ℓ] A} (g : X.Coh v →ₗ[PadicAlgCl v.ℓ] A) (e : ∀ x y, L (R.cross v x y) = X.integral v (X.mul v y b) • g x) : L δ = g b := by
  obtain ⟨C, hC⟩ := exists_lift K R ((X.integral v ∘ₗ (X.mul v).flip b).smulRight LinearMap.id).flip
  replace hC (x y) : C (R.cross v x y) = X.integral v (X.mul v y b) • x := hC x y
  rw [K.cross_ext R (f := L) (g := g ∘ₗ C) fun x y => by rw [e, LinearMap.comp_apply, hC, map_smul]]
  refine congrArg g (sub_eq_zero.1 ((K.ring.perfect X v _).1 (LinearMap.congr_fun (K.degree_ext (f := X.integral v ∘ₗ X.mul v (C δ - b)) (g := 0) fun i a ha => ?_))))
  have key := Braid.ext₂ K R (f := X.integral v ∘ₗ (X.mul v).flip a ∘ₗ C) (g := (-1 : ℤ) ^ (j * i) • W.integral v ∘ₗ (W.mul v).flip (R.cross v a b))
    fun _ l x _ y hy => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply, hC, K.cross_mul R x b hy ha, map_smul, map_zsmul, K.products.fubini]
      rcases parity K hy hb with c | c
      · simp [c]
      · rw [pow_mul _ l, c, ← pow_mul, smul_smul, ← mul_pow]
        simp [mul_comm]
  have := LinearMap.congr_fun key δ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply, h] at this
  simp only [LinearMap.comp_apply, map_sub, LinearMap.sub_apply, this, K.ring.comm X v j i b hb a ha, map_zsmul, sub_self, LinearMap.zero_apply]

theorem left (h : ∀ a b, W.integral v (W.mul v (R.cross v a b) δ) = X.integral v (X.mul v a b)) {i : ℕ} {a : X.Coh v} (ha : a ∈ X.degree v i)
    {L : W.Coh v →ₗ[PadicAlgCl v.ℓ] A} (g : X.Coh v →ₗ[PadicAlgCl v.ℓ] A) (e : ∀ x y, L (R.cross v x y) = X.integral v (X.mul v a x) • g y) : L δ = g a := by
  obtain ⟨C, hC⟩ := exists_lift K R ((X.integral v ∘ₗ X.mul v a).smulRight LinearMap.id)
  replace hC (x y) : C (R.cross v x y) = X.integral v (X.mul v a x) • y := hC x y
  rw [K.cross_ext R (f := L) (g := g ∘ₗ C) fun x y => by rw [e, LinearMap.comp_apply, hC, map_smul]]
  refine congrArg g (sub_eq_zero.1 ((K.ring.perfect X v _).2 (LinearMap.congr_fun (K.degree_ext (f := X.integral v ∘ₗ (X.mul v).flip (C δ - a)) (g := 0) fun j b hb => ?_))))
  have key := Braid.ext₂ K R (f := X.integral v ∘ₗ X.mul v b ∘ₗ C) (g := (-1 : ℤ) ^ (j * i) • W.integral v ∘ₗ W.mul v (R.cross v a b))
    fun l _ x hx y _ => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, hC, K.cross_mul R a y hb hx, map_smul, map_zsmul, K.products.fubini]
      rcases parity K ha hx with c | c
      · simp [c]
      · rw [pow_mul' _ j l, ← c, ← pow_mul', smul_smul, ← mul_pow]
        simp
  have := LinearMap.congr_fun key δ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, h] at this
  rw [LinearMap.comp_apply, LinearMap.flip_apply, map_sub, map_sub, this, K.ring.comm X v j i b hb a ha, map_zsmul, sub_self, LinearMap.zero_apply]

omit K in
structure Pairing {U W W' X Y : Variety k} (R : W.Product X Y) (R' : W'.Product Y X) (b : ∀ v : Place E, Y.Coh v → X.Coh v → PadicAlgCl v.ℓ) (d : ℤ)
    (e : Fam E W' U) (c : Fam E U W) : Prop where
  alg : Alg (-d) e ∧ Alg d c
  ev (v : Place E) (x y) : e v (R'.cross v x y) = b v x y • U.one v
  left (v : Place E) (i : ℕ) : ∀ a ∈ Y.degree v i, ∀ (L : W.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v) (g : Y.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v),
    (∀ x y, L (R.cross v x y) = b v a x • g y) → L (c v (U.one v)) = g a
  right (v : Place E) (i : ℕ) : ∀ a ∈ X.degree v i, ∀ (L : W.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v) (g : X.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v),
    (∀ x y, L (R.cross v x y) = b v y a • g x) → L (c v (U.one v)) = g a

omit K in
def IsTranspose {X Y : Variety k} (b : ∀ v : Place E, Y.Coh v → X.Coh v → PadicAlgCl v.ℓ) (p : Fam E X X) (q : Fam E Y Y) : Prop := ∀ v x y, b v (q v x) y = b v x (p v y)

theorem poincare {U W' : Variety k} (R' : W'.Product X X) (iso : IsIso U.f) (dim : U.d = 0) :
    ∃ e c, Pairing (E := E) (U := U) R R' (fun v x y => X.integral v (X.mul v x y)) X.d e c := by
  have d := R.dim
  obtain ⟨t, at', ht⟩ := K.ring.transpose (s := -X.d) (K.ring.pull (toPoint X U)) (by omega)
  obtain ⟨s, as, hs⟩ := K.ring.transpose (s := X.d) (K.ring.pull (lift R (𝟙 X) (𝟙 X))) (by omega)
  have diag {W : Variety k} (R : W.Product X X) (v : Place E) (a b) : Variety.pull (lift R (𝟙 X) (𝟙 X)) v (R.cross v a b) = X.mul v a b := by
    rw [K.pull_lift, K.ring.pull_id, LinearMap.id_apply, LinearMap.id_apply]
  refine ⟨_, _, ⟨K.ring.comp (K.ring.pull (lift R' (𝟙 X) (𝟙 X))) at' (zero_add _).symm, K.ring.comp (K.ring.pull (toPoint X U)) as (zero_add _).symm⟩, fun v x y => ?_,
    fun v _ _ ha _ => left K R (fun a b => ?_) ha, fun v _ _ ha _ => right K R (fun a b => ?_) ha⟩
  · rw [LinearMap.comp_apply, diag, ((K.examples.scalars U iso dim).1 v).2 (t v _), ← K.ring.mul_one _ v (t v _), (ht v _ _).1, K.ring.pull_one, K.ring.mul_one]
  · rw [LinearMap.comp_apply, K.ring.pull_one, (hs v _ _).2, diag, K.ring.mul_one]
  · rw [LinearMap.comp_apply, K.ring.pull_one, (hs v _ _).1, diag, K.ring.one_mul]

end

include K P in
theorem associator_inv (M N R : Motive k E) (v x y z) :
    (φ _ _ (α_ M N R).inv).app v ((Q _ _).cross v x ((Q _ _).cross v y z)) = (Q _ _).cross v ((Q _ _).cross v (M.π v x) (N.π v y)) (R.π v z) := by
  rw [← K.app_π, P.tensor_π, P.tensor_π, ← P.associator, ← P.comp_apply, Iso.hom_inv_id, P.id, P.tensor_π, P.tensor_π]

include K P in
theorem exact {M N : Motive k E} {b d e c} (m : N.m = -M.m - d) (adj : IsTranspose b M.π N.π) (D : Pairing (U := (𝟙_ (Motive k E)).X) (Q M N) (Q N M) b d e c) :
    (∀ v x y, b v (N.π v x) y = b v x (M.π v y)) ∧
      ∃ _ : ExactPairing M N, ∀ v x y, (φ _ _ (ε_ M N)).app v ((Q N M).cross v x y) = b v x (M.π v y) • Variety.one _ v := by
  obtain ⟨iso, dim, zero, one⟩ := P.unit
  obtain ⟨line, -⟩ := K.examples.scalars _ iso dim
  replace adj (v x y) : b v (N.π v x) y = b v x (M.π v y) := adj v x y
  obtain ⟨ev, hev⟩ := Pinned.exists_hom K φ D.alg.1 (by rw [P.tensor_m]; omega)
  obtain ⟨co, hco⟩ := Pinned.exists_hom K φ D.alg.2 (by rw [P.tensor_m]; omega)
  replace hev (v x y) : (φ _ _ ev).app v ((Q N M).cross v x y) = b v x (M.π v y) • Variety.one _ v := by
    rw [hev, one, LinearMap.id_apply, P.tensor_π, D.ev, adj, K.π_π]
  refine ⟨adj, ⟨co, ev, (Iso.eq_comp_inv _).2 (Pinned.ext K φ fun v => Braid.ext₂ K (Q N _) fun i _ a ha y _ => ?_),
    (Iso.eq_comp_inv _).2 (Pinned.ext K φ fun v => Braid.ext₂ K (Q _ M) fun _ i y _ a ha => ?_)⟩, hev⟩
  · rw [(line v).2 y, map_smul, map_smul, map_smul, Category.assoc, P.comp_apply, P.whiskerLeft, hco, one, LinearMap.id_apply, P.right]
    refine congrArg _ ((D.left v i _ (K.π_mem N ha) ((φ _ _ _).app v ∘ₗ (Q N _).cross v _ ∘ₗ (M ⊗ N).π v) (N.π v) fun x y => ?_).trans (K.π_π N a))
    simp only [LinearMap.comp_apply, P.comp_apply, P.tensor_π, associator_inv K P, P.whiskerRight, hev, map_smul, LinearMap.smul_apply, P.left, K.π_π, adj]
  · rw [(line v).2 y, map_smul, LinearMap.smul_apply, map_smul, map_smul, Category.assoc, P.comp_apply, P.whiskerRight, hco, one, LinearMap.id_apply, P.left]
    refine congrArg _ ((D.right v i _ (K.π_mem M ha) ((φ _ _ _).app v ∘ₗ ((Q _ M).cross v).flip _ ∘ₗ (M ⊗ N).π v) (M.π v) fun x y => ?_).trans (K.π_π M a))
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, P.comp_apply, P.tensor_π, P.associator, P.whiskerLeft, hev, map_smul, P.right, K.π_π, adj]

end Diagonal

include K P in
open Diagonal in
theorem duals : Duals φ Q := by
  intro M
  obtain ⟨q, alg, hq⟩ := K.ring.transpose (s := 0) (K.basic.alg M) rfl
  have idem (v) : q v ∘ₗ q v = q v := LinearMap.ext fun x => sub_eq_zero.1 ((K.ring.perfect M.X v _).1 fun y => by
    rw [map_sub, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, (hq v _ _).1, (hq v _ _).1, (hq v _ _).1, K.π_π, sub_self])
  have adj : IsTranspose (fun v x y => M.X.integral v (M.X.mul v x y)) M.π q := fun v x y => (hq v y x).1
  obtain ⟨p, a, b, h⟩ := exists_motive alg idem (-M.m - M.X.d)
  refine ⟨p, a, b, ?_⟩
  intro N
  obtain ⟨e, c, D⟩ := poincare K (X := M.X) (Q M N) (Q N M) P.unit.1 P.unit.2.1
  exact exact K P (M := M) (N := N) (b := fun v x y => M.X.integral v (M.X.mul v x y)) rfl ((congrArg (IsTranspose _ M.π) h).mp adj) D

end MainClauses.ArithmeticGeometry.Chow.Tensor
