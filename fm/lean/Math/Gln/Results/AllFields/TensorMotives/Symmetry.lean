import Gln.Results.AllFields.TensorMotives.MorphismLemmas

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory TensorProduct

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

attribute [local irreducible] Variety.Coh Variety.pull Variety.mul Variety.one Variety.integral Variety.degree Motive.π Motive.ρ Motive.Hom.app Alg gal hom Variety.Product.cross

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]
  {φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N} {Q : ∀ M N : Motive k E, (M ⊗ N).X.Product M.X N.X} (K : TensorMotiveProperties k E) (P : Pinned φ Q)

namespace Braid

section

omit [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]

variable {W X Y T Z : Variety k} {v : Place E} {A : Type} [AddCommGroup A] [Module (PadicAlgCl v.ℓ) A]

include K

theorem comm {i j : ℤ} {x y : X.Coh v} (hx : x ∈ X.degree v i) (hy : y ∈ X.degree v j) : X.mul v x y = ((i * j).negOnePow : ℤ) • X.mul v y x := by
  rcases lt_or_ge i 0 with c | c
  · rw [K.ring.degree_bot X v i (.inl c), Submodule.mem_bot] at hx
    simp [hx]
  rcases lt_or_ge j 0 with c' | c'
  · rw [K.ring.degree_bot X v j (.inl c'), Submodule.mem_bot] at hy
    simp [hy]
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le c
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le c'
  rw [K.ring.comm X v i j x hx y hy, ← Nat.cast_mul, Int.coe_negOnePow_natCast]

theorem ext₂ (R : W.Product X Y) {f g : W.Coh v →ₗ[PadicAlgCl v.ℓ] A}
    (h : ∀ i j : ℕ, ∀ x ∈ X.degree v i, ∀ y ∈ Y.degree v j, f (R.cross v x y) = g (R.cross v x y)) : f = g :=
  K.cross_ext R fun x y => LinearMap.congr_fun (K.degree_ext (f := f ∘ₗ R.cross v x) (g := g ∘ₗ R.cross v x) fun j y hy =>
    LinearMap.congr_fun (K.degree_ext (f := f ∘ₗ (R.cross v).flip y) (g := g ∘ₗ (R.cross v).flip y) fun i x hx => h i j x hx y hy) x) y

theorem ext₃ (R : W.Product X Y) (R' : T.Product W Z) {f g : T.Coh v →ₗ[PadicAlgCl v.ℓ] A}
    (h : ∀ i j l : ℕ, ∀ x ∈ X.degree v i, ∀ y ∈ Y.degree v j, ∀ z ∈ Z.degree v l, f (R'.cross v (R.cross v x y) z) = g (R'.cross v (R.cross v x y) z)) : f = g :=
  ext₂ K R' fun _ l w _ z hz => LinearMap.congr_fun (ext₂ K R (f := f ∘ₗ (R'.cross v).flip z) (g := g ∘ₗ (R'.cross v).flip z) fun i j x hx y hy => h i j l x hx y hy z hz) w

end

theorem sign (i j r : ℤ) : (i * (j + 2 * r)).negOnePow = (i * j).negOnePow := by
  rw [mul_add, Int.negOnePow_add, mul_left_comm, Int.negOnePow_two_mul, mul_one]

include K P

theorem exists_braiding (M N : Motive k E) : ∃ b : M ⊗ N ⟶ N ⊗ M, ∀ v {i j : ℤ} {x y}, x ∈ M.X.degree v i → y ∈ N.X.degree v j →
    (φ _ _ b).app v ((Q M N).cross v x y) = ((i * j).negOnePow : ℤ) • (Q N M).cross v (N.π v y) (M.π v x) := by
  obtain ⟨b, h⟩ := Pinned.exists_hom K φ (M := M ⊗ N) (N := N ⊗ M) (K.ring.pull (lift (Q M N) (Q N M).snd (Q N M).fst)) (by rw [P.tensor_m, P.tensor_m]; omega)
  refine ⟨b, fun v i j x y hx hy => ?_⟩
  rw [h, P.tensor_π, K.pull_lift, comm K (K.pull_mem _ (K.π_mem M hx)) (K.pull_mem _ (K.π_mem N hy)), ← cross_apply, map_zsmul, P.tensor_π, K.π_π, K.π_π]

end Braid

include K P

open Braid in
theorem symmetry : Symmetry φ Q := by
  have ext {M N R : Motive k E} {u u' : M ⊗ N ⟶ R} (h : ∀ v x y, (φ _ _ u).app v ((Q M N).cross v x y) = (φ _ _ u').app v ((Q M N).cross v x y)) : u = u' :=
    Pinned.ext K φ fun v => K.cross_ext _ (h v)
  have : MonoidalPreadditive (Motive k E) := by
    refine ⟨ext fun v x y => ?_, ext fun v x y => ?_, fun f g => ext fun v x y => ?_, fun f g => ext fun v x y => ?_⟩
    · simp only [P.whiskerLeft, P.app_zero, LinearMap.zero_apply, map_zero]
    · simp only [P.whiskerRight, P.app_zero, LinearMap.zero_apply, map_zero]
    · simp only [P.whiskerLeft, P.app_add, LinearMap.add_apply, map_add]
    · simp only [P.whiskerRight, P.app_add, LinearMap.add_apply, map_add]
  refine ⟨⟨this, fun _ _ _ a f => ext fun v x y => ?_, fun a _ _ f _ => ext fun v x y => ?_⟩, ?_⟩
  · simp only [P.whiskerLeft, P.app_smul, LinearMap.smul_apply, map_smul]
  · simp only [P.whiskerRight, P.app_smul, LinearMap.smul_apply, map_smul]
  choose b hb using exists_braiding K P
  have twice (M N) : b M N ≫ b N M = 𝟙 _ := Pinned.ext K φ fun v => ext₂ K (Q M N) fun i j x hx y hy => by
    rw [P.comp_apply, hb _ _ v hx hy, map_zsmul, hb _ _ v (K.π_mem N hy) (K.π_mem M hx), P.id, P.tensor_π, K.π_π, K.π_π, smul_smul, mul_comm (j : ℤ), ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]
  have right (M : Motive k E) {N R : Motive k E} (f : N ⟶ R) : M ◁ f ≫ b M R = b M N ≫ f ▷ M := Pinned.ext K φ fun v => ext₂ K (Q M N) fun i j x hx y hy => by
    rw [P.comp_apply, P.comp_apply, P.whiskerLeft, hb _ _ v hx hy, hb _ _ v (K.π_mem M hx) (K.ring.graded (K.basic.alg_app _) v j y hy), map_zsmul, P.whiskerRight, sign,
      K.π_app, K.app_π]
  have forward (M N R : Motive k E) : (α_ M N R).hom ≫ b M (N ⊗ R) ≫ (α_ N R M).hom = b M N ▷ R ≫ (α_ N M R).hom ≫ N ◁ b M R :=
    Pinned.ext K φ fun v => ext₃ K (Q M N) (Q _ R) fun i j l x hx y hy z hz => by
      simp only [P.comp_apply]
      rw [P.associator, hb _ _ v (K.π_mem M hx) (K.cross_mem _ (K.π_mem N hy) (K.π_mem R hz)), P.whiskerRight, hb _ _ v hx hy]
      simp only [map_zsmul, LinearMap.smul_apply, P.tensor_π, P.associator, P.whiskerLeft, K.π_π]
      rw [hb _ _ v (K.π_mem M hx) (K.π_mem R hz), map_zsmul, smul_smul, K.π_π, K.π_π, mul_add, Int.negOnePow_add, Units.val_mul]
  refine ⟨{ braiding M N := ⟨b M N, b N M, twice M N, twice N M⟩
            braiding_naturality_right := right
            braiding_naturality_left := fun {M N} f R => ?_
            hexagon_forward := forward
            hexagon_reverse := fun M N R => ?_
            symmetry := twice }, fun M N v i j x hx y hy => ?_⟩
  · show f ▷ R ≫ b N R = b M R ≫ R ◁ f
    rw [← Category.id_comp (f ▷ R), ← twice, Category.assoc (b M R), ← right, Category.assoc, Category.assoc, twice, Category.comp_id]
  · show (α_ M N R).inv ≫ b (M ⊗ N) R ≫ (α_ R M N).inv = M ◁ b N R ≫ (α_ M R N).inv ≫ b M R ▷ N
    have e : (M ◁ b N R ≫ (α_ M R N).inv ≫ b M R ▷ N) ≫ b R M ▷ N ≫ (α_ M R N).hom ≫ M ◁ b R N = 𝟙 _ := by
      simp only [Category.assoc, ← comp_whiskerRight_assoc, twice, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, whiskerLeft_id]
    rw [← Category.id_comp (α_ M N R).inv, ← e, ← forward]
    simp only [Category.assoc, reassoc_of% twice, Iso.hom_inv_id, Category.comp_id]
  · exact (hb M N v hx hy).trans (by rw [← Nat.cast_mul, Int.coe_negOnePow_natCast])

theorem twists : Twists φ Q := by
  obtain ⟨iso, dim, zero, one⟩ := P.unit
  obtain ⟨line, scalar⟩ := K.examples.scalars _ iso dim
  refine ⟨⟨⟨_, iso, dim, K.basic.eq_motive _ zero one⟩, fun ⟨v⟩ => ⟨fun a a' e => ?_, fun u => ?_⟩⟩, fun M n => ?_⟩
  · have := congrArg (fun u => (𝟙_ (Motive k E)).X.integral v ((φ _ _ u).app v (Variety.one _ v))) e
    exact v.j.injective (by simpa [P.app_smul, P.id, one, (line v).1] using this)
  · obtain ⟨a, h⟩ := scalar _ (sub_self (𝟙_ (Motive k E)).m ▸ K.basic.alg_app (φ _ _ u))
    exact ⟨a, Pinned.ext K φ fun v => by rw [P.app_smul, P.id, one, h]⟩
  have m : (M ⊗ (𝟙_ (Motive k E)).twist n).m = M.m + n := by rw [P.tensor_m]; show _ + (_ + _) = _; omega
  have unit (v) : ((𝟙_ (Motive k E)).twist n).π v = .id := (K.basic.twist_π _ n v).trans (one v)
  obtain ⟨f, hf⟩ := Pinned.exists_hom K φ (M := M ⊗ (𝟙_ (Motive k E)).twist n) (N := M.twist n) (K.ring.pull (lift (Q M ((𝟙_ (Motive k E)).twist n)) (𝟙 M.X) (toPoint _ (𝟙_ (Motive k E)).X)))
    (sub_eq_zero.2 m)
  obtain ⟨g, hg⟩ := Pinned.exists_hom K φ (M := M.twist n) (N := M ⊗ (𝟙_ (Motive k E)).twist n) (K.ring.pull (Q M _).fst) (sub_eq_zero.2 m.symm)
  have hf' (v x) : (φ _ _ f).app v ((Q _ _).cross v x (Variety.one _ v)) = M.π v x := by
    rw [hf, P.tensor_π, unit, LinearMap.id_apply, K.pull_lift, K.ring.pull_one, K.ring.mul_one, K.ring.pull_id, LinearMap.id_apply, K.basic.twist_π, K.π_π]
  have hg' (v x) : (φ _ _ g).app v x = (Q _ _).cross v (M.π v x) (Variety.one _ v) := by
    rw [hg, ← K.ring.mul_one _ v (Variety.pull _ v _), ← K.ring.pull_one (Q M _).snd, ← cross_apply, P.tensor_π, unit, K.basic.twist_π, K.π_π, LinearMap.id_apply]
  refine ⟨⟨f, g, Pinned.ext K φ fun v => K.cross_ext (Q _ _) fun x y => ?_, Pinned.ext K φ fun v => LinearMap.ext fun x => ?_⟩, hf'⟩
  · rw [(line v).2 y]
    simp only [map_smul, P.comp_apply, hf', hg', P.id, P.tensor_π, unit, K.π_π, LinearMap.id_apply, LinearMap.smul_apply]
  · rw [P.comp_apply, hg', hf', P.id, K.π_π, K.basic.twist_π]

end MainClauses.ArithmeticGeometry.Chow.Tensor
