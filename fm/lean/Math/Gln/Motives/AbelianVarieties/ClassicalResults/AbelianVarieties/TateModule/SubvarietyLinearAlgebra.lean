import Gln.Motives.Shtukas.AbelianVarieties.Statement.TateModule
import Gln.Results.Clauses.AbelianVarieties.TateModules.InducedMatrix

noncomputable section
namespace AbelianMotives.ClassicalResults₂.TateModuleKernel
open CategoryTheory AlgebraicGeometry MonObj ShtukaTheory.Abelian Matrix

variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]

theorem mem_of_multiples {n : ℕ} (b : Module.Basis (Fin n) ℚ_[ℓ] V) (W : Submodule ℚ_[ℓ] V) (a : V)
    (h : ∀ t : ℚ_[ℓ], ∃ w ∈ W, ∀ i, ‖b.repr (t • a - w) i‖ ≤ 1) : a ∈ W := by
  by_contra ha
  obtain ⟨l, hl, hW⟩ := Submodule.exists_le_ker_of_notMem ha
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[ℓ] (∑ i, ‖l (b i)‖)
  obtain ⟨w, hw, hi⟩ := h (c / l a)
  have h1 : l ((c / l a) • a - w) = c := by
    rw [map_sub, map_smul, LinearMap.mem_ker.1 (hW hw), sub_zero, smul_eq_mul, div_mul_cancel₀ _ hl]
  have h2 : ‖l ((c / l a) • a - w)‖ ≤ ∑ i, ‖l (b i)‖ := by
    rw [← b.sum_repr ((c / l a) • a - w), map_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [map_smul, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hi i)
  rw [h1] at h2
  exact absurd hc (not_lt.2 h2)

include ℓ in
theorem eq_one_of_finite {H : Type} [Group H] (u : Multiplicative V →* H) (h : (Set.range u).Finite) (a : V) :
    u (.ofAdd a) = 1 := by
  have : Finite u.range := h
  have hN : (Nat.card u.range : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h1 := congrArg Subtype.val
    (pow_card_eq_one' (x := (⟨u (.ofAdd ((Nat.card u.range : ℚ_[ℓ])⁻¹ • a)), _, rfl⟩ : u.range)))
  rw [Subgroup.coe_pow, Subgroup.coe_one, ← map_pow, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul,
    mul_inv_cancel₀ hN, one_smul] at h1
  exact h1

variable {K L : Type} [Field K] [Field L] [Algebra K L] {A B : AbelianVariety K} {ρ : Representation ℚ_[ℓ] Gal(L/K) V}

def hom (S : TateModule A ρ) : Multiplicative V →* (specOver K L ⟶ A.X) :=
  MonoidHom.mk' (fun a => S.point a.toAdd) fun _ _ => S.point_add _ _

theorem point_zero (S : TateModule A ρ) : S.point 0 = 1 := (hom S).map_one

theorem point_sub (S : TateModule A ρ) (a b : V) : S.point (a - b) = S.point a / S.point b :=
  map_div (hom S) (.ofAdd a) (.ofAdd b)

theorem point_nsmul (S : TateModule A ρ) (n : ℕ) (a : V) : S.point (n • a) = S.point a ^ n :=
  map_pow (hom S) (.ofAdd a) n

theorem tateModule_ker (S : TateModule A ρ) (φ : A.X ⟶ A.X) (f : ρ.IntertwiningMap ρ) (hf : S.Induces S φ f.toLinearMap)
    (j : B.X ⟶ A.X) [IsMonHom j] (hj : ∀ x y : specOver K L ⟶ B.X, x ≫ j = y ≫ j → x = y) (hφ : j ≫ φ = 1)
    (hker : ∀ a, f.toLinearMap a = 0 → ∃ y, y ≫ j = S.point a) {m : ℕ}
    (p : Multiplicative (Fin m → ℚ_[ℓ]) →* (specOver K L ⟶ B.X)) (hp : ∀ x, p (.ofAdd x) = 1 ↔ ∀ i, ‖x i‖ ≤ 1)
    (hr : ∀ y, y ∈ Set.range p ↔ ∃ k : ℕ, y ^ ℓ ^ k = 1) : Nonempty (TateModule B f.ker.toRepresentation) := by
  obtain ⟨n, b, hb⟩ := S.kernel
  let q : (Fin n → ℚ_[ℓ]) →+ Additive (specOver K L ⟶ A.X) :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (S.point (b.equivFun.symm x))) fun x y => by
      rw [map_add, S.point_add, ofMul_mul]
  let u : (Fin m → ℚ_[ℓ]) →+ Additive (specOver K L ⟶ A.X) :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (p (.ofAdd x) ≫ j)) fun x y => by
      rw [ofAdd_add, map_mul, MonObj.mul_comp, ofMul_mul]
  obtain ⟨M, hM⟩ := MainClauses.AbelianCuspForms.InducedTateMatrix.exists_matrix q
    (fun x => by
      change S.point (b.equivFun.symm x) = 1 ↔ _
      rw [hb]
      refine forall_congr' fun i => ?_
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]) u
    (fun x hx => by
      change p (.ofAdd x) ≫ j = 1
      rw [(hp x).2 hx, MonObj.one_comp])
    (fun x => by
      obtain ⟨k, hk⟩ := (hr (p (.ofAdd x))).1 ⟨_, rfl⟩
      obtain ⟨w, hw⟩ := (S.range (p (.ofAdd x) ≫ j)).2 ⟨k, by rw [← MonObj.pow_comp, hk, MonObj.one_comp]⟩
      refine ⟨b.equivFun w, ?_⟩
      change S.point (b.equivFun.symm (b.equivFun w)) = p (.ofAdd x) ≫ j
      rw [LinearEquiv.symm_apply_apply, hw])
  let F : (Fin m → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] V := b.equivFun.symm.toLinearMap ∘ₗ M.mulVecLin
  have hF : ∀ x, S.point (F x) = p (.ofAdd x) ≫ j := fun x => congrArg Additive.toMul (hM x)
  have hmem : ∀ x, F x ∈ f.ker.toSubmodule := fun x => by
    change f.toLinearMap (F x) ∈ (⊥ : Submodule ℚ_[ℓ] V)
    refine mem_of_multiples b _ _ fun t => ⟨0, zero_mem _, (hb _).1 ?_⟩
    rw [sub_zero, ← map_smul, ← map_smul, ← hf, hF, Category.assoc, hφ, MonObj.comp_one]
  have hinj : Function.Injective (F.codRestrict _ hmem) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : F x = 0 := congrArg Subtype.val hx
    change x ∈ (⊥ : Submodule ℚ_[ℓ] (Fin m → ℚ_[ℓ]))
    refine mem_of_multiples (Pi.basisFun ℚ_[ℓ] (Fin m)) _ _ fun t => ⟨0, zero_mem _, fun i => ?_⟩
    rw [sub_zero, Pi.basisFun_repr]
    refine (hp _).1 (hj _ _ ?_) i
    rw [← hF, map_smul, hx', smul_zero, point_zero, MonObj.one_comp]
  have hsurj : Function.Surjective (F.codRestrict _ hmem) := by
    rintro ⟨a, ha⟩
    have ha' : f.toLinearMap a = 0 := ha
    obtain ⟨x, hx⟩ : a ∈ LinearMap.range F := by
      refine mem_of_multiples b _ _ fun t => ?_
      obtain ⟨y, hy⟩ := hker (t • a) (by rw [map_smul, ha', smul_zero])
      obtain ⟨k, hk⟩ := (S.range _).1 ⟨t • a, rfl⟩
      obtain ⟨x, hx⟩ := (hr y).2 ⟨k, hj _ _ (by rw [MonObj.pow_comp, hy, hk, MonObj.one_comp])⟩
      refine ⟨F x.toAdd, ⟨_, rfl⟩, (hb _).1 ?_⟩
      rw [point_sub, hF, ofAdd_toAdd, hx, hy, div_self']
    exact ⟨x, Subtype.ext hx⟩
  let E := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  have hE : ∀ a : f.ker.toSubmodule, p (.ofAdd (E.symm a)) ≫ j = S.point a := fun a => by
    rw [← hF]
    exact congrArg (fun c : f.ker.toSubmodule => S.point c) (E.apply_symm_apply a)
  refine ⟨⟨fun a => p (.ofAdd (E.symm a)), fun a c => by rw [map_add, ofAdd_add, map_mul], fun y => ?_,
    ⟨m, (Pi.basisFun ℚ_[ℓ] (Fin m)).map E, fun a => ?_⟩, fun σ a => hj _ _ ?_⟩⟩
  · rw [← hr]
    exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨x, hx⟩ => ⟨E x.toAdd, by rw [LinearEquiv.symm_apply_apply, ofAdd_toAdd, hx]⟩⟩
  · rw [hp]
    simp
  · rw [Category.assoc, hE, hE]
    exact S.galois σ a

theorem factor {C : AbelianVariety K} (S : TateModule A ρ) (φ : A.X ⟶ A.X) [IsMonHom φ] (f : V →ₗ[ℚ_[ℓ]] V)
    (hf : S.Induces S φ f) (j : B.X ⟶ A.X) (π : A.X ⟶ B.X) (k : C.X ⟶ A.X) [IsMonHom k] (q : A.X ⟶ C.X) [IsMonHom q]
    {n : ℕ} (hn : 0 < n) (h : (π ≫ j) * (q ≫ k) = 𝟙 A.X ^ n) (hφ : j ≫ φ = 1)
    (hfin : Finite {y : specOver K L ⟶ C.X // y ≫ k ≫ φ = 1}) (a : V) (ha : f a = 0) : ∃ y, y ≫ j = S.point a := by
  have hsum : ∀ y : specOver K L ⟶ A.X, (y ≫ π ≫ j) * (y ≫ q ≫ k) = y ^ n := fun y => by
    rw [← MonObj.comp_mul, h, MonObj.comp_pow, Category.comp_id]
  let u : Multiplicative (LinearMap.ker f) →* (specOver K L ⟶ C.X) :=
    MonoidHom.mk' (fun c => S.point c.toAdd.1 ≫ q) fun c d => by
      rw [toAdd_mul, Submodule.coe_add, S.point_add, MonObj.mul_comp]
  have hu : (Set.range u).Finite := by
    refine Set.Finite.subset (s := {y | y ≫ k ≫ φ = 1}) hfin ?_
    rintro _ ⟨c, rfl⟩
    change (S.point c.toAdd.1 ≫ q) ≫ k ≫ φ = 1
    have h1 := congrArg (· ≫ φ) (hsum (S.point c.toAdd.1))
    simp only [MonObj.mul_comp, MonObj.pow_comp, Category.assoc, hφ, MonObj.comp_one, _root_.one_mul] at h1
    rw [Category.assoc, h1, hf, LinearMap.mem_ker.1 c.toAdd.2, point_zero, one_pow]
  have hn' : (n : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : S.point ((n : ℚ_[ℓ])⁻¹ • a) ≫ q = 1 :=
    eq_one_of_finite (ℓ := ℓ) u hu ⟨(n : ℚ_[ℓ])⁻¹ • a, by rw [LinearMap.mem_ker, map_smul, ha, smul_zero]⟩
  have h2 := hsum (S.point ((n : ℚ_[ℓ])⁻¹ • a))
  rw [← Category.assoc _ q, h1, MonObj.one_comp, _root_.mul_one, ← point_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul,
    mul_inv_cancel₀ hn', one_smul, ← Category.assoc] at h2
  exact ⟨_, h2⟩

end AbelianMotives.ClassicalResults₂.TateModuleKernel
