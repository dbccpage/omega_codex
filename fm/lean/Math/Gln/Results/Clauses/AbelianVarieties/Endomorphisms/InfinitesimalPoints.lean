import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.InfinitesimalPoints
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj

variable {k : Type} [Field k]

def sp {S S' : Type} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] (f : S →ₐ[k] S') :
    specAlong (algebraMap k S') ⟶ specAlong (algebraMap k S) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (f : S →+* S'))) <| by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact f.commutes a

section
variable {S S' S'' : Type} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] [CommRing S''] [Algebra k S'']

lemma sp_comp (f : S →ₐ[k] S') (g : S' →ₐ[k] S'') : sp g ≫ sp f = sp (g.comp f) :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom (f : S →+* S')) (CommRingCat.ofHom (g : S' →+* S''))).symm

lemma specAlgHom_comp_assoc {X : Over (Spec (.of k))} (f : S →ₐ[k] S') (g : S' →ₐ[k] S'') (y : specAlong (algebraMap k S) ⟶ X) :
    sp g ≫ sp f ≫ y = sp (g.comp f) ≫ y := by rw [← Category.assoc, sp_comp]

lemma specAlgHom_id : sp (AlgHom.id k S) = 𝟙 _ := Over.OverMorphism.ext (Spec.map_id (.of S))

variable {X : Over (Spec (.of k))}

lemma exists_factor (j : specAlong (algebraMap k S') ⟶ X) [IsOpenImmersion j.left] (y : specAlong (algebraMap k S) ⟶ X)
    (h : Set.range y.left ⊆ Set.range j.left) : ∃ φ : S' →ₐ[k] S, y = sp φ ≫ j := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (R := .of S') (S := .of S) (IsOpenImmersion.lift j.left y.left h)
  have e : Spec.map φ ≫ j.left = y.left := by rw [hφ]; exact IsOpenImmersion.lift_fac _ _ _
  have e2 : Spec.map (CommRingCat.ofHom (algebraMap k S') ≫ φ) = Spec.map (CommRingCat.ofHom (algebraMap k S)) := by
    have h1 : j.left ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k S')) := Over.w j
    have h2 : y.left ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k S)) := Over.w y
    rw [Spec.map_comp, ← h1, ← h2, ← e]
    exact (Category.assoc _ _ _).symm
  have e3 := Spec.map_injective e2
  exact ⟨{ φ.hom with commutes' := fun a => congrArg (fun t => t.hom a) e3 }, Over.OverMorphism.ext e.symm⟩

lemma eq_of_sp_comp_eq (j : specAlong (algebraMap k S') ⟶ X) [IsOpenImmersion j.left] {φ ψ : S' →ₐ[k] S} (h : sp φ ≫ j = sp ψ ≫ j) : φ = ψ := by
  have h1 : (sp φ).left ≫ j.left = (sp ψ).left ≫ j.left := congrArg (·.left) h
  have h2 : Spec.map (CommRingCat.ofHom (φ : S' →+* S)) = Spec.map (CommRingCat.ofHom (ψ : S' →+* S)) := (cancel_mono j.left).1 h1
  exact AlgHom.ext fun a => congrArg (fun t => t.hom a) (Spec.map_injective h2)

variable [GrpObj X]

variable (X) in
lemma exists_chart : ∃ (C : Type) (_ : CommRing C) (_ : Algebra k C) (j : specAlong (algebraMap k C) ⟶ X) (e : C →ₐ[k] k),
    IsOpenImmersion j.left ∧ sp e ≫ j = 1 := by
  let o : Spec (.of k) ⟶ X.left := (1 : specAlong (algebraMap k k) ⟶ X).left
  obtain ⟨C, f, hf, ho, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (X := X.left) (x := o (IsLocalRing.closedPoint k)) (U := ⊤) trivial
  obtain ⟨β, hβ⟩ := Spec.map_surjective (f ≫ X.hom)
  let _ : Algebra k C := β.hom.toAlgebra
  let j : specAlong (algebraMap k C) ⟶ X := Over.homMk f hβ.symm
  have : IsOpenImmersion j.left := hf
  obtain ⟨e, he⟩ := exists_factor j (1 : specAlong (algebraMap k k) ⟶ X) (by
    rintro _ ⟨x, rfl⟩
    have : x = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
    subst this
    exact ho)
  exact ⟨C, inferInstance, inferInstance, j, e, this, he.symm⟩

variable {C : Type} [CommRing C] [Algebra k C] (j : specAlong (algebraMap k C) ⟶ X) [IsOpenImmersion j.left] {e : C →ₐ[k] k}

omit [IsOpenImmersion j.left] in
lemma one_eq (he : sp e ≫ j = 1) : sp ((Algebra.ofId k S).comp e) ≫ j = 1 := by
  rw [← specAlgHom_comp_assoc, he, MonObj.comp_one]

lemma factor_of_surjective (he : sp e ≫ j = 1) (y : specAlong (algebraMap k S) ⟶ X) (t : Spec (.of S') ⟶ Spec (.of S)) (ht : Function.Surjective t)
    (h : t ≫ y.left = (1 : specAlong (algebraMap k S') ⟶ X).left) : ∃ φ : C →ₐ[k] S, y = sp φ ≫ j := by
  refine exists_factor j y ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨x', rfl⟩ := ht x
  rw [← one_eq j he] at h
  exact ⟨_, (congrArg (fun u : Spec (.of S') ⟶ X.left => u x') h).symm⟩

lemma factor_of_sq (he : sp e ≫ j = 1) (y : specAlong (algebraMap k S) ⟶ X) (π : S →ₐ[k] S') (hπ : Function.Surjective π)
    (hs : ∀ a b, π a = 0 → π b = 0 → a * b = 0) (h : sp π ≫ y = 1) :
    ∃ φ : C →ₐ[k] S, y = sp φ ≫ j ∧ ∀ c, π (φ c) = algebraMap k S' (e c) := by
  obtain ⟨φ, hφ⟩ := factor_of_surjective j he y (sp π).left (by
    change Function.Surjective (PrimeSpectrum.comap (π : S →+* S'))
    rw [← Set.range_eq_univ, range_comap_of_surjective _ (π : S →+* S') hπ, PrimeSpectrum.zeroLocus_eq_univ_iff]
    exact fun a ha => ⟨2, by rw [pow_two]; exact hs a a ha ha⟩) (congrArg (·.left) h)
  refine ⟨φ, hφ, fun c => ?_⟩
  rw [hφ, specAlgHom_comp_assoc, ← one_eq j he] at h
  exact congrArg (fun t => t c) (eq_of_sp_comp_eq j h)
end

section
open TrivSqZeroExt
variable {X : Over (Spec (.of k))} [GrpObj X] {M : Type} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
  {N : Type} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]

lemma tangent_zero (z : specAlong (algebraMap k (TrivSqZeroExt k M)) ⟶ X) (hz : sp (fstHom k k M) ≫ z = 1) :
    sp (TrivSqZeroExt.map (0 : M →ₗ[k] N)) ≫ z = 1 := by
  have : TrivSqZeroExt.map (0 : M →ₗ[k] N) = (Algebra.ofId k _).comp (fstHom k k M) := by
    refine AlgHom.ext fun a => TrivSqZeroExt.ext ?_ ?_ <;> simp [Algebra.ofId_apply, algebraMap_eq_inl]
  rw [this, ← specAlgHom_comp_assoc, hz, MonObj.comp_one]

lemma tangent_map (z : specAlong (algebraMap k (TrivSqZeroExt k M)) ⟶ X) (hz : sp (fstHom k k M) ≫ z = 1) (f : M →ₗ[k] N) :
    sp (fstHom k k N) ≫ sp (TrivSqZeroExt.map f) ≫ z = 1 := by
  rw [specAlgHom_comp_assoc, fstHom_comp_map, hz]

lemma tangent_factor {C : Type} [CommRing C] [Algebra k C] (j : specAlong (algebraMap k C) ⟶ X) [IsOpenImmersion j.left] {e : C →ₐ[k] k} (he : sp e ≫ j = 1)
    (z : specAlong (algebraMap k (TrivSqZeroExt k M)) ⟶ X) (hz : sp (fstHom k k M) ≫ z = 1) : ∃ φ : C →ₐ[k] TrivSqZeroExt k M, z = sp φ ≫ j := by
  obtain ⟨φ, h, -⟩ := factor_of_sq j he z (fstHom k k M) (fun a => ⟨inl a, rfl⟩) (fun a b ha hb => by
    have ha' : a.fst = 0 := ha
    have hb' : b.fst = 0 := hb
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [ha', hb']) hz
  exact ⟨φ, h⟩

lemma tangent_add (z : specAlong (algebraMap k (TrivSqZeroExt k M)) ⟶ X) (hz : sp (fstHom k k M) ≫ z = 1) (f g : M →ₗ[k] N) :
    sp (TrivSqZeroExt.map (f + g)) ≫ z = (sp (TrivSqZeroExt.map f) ≫ z) * (sp (TrivSqZeroExt.map g) ≫ z) := by
  obtain ⟨C, _, _, j, e, _, he⟩ := exists_chart X
  have key : sp (TrivSqZeroExt.map (LinearMap.inl k M M + LinearMap.inr k M M)) ≫ z =
      (sp (TrivSqZeroExt.map (LinearMap.inl k M M)) ≫ z) * (sp (TrivSqZeroExt.map (LinearMap.inr k M M)) ≫ z) := by
    obtain ⟨φ, hφ⟩ := tangent_factor j he _ (tangent_map z hz (LinearMap.inl k M M + LinearMap.inr k M M))
    obtain ⟨ψ, hψ⟩ := tangent_factor j he
      ((sp (TrivSqZeroExt.map (LinearMap.inl k M M)) ≫ z) * (sp (TrivSqZeroExt.map (LinearMap.inr k M M)) ≫ z))
      (by rw [MonObj.comp_mul, tangent_map z hz, tangent_map z hz, _root_.mul_one])
    have h1 : (TrivSqZeroExt.map (LinearMap.fst k M M)).comp φ = (TrivSqZeroExt.map (LinearMap.fst k M M)).comp ψ := by
      refine eq_of_sp_comp_eq j ?_
      rw [← specAlgHom_comp_assoc, ← specAlgHom_comp_assoc, ← hφ, ← hψ, MonObj.comp_mul]
      simp only [specAlgHom_comp_assoc, ← map_comp_map, LinearMap.comp_add, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, add_zero, tangent_zero z hz, _root_.mul_one]
    have h2 : (TrivSqZeroExt.map (LinearMap.snd k M M)).comp φ = (TrivSqZeroExt.map (LinearMap.snd k M M)).comp ψ := by
      refine eq_of_sp_comp_eq j ?_
      rw [← specAlgHom_comp_assoc, ← specAlgHom_comp_assoc, ← hφ, ← hψ, MonObj.comp_mul]
      simp only [specAlgHom_comp_assoc, ← map_comp_map, LinearMap.comp_add, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, zero_add, tangent_zero z hz, _root_.one_mul]
    rw [hφ, hψ]
    congr 2
    refine AlgHom.ext fun c => ?_
    have a1 := congrArg (fun t => t c) h1
    have a2 := congrArg (fun t => t c) h2
    refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_)
    · simpa using congrArg TrivSqZeroExt.fst a1
    · simpa using congrArg TrivSqZeroExt.snd a1
    · simpa using congrArg TrivSqZeroExt.snd a2
  have := congrArg (sp (TrivSqZeroExt.map (f.coprod g)) ≫ ·) key
  simpa only [MonObj.comp_mul, specAlgHom_comp_assoc, ← map_comp_map, LinearMap.comp_add, LinearMap.coprod_inl, LinearMap.coprod_inr] using this

lemma tangent_pow (p : ℕ) (hp : (p : k) = 0) (z : specAlong (algebraMap k (TrivSqZeroExt k M)) ⟶ X) (hz : sp (fstHom k k M) ≫ z = 1) : z ^ p = 1 := by
  have key : ∀ n : ℕ, z ^ n = sp (TrivSqZeroExt.map ((n : k) • (LinearMap.id : M →ₗ[k] M))) ≫ z := by
    intro n
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, zero_smul, tangent_zero z hz]
    | succ n ih => rw [pow_succ, Nat.cast_succ, add_smul, one_smul, tangent_add z hz, ← ih, TrivSqZeroExt.map_id, specAlgHom_id, Category.id_comp]
  rw [key, hp, zero_smul, tangent_zero z hz]
end

section
variable {X : Over (Spec (.of k))} [GrpObj X]

lemma step (p : ℕ) (hp : (p : k) = 0) {S S' : Type} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] (y : specAlong (algebraMap k S) ⟶ X)
    (π : S →ₐ[k] S') (hπ : Function.Surjective π) (hs : ∀ a b, π a = 0 → π b = 0 → a * b = 0) (h : sp π ≫ y = 1) : y ^ p = 1 := by
  obtain ⟨C, _, _, j, e, _, he⟩ := exists_chart X
  obtain ⟨φ, hφ, hc⟩ := factor_of_sq j he y π hπ hs h
  let I : Submodule k S := LinearMap.ker π.toLinearMap
  let _ : Module kᵐᵒᵖ I := Module.compHom _ ((RingHom.id k).fromOpposite mul_comm)
  have : IsCentralScalar k I := ⟨fun _ _ => rfl⟩
  have hd : ∀ c, φ c - algebraMap k S (e c) ∈ I := fun c => by
    change π _ = 0
    rw [map_sub, hc, AlgHom.commutes, sub_self]
  let ψ : C →ₐ[k] TrivSqZeroExt k I :=
    { toFun := fun c => (e c, ⟨_, hd c⟩)
      map_one' := TrivSqZeroExt.ext (map_one e) (Subtype.ext (by simp))
      map_zero' := TrivSqZeroExt.ext (map_zero e) (Subtype.ext (by simp))
      map_add' := fun a b => TrivSqZeroExt.ext (map_add e a b) (Subtype.ext (by
        change φ (a + b) - algebraMap k S (e (a + b)) = (φ a - algebraMap k S (e a)) + (φ b - algebraMap k S (e b))
        simp only [map_add]; ring))
      map_mul' := fun a b => TrivSqZeroExt.ext (map_mul e a b) (Subtype.ext (by
        change φ (a * b) - algebraMap k S (e (a * b)) = e a • (φ b - algebraMap k S (e b)) + e b • (φ a - algebraMap k S (e a))
        simp only [map_mul, Algebra.smul_def]
        linear_combination hs _ _ (hd a) (hd b)))
      commutes' := fun a => TrivSqZeroExt.ext (e.commutes a) (Subtype.ext (by
        change φ (algebraMap k C a) - algebraMap k S (e (algebraMap k C a)) = 0
        simp)) }
  let u : TrivSqZeroExt k I →ₐ[k] S := TrivSqZeroExt.liftEquivOfComm ⟨I.subtype, fun a b => hs _ _ a.2 b.2⟩
  have h1 : u.comp ψ = φ := AlgHom.ext fun c => by
    change algebraMap k S (e c) + (φ c - algebraMap k S (e c)) = φ c
    ring
  have h2 : (TrivSqZeroExt.fstHom k k I).comp ψ = e := AlgHom.ext fun c => rfl
  have h3 := tangent_pow p hp (sp ψ ≫ j) (by rw [specAlgHom_comp_assoc, h2, he])
  rw [hφ, ← h1, ← specAlgHom_comp_assoc, ← MonObj.comp_pow, h3, MonObj.comp_one]

lemma nilpotent (p : ℕ) (hp : (p : k) = 0) {S : Type} [CommRing S] [Algebra k S] (n : ℕ) :
    ∀ (S' : Type) [CommRing S'] [Algebra k S'] (y : specAlong (algebraMap k S) ⟶ X) (π : S →ₐ[k] S'), Function.Surjective π →
      RingHom.ker π ^ 2 ^ n = ⊥ → sp π ≫ y = 1 → y ^ p ^ n = 1 := by
  induction n with
  | zero =>
    intro S' _ _ y π hπ hk h
    rw [pow_zero, pow_one] at hk ⊢
    have hb : Function.Bijective π := ⟨(RingHom.injective_iff_ker_eq_bot π).2 hk, hπ⟩
    have : ((AlgEquiv.ofBijective π hb).symm : S' →ₐ[k] S).comp π = AlgHom.id k S := AlgHom.ext fun a => (AlgEquiv.ofBijective π hb).symm_apply_apply a
    rw [← Category.id_comp y, ← specAlgHom_id, ← this, ← specAlgHom_comp_assoc, h, MonObj.comp_one]
  | succ n ih =>
    intro S' _ _ y π hπ hk h
    let π₀ : (S ⧸ RingHom.ker π ^ 2) →ₐ[k] S' := Ideal.Quotient.liftₐ _ π fun a ha => Ideal.pow_le_self two_ne_zero ha
    have h0 : π₀.comp (Ideal.Quotient.mkₐ k _) = π := AlgHom.ext fun _ => rfl
    have h1 := step p hp (sp (Ideal.Quotient.mkₐ k (RingHom.ker π ^ 2)) ≫ y) π₀ (fun b => (hπ b).imp' (Ideal.Quotient.mk _) fun _ h => h) (fun a b ha hb => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
      exact Ideal.mul_mem_mul ha hb) (by rw [specAlgHom_comp_assoc, h0, h])
    rw [← MonObj.comp_pow] at h1
    rw [pow_succ', pow_mul]
    refine ih _ (y ^ p) _ (Ideal.Quotient.mkₐ_surjective k _) ?_ h1
    have : RingHom.ker (Ideal.Quotient.mkₐ k (RingHom.ker π ^ 2)) = RingHom.ker π ^ 2 := Ideal.mk_ker
    rw [this, ← pow_mul, ← pow_succ', hk]
end

lemma surjective_of_closed {S S' : CommRingCat.{0}} (f : S ⟶ S') [IsClosedImmersion (Spec.map f)] : Function.Surjective f := by
  have h := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map f)).2
  intro b
  obtain ⟨a, ha⟩ := h ((Scheme.ΓSpecIso S').inv b)
  refine ⟨(Scheme.ΓSpecIso S).hom a, ?_⟩
  have := congrArg (fun t => t.hom a) (Scheme.ΓSpecIso_naturality f)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [← this, ha]
  simp

end MainClauses.AbelianCuspForms.InfinitesimalPoints

namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj InfinitesimalPoints

theorem infinitesimal : St_infinitesimal := by
  intro k R _ _ p _ _ _ _ _ _ A y hy
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  have hb : Function.Bijective (algebraMap k (IsLocalRing.ResidueField R)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let r : R →ₐ[k] k := ((AlgEquiv.ofBijective (Algebra.ofId k (IsLocalRing.ResidueField R)) hb).symm : IsLocalRing.ResidueField R →ₐ[k] k).comp (IsScalarTower.toAlgHom k R _)
  have hr : Function.Surjective r := fun c => ⟨algebraMap k R c, r.commutes c⟩
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hN
  refine ⟨N, nilpotent p (CharP.cast_eq_zero k p) N k y r hr ?_ (Over.OverMorphism.ext (hy r))⟩
  rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective r hr)]
  exact pow_eq_zero_of_le Nat.lt_two_pow_self.le hN

theorem height : St_height := by
  intro k R _ _ p _ _ _ _ A₀ B pr π₀ π y hp hk hB hπ₀ hπ hy h1 x hx
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype k := Fintype.ofFinite k
  have : CharP k p := charP_of_card_eq_prime (by rw [← hk, Nat.card_eq_fintype_card])
  let _ : Algebra k R := ((algebraMap (AlgebraicClosure k) R).comp (algebraMap k _)).toAlgebra
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have hs : Spec.map (CommRingCat.ofHom (algebraMap k R)) =
      Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure k) R)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) := by
    rw [← Spec.map_comp]; rfl
  have hyw : y.left ≫ B.X.hom = Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure k) R)) := Over.w y
  let z : specAlong (algebraMap k R) ⟶ A₀.X := Over.homMk (y.left ≫ pr) (by
    change (y.left ≫ pr) ≫ A₀.X.hom = Spec.map _
    rw [Category.assoc, hB.isPullback.w, ← Category.assoc, hyw, hs])
  have hz : Spec.map (CommRingCat.ofHom (frobenius R p)) ≫ z.left = (1 : specAlong (algebraMap k R) ⟶ A₀.X).left := by
    rw [← hπ₀.2 R _ (frobenius R p) (fun _ => rfl) z]
    have a1 := hB.one_left (specAlong (algebraMap (AlgebraicClosure k) R)) (specAlong (algebraMap k R)) (𝟙 _) ((Category.id_comp _).trans hs)
    rw [← h1] at a1
    refine Eq.trans ?_ (a1.symm.trans (Category.id_comp _))
    change (y.left ≫ pr) ≫ π₀.left = (y.left ≫ π.left) ≫ pr
    rw [Category.assoc, Category.assoc, hπ]
  obtain ⟨C, _, _, j, e, _, he⟩ := exists_chart A₀.X
  obtain ⟨φ, hφ⟩ := factor_of_surjective j he z _ (fun q => ⟨q, PrimeSpectrum.ext (Ideal.ext fun a => q.2.pow_mem_iff_mem p hp.pos)⟩) hz
  have hc : ∀ c, φ c ^ p = algebraMap k R (e c) := fun c => by
    rw [hφ, ← one_eq j he] at hz
    have a1 : (Spec.map (CommRingCat.ofHom (frobenius R p)) ≫ Spec.map (CommRingCat.ofHom (φ : C →+* R))) ≫ j.left =
        Spec.map (CommRingCat.ofHom (((Algebra.ofId k R).comp e : C →ₐ[k] R) : C →+* R)) ≫ j.left := (Category.assoc _ _ _).trans hz
    rw [← Spec.map_comp] at a1
    exact congrArg (fun t => t.hom c) (Spec.map_injective ((cancel_mono j.left).1 a1))
  let R₀ : Subring R := (algebraMap (AlgebraicClosure k) R).range.comap (frobenius R p)
  let φ₀ : C →+* R₀ := (φ : C →+* R).codRestrict R₀ fun c => ⟨algebraMap k _ (e c), (hc c).symm⟩
  let a₀ : AlgebraicClosure k →+* R₀ := (algebraMap (AlgebraicClosure k) R).codRestrict R₀ fun c => ⟨c ^ p, map_pow _ _ _⟩
  have hj : j.left ≫ A₀.X.hom = Spec.map (CommRingCat.ofHom (algebraMap k C)) := Over.w j
  have hw : (Spec.map (CommRingCat.ofHom φ₀) ≫ j.left) ≫ A₀.X.hom = Spec.map (CommRingCat.ofHom a₀) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) := by
    rw [Category.assoc, hj, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact φ.commutes a
  have b1 := hB.isPullback.lift_fst _ _ hw
  have b2 := hB.isPullback.lift_snd _ _ hw
  generalize hB.isPullback.lift _ _ hw = y₀ at b1 b2
  have b3 : Spec.map (CommRingCat.ofHom R₀.subtype) ≫ y₀ = y.left := by
    refine hB.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, b1, ← Category.assoc, ← Spec.map_comp]
      exact (congrArg (·.left) hφ).symm
    · rw [Category.assoc, b2, ← Spec.map_comp]
      exact hyw.symm
  have : IsSeparated (y₀ ≫ B.X.hom) := by rw [b2]; infer_instance
  have : IsSeparated y₀ := IsSeparated.of_comp y₀ B.X.hom
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom R₀.subtype) ≫ y₀) := by rw [b3]; exact hy
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom R₀.subtype)) := IsClosedImmersion.of_comp _ y₀
  obtain ⟨⟨x, c, hc⟩, rfl⟩ := surjective_of_closed (CommRingCat.ofHom R₀.subtype) x
  change x ^ p = 0
  have hc' : algebraMap (AlgebraicClosure k) R c = x ^ p := hc
  by_cases h0 : c = 0
  · rw [← hc', h0, map_zero]
  · exact absurd (hc' ▸ (Ne.isUnit h0).map (algebraMap (AlgebraicClosure k) R)) (Ideal.pow_mem_of_mem _ hx p hp.pos)

end MainClauses.AbelianCuspForms
