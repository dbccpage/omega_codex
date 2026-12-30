import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.TateModuleStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.HomologyAndWeil
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates
import Gln.Results.Clauses.AbelianVarieties.TateModules.InducedMatrix

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory AlgebraicGeometry MonObj Matrix MainClauses.AbelianCuspForms

namespace TraceForm
variable {K : Type} [Field K] [NumberField K]

theorem torsion_free (H : ClassicalOver K) {A B : AbelianVariety K} (φ : A.X ⟶ B.X) [IsMonHom φ] {k : ℕ}
    (hk : 0 < k) (h : φ ^ k = 1) : φ = 1 := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (k + 1)
  refine H.torsion A B q φ hp inferInstance fun y ⟨m, hm⟩ => ?_
  have h1 : (y ≫ φ) ^ q ^ m = 1 := by rw [← MonObj.pow_comp, hm, MonObj.one_comp]
  have h2 : (y ≫ φ) ^ k = 1 := by rw [← MonObj.comp_pow, h, MonObj.comp_one]
  have hc : (q ^ m).Coprime k :=
    Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hk hq))
  exact (pow_eq_one_iff_of_coprime hc).1 ⟨h1, h2⟩

section
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y Z : C}

theorem prod_comp [MonObj Y] [MonObj Z] (φ : Y ⟶ Z) [IsMonHom φ] (L : List (X ⟶ Y)) (h : ∀ x ∈ L, x ≫ φ = 1) :
    L.prod ≫ φ = 1 := by
  induction L with
  | nil => exact MonObj.one_comp φ
  | cons x L ih =>
    rw [List.prod_cons, MonObj.mul_comp, h x (by simp), ih fun y hy => h y (by simp [hy]), _root_.mul_one]

theorem comp_prod [MonObj Z] (φ : X ⟶ Y) (L : List (Y ⟶ Z)) (h : ∀ x ∈ L, φ ≫ x = 1) : φ ≫ L.prod = 1 := by
  induction L with
  | nil => exact MonObj.comp_one φ
  | cons x L ih =>
    rw [List.prod_cons, MonObj.comp_mul, h x (by simp), ih fun y hy => h y (by simp [hy]), _root_.mul_one]
end

theorem exists_idempotent (H : ClassicalOver K) (A : AbelianVariety K) (φ : A.X ⟶ A.X) [IsMonHom φ] (hφ : φ ≠ 1) :
    ∃ (ξ : A.X ⟶ A.X) (N : ℕ), IsMonHom ξ ∧ 0 < N ∧ ξ ≫ φ ≠ 1 ∧ (ξ ≫ φ) ≫ ξ ≫ φ = (ξ ≫ φ) ^ N := by
  obtain ⟨r, m, B, i, p, hm, h1, -, h3⟩ := H.poincare A
  have hi : ∀ a, IsMonHom (i a) := fun a => (h1 a).2.1
  have hp : ∀ a, IsMonHom (p a) := fun a => (h1 a).2.2.1
  have : ∃ a b, i a ≫ φ ≫ p b ≠ 1 := by
    by_contra hn
    have hn' : ∀ a b, i a ≫ φ ≫ p b = 1 := fun a b => by
      by_contra h
      exact hn ⟨a, b, h⟩
    have ha : ∀ a, i a ≫ φ = 1 := fun a => by
      refine torsion_free H _ hm ?_
      have := comp_prod (i a ≫ φ) (List.ofFn fun b => p b ≫ i b) fun x hx => by
        obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hx
        rw [← Category.assoc, Category.assoc (i a), hn', MonObj.one_comp]
      rwa [h3, MonObj.comp_pow, Category.comp_id] at this
    refine hφ (torsion_free H _ hm ?_)
    have := prod_comp φ (List.ofFn fun b => p b ≫ i b) fun x hx => by
      obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hx
      rw [Category.assoc, ha, MonObj.comp_one]
    rwa [h3, MonObj.pow_comp, Category.id_comp] at this
  obtain ⟨a, b, hab⟩ := this
  obtain ⟨hf, hs⟩ := H.isogeny _ _ _ (h1 a).1 (h1 b).1 inferInstance hab
  obtain ⟨ψ, N, hψ, hN, -, e⟩ := H.inverse _ _ _ inferInstance hf hs
  refine ⟨p b ≫ ψ ≫ i a, N, inferInstance, hN, fun h => (h1 b).1.1 ?_, ?_⟩
  · refine torsion_free H _ (Nat.mul_pos hm hN) ?_
    have : i b ≫ ((p b ≫ ψ ≫ i a) ≫ φ) ≫ p b = (i b ≫ p b) ≫ ψ ≫ i a ≫ φ ≫ p b := by simp only [Category.assoc]
    rw [h, MonObj.one_comp, MonObj.comp_one, e, (h1 b).2.2.2, MonObj.comp_pow, Category.comp_id, ← pow_mul] at this
    exact this.symm
  · have : ((p b ≫ ψ ≫ i a) ≫ φ) ≫ (p b ≫ ψ ≫ i a) ≫ φ = p b ≫ (ψ ≫ i a ≫ φ ≫ p b) ≫ ψ ≫ i a ≫ φ := by
      simp only [Category.assoc]
    rw [this, e, MonObj.pow_comp, Category.id_comp, MonObj.comp_pow]
    simp only [Category.assoc]

variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
  {ρ : Representation ℚ_[ℓ] (GaloisGroup K) V} {A : AbelianVariety K}

theorem existsUnique_induces (S : TateModule A ρ) (φ : A.X ⟶ A.X) [IsMonHom φ] : ∃! f, S.Induces S φ f := by
  obtain ⟨T, e, he, -⟩ := (coordinates K ℓ A).2 V ρ S
  obtain ⟨M, hM, hu⟩ := (induced K ℓ A A T T φ inferInstance).1
  refine ⟨e.symm.toLinearMap ∘ₗ M.toLin' ∘ₗ e.toLinearMap, fun a => ?_, fun f hf => ?_⟩
  · rw [he, he, ← hM]
    simp
  · have := hu (LinearMap.toMatrix' (e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap)) fun x => by
      obtain ⟨a, rfl⟩ := e.surjective x
      rw [← he, hf, he, LinearMap.toMatrix'_mulVec]
      simp
    rw [← this]
    ext a
    simp

def pointHom (S : TateModule A ρ) : Multiplicative V →* (specOver K (AlgebraicClosure K) ⟶ A.X) :=
  MonoidHom.mk' (fun x => S.point x.toAdd) fun x y => by rw [toAdd_mul, S.point_add]

theorem point_zero (S : TateModule A ρ) : S.point 0 = 1 := (pointHom S).map_one

theorem point_nsmul (S : TateModule A ρ) (N : ℕ) (a : V) : S.point (N • a) = S.point a ^ N :=
  (pointHom S).map_pow (.ofAdd a) N

theorem main [FiniteDimensional ℚ_[ℓ] V] (H : ClassicalOver K) (S : TateModule A ρ) (φ : A.X ⟶ A.X) [IsMonHom φ]
    (f : Module.End ℚ_[ℓ] V) (hf : S.Induces S φ f) (h0 : f ≠ 0) :
    ∃ (ξ : A.X ⟶ A.X) (g : Module.End ℚ_[ℓ] V), IsMonHom ξ ∧ S.Induces S ξ g ∧ LinearMap.trace _ _ (f * g) ≠ 0 := by
  have hφ : φ ≠ 1 := fun h => h0 <| (existsUnique_induces S φ).unique hf fun a => by
    rw [h, MonObj.comp_one, LinearMap.zero_apply, point_zero]
  obtain ⟨ξ, N, hξ, hN, hne, e⟩ := exists_idempotent H A φ hφ
  obtain ⟨g, hg, -⟩ := existsUnique_induces S ξ
  have hw : S.Induces S (ξ ≫ φ) (f * g) := fun a => by rw [← Category.assoc, hg, hf, Module.End.mul_apply]
  refine ⟨ξ, g, hξ, hg, fun ht => hne ?_⟩
  generalize f * g = h at hw ht
  have hsq : h * h = N • h := (existsUnique_induces S ((ξ ≫ φ) ≫ ξ ≫ φ)).unique
    (fun a => by rw [← Category.assoc, hw, hw, Module.End.mul_apply])
    (fun a => by rw [e, MonObj.comp_pow, hw, LinearMap.smul_apply, point_nsmul])
  have hN' : (N : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hid : IsIdempotentElem ((N : ℚ_[ℓ])⁻¹ • h) := by
    rw [IsIdempotentElem, smul_mul_smul_comm, hsq, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul, _root_.mul_assoc,
      inv_mul_cancel₀ hN', _root_.mul_one]
  have hz := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid (by rw [map_smul, ht, smul_zero])
  have hh : h = 0 := (smul_eq_zero.1 hz).resolve_left (inv_ne_zero hN')
  refine H.torsion A A ℓ _ Fact.out inferInstance fun y hy => ?_
  obtain ⟨a, rfl⟩ := (S.range y).2 hy
  rw [hw, hh, LinearMap.zero_apply, point_zero]

end TraceForm

theorem traceForm : StTraceForm := fun K _ _ A _ _ _ _ S φ f hφ hf h0 =>
  @TraceForm.main K _ _ _ _ _ _ _ _ (Bridge.toCol A) _ (homology_and_weil_holds.classical K) (Bridge.tateToCol S) φ hφ f hf h0

end AbelianMotives.ClassicalResults₂.Rosati
