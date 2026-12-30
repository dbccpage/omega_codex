import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Motives.Shtukas.AbelianVarieties.Statement.NumberFieldTheorems

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.FaltingsTheorems
open CategoryTheory AlgebraicGeometry MonObj ShtukaTheory.Abelian

section
variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L] (X : ℕ) (A : AbelianVariety K)

abbrev Geo : Type := specOver K L ⟶ A.X

variable {L A} in
def OnTorsion (n : ℕ) (φ : Geo L A → Geo L A) : Prop := ∀ P Q, P ^ n = 1 → Q ^ n = 1 → φ (P * Q) = φ P * φ Q

def LevelTate : Prop := ∃ N : ℕ, 0 < N ∧ N ≤ X ∧ ∀ n : ℕ, n ≠ 0 → ∀ φ : Geo L A → Geo L A, OnTorsion n φ →
  (∀ (s : Gal(L/K)) P, P ^ n = 1 → φ (specAut s ≫ P) = specAut s ≫ φ P) →
    ∃ f : A.X ⟶ A.X, IsMonHom f ∧ ∀ P : Geo L A, P ^ n = 1 → P ≫ f = φ P ^ N

def LevelImage : Prop := ∀ n : ℕ, n ≠ 0 → ∃ N : ℕ, 0 < N ∧ N ≤ X ∧ ∀ φ : Geo L A → Geo L A, OnTorsion n φ →
  (∀ (u : A.X ⟶ A.X), IsMonHom u → ∀ P : Geo L A, P ^ n = 1 → φ (P ≫ u) = φ P ≫ u) →
    ∃ l : List Gal(L/K), ∀ P, P ^ n = 1 → φ P ^ N = (l.map (specAut · ≫ P)).prod
end

def StTransport : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
  ∃ X, LevelTate (AlgebraicClosure K) X A ∧ LevelImage (AlgebraicClosure K) X A

def All (p : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    {A : AbelianVariety K} {ρ : Representation ℚ_[ℓ] Gal(L/K) V}, TateModule A ρ → Prop) : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (ℓ : ℕ) [Fact ℓ.Prime] (V : Type) [AddCommGroup V] [Module ℚ_[ℓ] V]
    (A : AbelianVariety K) (ρ : Representation ℚ_[ℓ] Gal(L/K) V) (S : TateModule A ρ), p S

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
  {A : AbelianVariety K} {ρ : Representation ℚ_[ℓ] Gal(L/K) V} (S : TateModule A ρ)

def ends : Set (Module.End ℚ_[ℓ] V) := {f | ∃ φ, IsMonHom φ ∧ S.Induces S φ f}

def Small (j : ℕ) (u : Module.End ℚ_[ℓ] V) : Prop := ∀ a, S.point a = 1 → ∃ b, S.point b = 1 ∧ u a = ℓ ^ j • b
end

def StInduced : Prop := All fun {_ _ _ _ _ _ _ _ _ _ A ρ} S =>
  (∀ φ : A.X ⟶ A.X, IsMonHom φ → ∃! f, S.Induces S φ f) ∧ ∀ f ∈ ends S, Small S 0 f ∧ ∀ σ, Commute (ρ σ) f

def StClosed : Prop := All fun {_ _ _ _ _ ℓ _ V _ _ _ _} S => ∀ u : Module.End ℚ_[ℓ] V, (∃ k : ℕ, Small S 0 (ℓ ^ k • u)) ∧
  ∀ (D : Submodule ℚ_[ℓ] (Module.End ℚ_[ℓ] V)) (X : ℕ), (∀ j, ∃ N : ℕ, 0 < N ∧ N ≤ X ∧ ∃ f ∈ D, Small S j (f - N • u)) → u ∈ D

def StLevel : Prop := All fun {_ L _ _ _ ℓ _ V _ _ A ρ} S => ∀ X, LevelTate L X A → ∃ N : ℕ, 0 < N ∧ N ≤ X ∧
  ∀ (j : ℕ) (u : Module.End ℚ_[ℓ] V), Small S 0 u → (∀ σ, Small S j (ρ σ * u - u * ρ σ)) → ∃ f ∈ ends S, Small S j (f - N • u)

def StSpan : Prop := All fun {_ L _ _ _ ℓ _ V _ _ A ρ} S => ∀ X, LevelImage L X A → ∀ c : Module.End ℚ_[ℓ] V,
  (∀ f ∈ ends S, Commute c f) → c ∈ Submodule.span ℚ_[ℓ] (Set.range ρ)

def StRing : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
  (ρ : Representation ℚ_[ℓ] Gal(AlgebraicClosure K/K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ),
  IsSemisimpleRing (Algebra.adjoin ℚ_[ℓ] (ends S))

def StSemi : Prop := ∀ (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k G V) (E : Set (Module.End k V)), IsSemisimpleRing (Algebra.adjoin k E) → (∀ f ∈ E, ∀ σ, Commute (ρ σ) f) →
  (∀ c, (∀ f ∈ E, Commute c f) → c ∈ Submodule.span k (Set.range ρ)) → ρ.IsSemisimpleRepresentation

def StMasser : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (W : VersalFamily.Witness ℓ d) (g : ℕ), ∃ C : ℕ,
  ∀ (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] (x), (W.family g).IsPointOfBase x → (∀ i, x i ∈ K) →
    ∃ b : ℕ, 0 < b ∧ b ≤ C * (Module.finrank ℚ K * ShtukaTheory.Abelian.height x) ^ C ∧ ∀ (j : ℕ) (u : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]),
      (∀ σ ∈ K.fixingSubgroup, ∃ w, (W.family g).gal σ x * u - u * (W.family g).gal σ x = ℓ ^ j • w) →
      ∃ w, ∀ σ ∈ K.fixingSubgroup, Commute ((W.family g).gal σ x) (b • u + ℓ ^ j • w)

theorem faltings_of (h₀ : StTransport) (h₁ : StInduced) (h₂ : StClosed) (h₃ : StLevel) (h₄ : StSpan) (h₅ : StRing) (h₆ : StSemi) :
    MainClauses.AbelianCuspForms.Faltings := by
  intro K _ _ B ℓ _ n ρ T
  let A : AbelianVariety K := @AbelianVariety.mk K _ B.X B.grp B.isProper B.geomIntegral
  let S : TateModule A ρ := ⟨T.point, T.point_add, T.range, T.kernel, T.galois⟩
  obtain ⟨X, t, i⟩ := h₀ K A
  refine ⟨h₆ _ _ _ ρ (ends S) (h₅ K A ℓ n ρ S) (fun f hf => ((h₁ _ _ _ _ A ρ S).2 f hf).2) (h₄ _ _ _ _ A ρ S X i), fun u hu => ?_⟩
  obtain ⟨N, p, le, h⟩ := h₃ _ _ _ _ A ρ S X t
  obtain ⟨k, hk⟩ := (h₂ _ _ _ _ A ρ S u).1
  have one : S.point 0 = 1 := by
    have := S.point_add 0 0
    rw [add_zero] at this
    exact left_eq_mul.1 this
  have m : ℓ ^ k • u ∈ Submodule.span ℚ_[ℓ] (ends S) := by
    refine (h₂ _ _ _ _ A ρ S _).2 _ X fun j => ⟨N, p, le, ?_⟩
    obtain ⟨f, hf, s⟩ := h j _ hk fun σ a _ => ⟨0, one, by rw [((hu σ).smul_right _).eq, sub_self, smul_zero]; rfl⟩
    exact ⟨f, Submodule.subset_span hf, s⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ_[ℓ]] at m
  exact (Submodule.smul_mem_iff _ (by exact_mod_cast pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero)).1 m

end AbelianMotives.ClassicalResults₂.FaltingsTheorems
