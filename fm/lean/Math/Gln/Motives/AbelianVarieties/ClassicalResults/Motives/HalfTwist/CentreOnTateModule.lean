import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SimpleFactorLinearAlgebra
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.HomologyAndWeil
import Gln.Results.Clauses.AbelianVarieties.TateModules.SimpleFactor

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂.SimpleFactorLinearAlgebra
open CategoryTheory AlgebraicGeometry MonObj Matrix NumberField MainClauses.AbelianCuspForms MainClauses.AbelianCuspForms.SimpleFactorConstituent

open HomologyLatticeEndomorphisms in
theorem lat : St_lattice := by
  intro K _ _ A
  have hc := coordinates
  have hi := induced
  obtain ⟨g, r, hdim, hT⟩ := homology_and_weil_holds.homology K A
  obtain ⟨ρ, S, -, hS⟩ := hT 2
  refine ⟨⟨g, r, hdim, fun φ ψ h h' hr => ?_, fun φ ψ h h' => ?_, fun φ ψ h h' => ?_, ?_, fun ℓ _ => ?_⟩⟩
  · rw [← mul_inv_eq_one]
    refine (homology_and_weil_holds.classical K).torsion A A 2 _ Nat.prime_two (hom_mul h (hom_inv h')) fun y hy => ?_
    obtain ⟨a, rfl⟩ := (S.range y).2 hy
    rw [MonObj.comp_mul, GrpObj.comp_inv, hS φ h a, hS ψ h' a, hr, mul_inv_cancel]
  · apply HomologyLatticeEndomorphisms.cast_inj (ℓ := 2)
    refine HomologyLatticeEndomorphisms.induces_unique hc hi S (hom_mul h h') (hS _ (hom_mul h h')) fun a => ?_
    rw [MonObj.comp_mul, hS φ h a, hS ψ h' a, ← S.point_add, Matrix.map_add _ Int.cast_add, map_add, LinearMap.add_apply]
  · apply HomologyLatticeEndomorphisms.cast_inj (ℓ := 2)
    refine HomologyLatticeEndomorphisms.induces_unique hc hi S (hom_comp h h') (hS _ (hom_comp h h')) fun a => ?_
    have := Matrix.map_mul (L := r ψ) (M := r φ) (f := Int.castRingHom ℚ_[2])
    simp only [Int.coe_castRingHom] at this
    rw [← Category.assoc, hS φ h a, hS ψ h', this, Matrix.toLin'_mul, LinearMap.comp_apply]
  · apply HomologyLatticeEndomorphisms.cast_inj (ℓ := 2)
    refine HomologyLatticeEndomorphisms.induces_unique hc hi S hom_id (hS _ hom_id) fun a => ?_
    rw [Category.comp_id, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.toLin'_one, LinearMap.id_apply]
  · obtain ⟨ρ', S', hρ', hS'⟩ := hT ℓ
    refine ⟨⟨((hc K ℓ A).2 _ ρ' S').choose⟩, fun T => ?_⟩
    obtain ⟨e, he, hg⟩ := HomologyLatticeEndomorphisms.compare hc hi S' T
    refine ⟨continuous_of hρ' T.ρ e hg, e, fun φ h x => ?_⟩
    rw [he, he, hS' φ h x, Matrix.toLin'_apply]

theorem cen : St_centre_field := centre_field (division homology_and_weil_holds.classical) lat end_free

theorem fal (hF : Faltings) : St_faltings :=
  faltings (published_of_homology_faltings homology_and_weil_holds.homology hF) coordinates extend_semisimple commutant_extend

theorem bar_mul {a b c : ℕ} (x : Matrix (Fin a) (Fin b) ℚ_[2]) (y : Matrix (Fin b) (Fin c) ℚ_[2]) : bar (x * y) = bar x * bar y :=
  Matrix.map_mul
theorem bar_one {a : ℕ} : bar (1 : SquareMatrix₁₄ a ℚ_[2]) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem bar_nsmul {a : ℕ} (m : ℕ) (x : SquareMatrix₁₄ a ℚ_[2]) : bar (m • x) = m • bar x :=
  map_nsmul (algebraMap ℚ_[2] (PadicAlgCl 2)).mapMatrix m x
theorem bar_rat {a : ℕ} (x : SquareMatrix₁₄ a ℚ) : bar (rat ℚ_[2] x) = rat (PadicAlgCl 2) x := rat_map _ x

variable {K : Type} [Field K] [NumberField K]

theorem coords {A : AbelianVariety K} (Λ : HomologyLattice A) (S : Tate 2 A) :
    ∃ (U : Matrix (Fin S.N) (Fin (2 * Λ.g)) ℚ_[2]) (U' : Matrix (Fin (2 * Λ.g)) (Fin S.N) ℚ_[2]), U * U' = 1 ∧ U' * U = 1 ∧
      ∀ φ, IsMonHom φ → S.Induces S φ (U * rat ℚ_[2] (EndomorphismAlgebraCentre.R Λ φ) * U') := by
  obtain ⟨U, U', h₁, h₂, h⟩ := lattice_matrix Λ S
  refine ⟨U, U', h₁, h₂, fun φ hφ => ?_⟩
  convert h φ hφ using 3
  ext i j
  exact Rat.cast_intCast _

theorem gal_comm {A : AbelianVariety K} {S : Tate 2 A} {φ : A.X ⟶ A.X} (hφ : IsMonHom φ) {m : ℕ} (hm : 0 < m) {u : SquareMatrix₁₄ S.N ℚ_[2]}
    (h : S.Induces S φ (m • u)) (σ) : bar u * bar (S.ρ σ).val = bar (S.ρ σ).val * bar u := by
  have := (induced K 2 A A S S φ hφ).2.1 _ h σ
  rw [smul_mul_assoc, mul_smul_comm] at this
  rw [← bar_mul, cancel hm this, bar_mul]

theorem centre (Q : Pair K ℂ) [NumberField Q.E] (S : Tate 2 Q.A) : ∃ (N : ℕ) (z : Q.E →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (U : Matrix (Fin S.N) (Fin N) ℚ_[2])
    (U' : Matrix (Fin N) (Fin S.N) ℚ_[2]) (Z : Q.E →ₙ+* SquareMatrix₁₄ S.N ℚ_[2]), U * U' = 1 ∧ U' * U = 1 ∧ (∀ a, Z a = U * rat ℚ_[2] (z a) * U') ∧
    Z 1 = 1 ∧ (∀ a, ∃ (m : ℕ) (e : Q.A.Centre), 0 < m ∧ m • a = Q.toImageField e ∧ S.Induces S e.1 (m • Z a)) ∧
    ∀ (l : Q.E →+* PadicAlgCl 2) (n d : ℕ) (t : Rep K 2 n), Constituent Q.A (Q.lam l) d t →
      ∃ v : (Fin d → Fin n → PadicAlgCl 2) →ₗ[PadicAlgCl 2] (Fin S.N → PadicAlgCl 2), Function.Injective v ∧
        (∀ y, y ∈ Set.range v ↔ ∀ a, bar (Z a) *ᵥ y = l a • y) ∧ ∀ σ x, v (fun a => (t σ).val *ᵥ x a) = bar (S.ρ σ).val *ᵥ v x := by
  obtain ⟨Λ⟩ := lat K Q.A
  obtain ⟨-, z, hz, hden, -⟩ := (cen K).1 Q Λ
  obtain ⟨U, U', h₁, h₂, hind⟩ := coords Λ S
  obtain ⟨Z, hZ⟩ : ∃ Z : Q.E →ₙ+* SquareMatrix₁₄ S.N ℚ_[2], ∀ a, Z a = U * rat ℚ_[2] (z a) * U' :=
    ⟨(corner U U' h₂).comp ((Rat.castHom ℚ_[2]).mapMatrix.comp z.toRingHom).toNonUnitalRingHom, fun _ => rfl⟩
  have he (e : Q.A.Centre) : S.Induces S e.1 (Z (Q.toImageField e)) := by
    rw [hZ, hz]
    exact hind e.1 e.2.1
  refine ⟨_, z, U, U', Z, h₁, h₂, hZ, by rw [hZ, map_one, rat_one, Matrix.mul_one, h₁], fun a => ?_, ?_⟩
  · obtain ⟨m, e, hm, h⟩ := hden a
    exact ⟨m, e, hm, h, by rw [← map_nsmul, h]; exact he e⟩
  rintro l n d t ⟨-, -, T, j, hj, hjt, hr⟩
  have hid : IsMonHom (𝟙 Q.A.X) := inferInstance
  obtain ⟨C, hC⟩ := (induced K 2 _ _ T S _ hid).1.exists
  obtain ⟨C', hC'⟩ := (induced K 2 _ _ S T _ hid).1.exists
  have e₁ : C' * C = 1 := induces_unique (by simpa using induces_comp hC hC') (induces_id T)
  have e₂ : C * C' = 1 := induces_unique (by simpa using induces_comp hC' hC) (induces_id S)
  have inj (x y) (h : bar C *ᵥ x = bar C *ᵥ y) : x = y := by
    simpa only [mulVec_mulVec, ← bar_mul, e₁, bar_one, one_mulVec] using congrArg (bar C' *ᵥ ·) h
  have sw (e : Q.A.Centre) (M) (hM : T.Induces T e.1 M) (x) : bar (Z (Q.toImageField e)) *ᵥ bar C *ᵥ x = bar C *ᵥ bar M *ᵥ x := by
    have : Z (Q.toImageField e) * C = C * M :=
      induces_unique (φ := e.1) (by simpa using induces_comp hC (he e)) (by simpa using induces_comp hM hC)
    rw [mulVec_mulVec, mulVec_mulVec, ← bar_mul, this, bar_mul]
  refine ⟨(bar C).mulVecLin ∘ₗ j, fun x y h => hj (inj _ _ h), fun y => ⟨?_, fun h => ?_⟩, fun σ x => ?_⟩
  · rintro ⟨x, rfl⟩ a
    obtain ⟨m, e, hm, h⟩ := hden a
    obtain ⟨M, hM⟩ := (induced K 2 _ _ T T _ e.2.1).1.exists
    have h' : bar M *ᵥ j x = l (Q.toImageField e) • j x := (hr _).1 ⟨x, rfl⟩ e M hM
    have := sw e M hM (j x)
    rw [h', mulVec_smul, ← h, map_nsmul, map_nsmul, bar_nsmul, smul_mulVec, smul_assoc] at this
    exact cancel hm this
  · obtain ⟨y, rfl⟩ : ∃ x, bar C *ᵥ x = y := ⟨bar C' *ᵥ y, by rw [mulVec_mulVec, ← bar_mul, e₂, bar_one, one_mulVec]⟩
    obtain ⟨x, rfl⟩ := (hr y).2 fun e M hM => inj _ _ ((sw e M hM y).symm.trans ((h _).trans (mulVec_smul _ _ _).symm))
    exact ⟨x, rfl⟩
  · change bar C *ᵥ j _ = _ *ᵥ bar C *ᵥ j x
    rw [hjt, mulVec_mulVec, mulVec_mulVec, ← bar_mul, (induced K 2 _ _ T S _ hid).2.1 _ hC σ, bar_mul]

theorem factor {n : ℕ} (A : AbelianVariety K) (T : Tate 2 A) (t : Rep K 2 n) (ht : MainClauses.AbelianCuspForms.Irreducible t) (h : Embeds t T.bar) :
    ∃ (B : AbelianVariety K) (S : Tate 2 B) (m : ℕ) (i : B.X ⟶ A.X) (p : A.X ⟶ B.X), B.Simple ∧ Embeds t S.bar ∧ 0 < m ∧
      IsMonHom i ∧ IsMonHom p ∧ i ≫ p = 𝟙 B.X ^ m := by
  obtain ⟨j, hj, hjt⟩ := h
  obtain ⟨r, m, B, i, p, hm, hB, -, hsum⟩ := (homology_and_weil_holds.classical K).poincare A
  have S : ∀ a, Tate 2 (B a) := fun a => ((lat K (B a)).some.tate 2).1.some
  choose I hI using fun a => (induced K 2 (B a) A (S a) T (i a) (hB a).2.1).1.exists
  choose P hP using fun a => (induced K 2 A (B a) T (S a) (p a) (hB a).2.2.1).1.exists
  have hs : ∑ a, I a * P a = m • 1 :=
    induces_unique (induces_sum _ _ fun a => induces_comp (hP a) (hI a)) (hsum ▸ induces_pow T m)
  obtain ⟨x, hx⟩ := SimpleFactorConstituent.exists_ne ht.1 j hj
  have : ∃ a, (P a).map (algebraMap ℚ_[2] (PadicAlgCl 2)) *ᵥ j x ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 := congrArg (fun M => (algebraMap ℚ_[2] (PadicAlgCl 2)).mapMatrix M *ᵥ j x) hs
    simp only [map_sum, map_nsmul, map_one, RingHom.mapMatrix_apply, Matrix.map_mul, sum_mulVec, ← mulVec_mulVec, hc, mulVec_zero,
      Finset.sum_const_zero, smul_mulVec, one_mulVec] at h1
    rw [← Nat.cast_smul_eq_nsmul (PadicAlgCl 2)] at h1
    exact hx ((smul_eq_zero.1 h1.symm).resolve_left (Nat.cast_ne_zero.2 hm.ne'))
  obtain ⟨a, ha⟩ := this
  refine ⟨B a, S a, m, i a, p a, (hB a).1,
    embeds_of_ne ht (((P a).map (algebraMap ℚ_[2] (PadicAlgCl 2))).mulVecLin ∘ₗ j) (fun σ y => ?_) x ha, hm, (hB a).2⟩
  simp only [LinearMap.comp_apply, mulVecLin_apply]
  rw [hjt, mulVec_mulVec, mulVec_mulVec, bar_comm ((induced K 2 A (B a) T (S a) (p a) (hB a).2.2.1).2.1 _ (hP a))]

theorem simple_part (hF : Faltings) {n : ℕ} (κ : PadicAlgCl 2 →+* ℂ) (B : AbelianVariety K) (S : Tate 2 B) (t : Rep K 2 n)
    (hB : B.Simple) (ht : MainClauses.AbelianCuspForms.Irreducible t) (hS : Embeds t S.bar) : ∃ (P : Pair K ℂ) (ψ : P.E →+* PadicAlgCl 2) (d : ℕ),
      P.A = B ∧ NumberField P.E ∧ κ.comp ψ = P.E.subtype ∧ Constituent P.A (P.lam ψ) d t := by
  have hC := homology_and_weil_holds.classical
  have h₂ := index lat (division hC) cen end_free (square tensor_simple)
  have h₃ := constituent lat (division hC) cen end_free (fal hF) (isotypic eigenspaces (matrix_units eigenspaces tensor_simple)) induced
  obtain ⟨P, rfl⟩ := (cen K).2 B hB
  obtain ⟨ψ₀, f, x, hx, hf, hc⟩ := exists_part cen eigenspaces lat induced P S t ht hS
  obtain ⟨d, hd⟩ := (h₂ K P).2.1.exists
  obtain ⟨n₀, t₀, h₀, -⟩ := h₃ K 2 P ψ₀ d hd
  have hs := schur (GaloisGroup K) (PadicAlgCl 2) n n₀ t t₀
  have he : Equivalent t₀ t := (hs.2.2 (hs.2.1 ht h₀.2.1 (embeds_constituent induced S ht h₀ f x hx hf hc))).2.1
  have hcon : Constituent P.A (P.lam ψ₀) d t := (constituent_unique induced schur K 2 P.A _ n₀ n d t₀ t h₀).2.1 he
  obtain ⟨ψ, hψ⟩ := «section» 2 κ (twist P (κ.comp ψ₀)).E (h₂ K _).1
  refine ⟨twist P (κ.comp ψ₀), ψ, d, rfl, (h₂ K _).1, hψ, ?_⟩
  have : (twist P (κ.comp ψ₀)).lam ψ = P.lam ψ₀ := funext fun c => κ.injective (DFunLike.congr_fun hψ _)
  rw [this]
  exact hcon

theorem extend {A : AbelianVariety K} (Λ : HomologyLattice A) (t : (A.X ⟶ A.X) → ℂ)
    (h : ∀ φ φ', IsMonHom φ → IsMonHom φ' → t (φ * φ') = t φ + t φ') :
    ∃ ν : SquareMatrix₁₄ (2 * Λ.g) ℚ →ₗ[ℚ] ℂ, ∀ φ, IsMonHom φ → ν (EndomorphismAlgebraCentre.R Λ φ) = t φ := by
  have hx (x : HomologyLatticeEndomorphisms.order Λ) : ∃ φ, IsMonHom φ ∧ Λ.r φ = x.1 := x.2
  choose b hb hr using hx
  obtain ⟨ν, hν⟩ := (Module.Baer.of_divisible ℂ).extension_property_addMonoidHom
    ((HomologyLatticeEndomorphisms.intMatrixToRat _).comp (HomologyLatticeEndomorphisms.order Λ).subtype).toAddMonoidHom ((HomologyLatticeEndomorphisms.toQ_injective _).comp Subtype.val_injective)
    (AddMonoidHom.mk' (fun x => t (b x)) fun x y => by
      rw [← h _ _ (hb x) (hb y)]
      exact congrArg t (Λ.inj _ _ (hb _) (HomologyLatticeEndomorphisms.hom_mul (hb _) (hb _)) (by rw [Λ.add _ _ (hb _) (hb _), hr, hr, hr]; rfl)))
  exact ⟨ν.toRatLinearMap, fun φ hφ => (DFunLike.congr_fun hν ⟨Λ.r φ, φ, hφ, rfl⟩).trans (congrArg t (Λ.inj _ _ (hb _) hφ (hr _)))⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂.SimpleFactorLinearAlgebra
