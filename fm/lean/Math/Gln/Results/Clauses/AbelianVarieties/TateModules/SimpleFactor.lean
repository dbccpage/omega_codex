import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Matrix
open scoped Classical

namespace SimpleFactorConstituent

theorem embeds_of_ne {G k : Type} [Field k] {m n : ℕ} {t : G → GL (Fin m) k} {r : G → GL (Fin n) k} (ht : Irreducible t)
    (f : (Fin m → k) →ₗ[k] (Fin n → k)) (hf : ∀ g x, f ((t g).val *ᵥ x) = (r g).val *ᵥ f x) (x : Fin m → k) (hx : f x ≠ 0) : Embeds t r := by
  refine ⟨f, ?_, hf⟩
  rcases ht.2 (LinearMap.ker f) (fun g y hy => by rw [LinearMap.mem_ker] at hy ⊢; rw [hf, hy, mulVec_zero]) with h | h
  · exact LinearMap.ker_eq_bot.1 h
  · exact absurd (LinearMap.mem_ker.1 (h.symm ▸ Submodule.mem_top : x ∈ LinearMap.ker f)) hx

theorem exists_ne {k : Type} [Field k] {m n : ℕ} (hm : 0 < m) (j : (Fin m → k) →ₗ[k] (Fin n → k)) (hj : Function.Injective j) : ∃ x, j x ≠ 0 :=
  ⟨fun _ => 1, fun h => one_ne_zero (congrFun (hj (h.trans j.map_zero.symm)) ⟨0, hm⟩)⟩

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {A B C : AbelianVariety K}

theorem induces_unique {S : Tate ℓ A} {T : Tate ℓ B} {φ : A.X ⟶ B.X} {M M' : Matrix (Fin T.N) (Fin S.N) ℚ_[ℓ]}
    (h : S.Induces T φ M) (h' : S.Induces T φ M') : M = M' := by
  have key : ∀ x i, ‖((M - M') *ᵥ x) i‖ ≤ 1 := fun x => (T.ker _).1 (by
    rw [sub_mulVec, ofAdd_sub, map_div, h x, h' x, div_self'])
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℚ_[ℓ]
  ext i j
  by_contra hne
  have h0 : (M - M') i j ≠ 0 := sub_ne_zero.2 hne
  have := key (Pi.single j (c / (M - M') i j)) i
  rw [mulVec_single] at this
  simp only [Pi.smul_apply, col_apply, op_smul_eq_mul] at this
  rw [mul_div_cancel₀ _ h0] at this
  exact absurd hc (not_lt.2 this)

theorem induces_comp {R : Tate ℓ A} {S : Tate ℓ B} {T : Tate ℓ C} {φ : A.X ⟶ B.X} {ψ : B.X ⟶ C.X} {M : Matrix (Fin S.N) (Fin R.N) ℚ_[ℓ]}
    {M' : Matrix (Fin T.N) (Fin S.N) ℚ_[ℓ]} (h : R.Induces S φ M) (h' : S.Induces T ψ M') : R.Induces T (φ ≫ ψ) (M' * M) := fun x => by
  rw [← mulVec_mulVec, h', h, Category.assoc]

theorem induces_id (T : Tate ℓ A) : T.Induces T (𝟙 _) 1 := fun x => by rw [one_mulVec, Category.comp_id]

theorem induces_zero (S : Tate ℓ A) (T : Tate ℓ B) : S.Induces T 1 0 := fun x => by
  rw [zero_mulVec, ofAdd_zero, map_one, MonObj.comp_one]

theorem induces_add {S : Tate ℓ A} {T : Tate ℓ B} {φ ψ : A.X ⟶ B.X} {M M' : Matrix (Fin T.N) (Fin S.N) ℚ_[ℓ]}
    (h : S.Induces T φ M) (h' : S.Induces T ψ M') : S.Induces T (φ * ψ) (M + M') := fun x => by
  rw [add_mulVec, ofAdd_add, map_mul, h, h', MonObj.comp_mul]

theorem induces_pow (T : Tate ℓ A) (m : ℕ) : T.Induces T (𝟙 _ ^ m) (m • 1) := by
  induction m with
  | zero => rw [pow_zero, zero_smul]; exact induces_zero T T
  | succ m ih => rw [pow_succ, succ_nsmul]; exact induces_add ih (induces_id T)

theorem induces_sum {S : Tate ℓ A} {T : Tate ℓ B} {r : ℕ} (φ : Fin r → (A.X ⟶ B.X)) (M : Fin r → Matrix (Fin T.N) (Fin S.N) ℚ_[ℓ])
    (h : ∀ a, S.Induces T (φ a) (M a)) : S.Induces T (List.ofFn φ).prod (∑ a, M a) := by
  induction r with
  | zero => simpa using induces_zero S T
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact induces_add (h 0) (ih _ _ fun a => h a.succ)

theorem bar_comm {S : Tate ℓ A} {T : Tate ℓ B} {M : Matrix (Fin T.N) (Fin S.N) ℚ_[ℓ]} (h : ∀ σ, M * (S.ρ σ).val = (T.ρ σ).val * M) (σ : GaloisGroup K) :
    M.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * (S.bar σ).val = (T.bar σ).val * M.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := by
  change _ * (S.ρ σ).val.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) = (T.ρ σ).val.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) * _
  rw [← Matrix.map_mul, h, Matrix.map_mul]

end SimpleFactorConstituent
open SimpleFactorConstituent

theorem simple_factor (h₁ : ClassicalFacts) (h₂ : St_induced) (h₃ : St_lattice) : St_simple_factor := by
  intro K _ _ ℓ n _ A T t ht ⟨j, hj, hjt⟩
  obtain ⟨r, m, B, i, p, hm, hB, -, hsum⟩ := (h₁ K).poincare A
  have S : ∀ a, Tate ℓ (B a) := fun a => ((h₃ K (B a)).some.tate ℓ).1.some
  choose I hI using fun a => (h₂ K ℓ (B a) A (S a) T (i a) (hB a).2.1).1.exists
  choose P hP using fun a => (h₂ K ℓ A (B a) T (S a) (p a) (hB a).2.2.1).1.exists
  have hs : ∑ a, I a * P a = m • 1 :=
    induces_unique (induces_sum _ _ fun a => induces_comp (hP a) (hI a)) (hsum ▸ induces_pow T m)
  obtain ⟨x, hx⟩ := exists_ne ht.1 j hj
  have : ∃ a, (P a).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ j x ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 := congrArg (fun M => (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).mapMatrix M *ᵥ j x) hs
    simp only [map_sum, map_nsmul, map_one, RingHom.mapMatrix_apply, Matrix.map_mul, sum_mulVec, ← mulVec_mulVec, hc, mulVec_zero,
      Finset.sum_const_zero, smul_mulVec, one_mulVec] at h1
    rw [← Nat.cast_smul_eq_nsmul (PadicAlgCl ℓ)] at h1
    exact hx ((smul_eq_zero.1 h1.symm).resolve_left (Nat.cast_ne_zero.2 hm.ne'))
  obtain ⟨a, ha⟩ := this
  refine ⟨B a, S a, (hB a).1, embeds_of_ne ht (((P a).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).mulVecLin ∘ₗ j) (fun σ y => ?_) x ha⟩
  simp only [LinearMap.comp_apply, mulVecLin_apply]
  rw [hjt, mulVec_mulVec, mulVec_mulVec, bar_comm ((h₂ K ℓ A (B a) T (S a) (p a) (hB a).2.2.1).2.1 _ (hP a))]

namespace SimpleFactorConstituent
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

theorem lattice_matrix {A : AbelianVariety K} (Λ : HomologyLattice A) (S : Tate ℓ A) :
    ∃ (E : Matrix (Fin S.N) (Fin (2 * Λ.g)) ℚ_[ℓ]) (E' : Matrix (Fin (2 * Λ.g)) (Fin S.N) ℚ_[ℓ]), E * E' = 1 ∧ E' * E = 1 ∧
      ∀ φ, IsMonHom φ → S.Induces S φ (E * (Λ.r φ).map (Int.cast : ℤ → ℚ_[ℓ]) * E') := by
  obtain ⟨-, e, he⟩ := (Λ.tate ℓ).2 S
  refine ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_, fun φ hφ x => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    simpa using he φ hφ (e.symm x)

theorem exists_part (h₁ : St_centre_field) (h₂ : St_eigenspaces) (h₃ : St_lattice) (h₄ : St_induced) (P : Pair K ℂ) (S : Tate ℓ P.A) {n : ℕ} (t : Rep K ℓ n)
    (ht : Irreducible t) (hS : Embeds t S.bar) :
    ∃ (ψ : P.E →+* PadicAlgCl ℓ) (f : (Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin S.N → PadicAlgCl ℓ)) (x : Fin n → PadicAlgCl ℓ), f x ≠ 0 ∧
      (∀ σ y, f ((t σ).val *ᵥ y) = (S.bar σ).val *ᵥ f y) ∧
      ∀ (c : P.A.Centre) (M : Matrix (Fin S.N) (Fin S.N) ℚ_[ℓ]), S.Induces S c.1 M → ∀ y, M.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ f y = P.lam ψ c • f y := by
  obtain ⟨Λ⟩ := h₃ K P.A
  obtain ⟨hE, z, hz, hden, -⟩ := (h₁ K).1 P Λ
  obtain ⟨E₀, E₀', hEE, hEE', hind⟩ := lattice_matrix Λ S
  obtain ⟨-, π, hsum, hmul, hdec, hπ⟩ := h₂ P.E (PadicAlgCl ℓ) _ z
  obtain ⟨j, hj, hjt⟩ := hS
  set E := E₀.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) with hEdef
  set E' := E₀'.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) with hE'def
  have e1 : E * E' = 1 := by rw [hEdef, hE'def, ← Matrix.map_mul, hEE]; simp
  have e2 : E' * E = 1 := by rw [hEdef, hE'def, ← Matrix.map_mul, hEE']; simp
  have hc : ∀ (c : P.A.Centre) (M : Matrix (Fin S.N) (Fin S.N) ℚ_[ℓ]), S.Induces S c.1 M →
      M.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) = E * (z (P.toImageField c)).map (Rat.castHom (PadicAlgCl ℓ)) * E' := fun c M hM => by
    rw [induces_unique hM (hind c.1 c.2.1), Matrix.map_mul, Matrix.map_mul, hz]
    congr 2
  have hcomm : ∀ u ∈ Submodule.span (PadicAlgCl ℓ) (Set.range fun a => (z a).map (Rat.castHom (PadicAlgCl ℓ))), ∀ σ,
      E * u * E' * (S.bar σ).val = (S.bar σ).val * (E * u * E') := by
    intro u hu σ
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨m, c, hm, hmc⟩ := hden a
      have h1 := bar_comm ((h₄ K ℓ _ _ S S c.1 c.2.1).2.1 _ (hind c.1 c.2.1)) σ
      rw [hc c _ (hind c.1 c.2.1), ← hmc, map_nsmul] at h1
      have h2 : (m • z a).map (Rat.castHom (PadicAlgCl ℓ)) = (m : PadicAlgCl ℓ) • (z a).map (Rat.castHom (PadicAlgCl ℓ)) := by
        ext i k
        simp only [Matrix.map_apply, Matrix.smul_apply, map_nsmul, Nat.cast_smul_eq_nsmul]
      rw [h2] at h1
      simp only [Matrix.mul_smul, Matrix.smul_mul] at h1
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm.ne') h1
    | zero => simp
    | add u w _ _ hu hw => simp only [Matrix.mul_add, Matrix.add_mul, hu, hw]
    | smul c u _ hu => simp only [Matrix.mul_smul, Matrix.smul_mul, hu]
  obtain ⟨x, hx⟩ := exists_ne ht.1 j hj
  have : ∃ ψ, (E * π ψ * E') *ᵥ j x ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hx
    have : (∑ ψ, E * π ψ * E') *ᵥ j x = 0 := by rw [sum_mulVec]; exact Finset.sum_eq_zero fun ψ _ => hn ψ
    rwa [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_one, e1, one_mulVec] at this
  obtain ⟨ψ, hψ⟩ := this
  refine ⟨ψ, (E * π ψ * E').mulVecLin ∘ₗ j, x, hψ, fun σ y => ?_, fun c M hM y => ?_⟩
  · simp only [LinearMap.comp_apply, mulVecLin_apply]
    rw [hjt, mulVec_mulVec, mulVec_mulVec, hcomm _ (hπ ψ).1]
  · simp only [LinearMap.comp_apply, mulVecLin_apply]
    have hz' : (z (P.toImageField c)).map (Rat.castHom (PadicAlgCl ℓ)) * π ψ = ψ (P.toImageField c) • π ψ := by
      rw [hdec, Finset.sum_mul, Finset.sum_eq_single ψ]
      · rw [Matrix.smul_mul, hmul, ite_eq_left rfl]
      · intro φ _ hφ
        rw [Matrix.smul_mul, hmul, ite_eq_right hφ, smul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [mulVec_mulVec, hc c M hM, ← smul_mulVec]
    congr 1
    calc E * (z (P.toImageField c)).map (Rat.castHom (PadicAlgCl ℓ)) * E' * (E * π ψ * E')
        = E * ((z (P.toImageField c)).map (Rat.castHom (PadicAlgCl ℓ)) * ((E' * E) * π ψ)) * E' := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e2, Matrix.one_mul, hz', Matrix.mul_smul, Matrix.smul_mul]

theorem embeds_constituent (h : St_induced) {A : AbelianVariety K} (S : Tate ℓ A) {lam : A.Centre → PadicAlgCl ℓ} {n n₀ d : ℕ} {t : Rep K ℓ n} {t₀ : Rep K ℓ n₀}
    (ht : Irreducible t) (h₀ : Constituent A lam d t₀) (f : (Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin S.N → PadicAlgCl ℓ)) (x : Fin n → PadicAlgCl ℓ)
    (hx : f x ≠ 0) (hf : ∀ σ y, f ((t σ).val *ᵥ y) = (S.bar σ).val *ᵥ f y)
    (hc : ∀ (c : A.Centre) (M : Matrix (Fin S.N) (Fin S.N) ℚ_[ℓ]), S.Induces S c.1 M → ∀ y, M.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ f y = lam c • f y) :
    Embeds t t₀ := by
  obtain ⟨-, -, T, j, hj, hjt, hr⟩ := h₀
  have hid : IsMonHom (𝟙 A.X) := inferInstance
  obtain ⟨C, hC⟩ := (h K ℓ A A S T _ hid).1.exists
  obtain ⟨C', hC'⟩ := (h K ℓ A A T S _ hid).1.exists
  have e : C' * C = 1 := induces_unique (by simpa using induces_comp hC hC') (induces_id S)
  let f' := (C.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).mulVecLin ∘ₗ f
  have hf' : ∀ y, f' y = C.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ f y := fun _ => rfl
  have hmem : ∀ y, f' y ∈ LinearMap.range j := fun y => (hr _).2 fun c M hM => by
    obtain ⟨M', hM'⟩ := (h K ℓ A A S S _ c.2.1).1.exists
    have hM₁ : T.Induces T c.1 M := hM
    have : M * C = C * M' :=
      induces_unique (φ := c.1) (by simpa using induces_comp hC hM₁) (by simpa using induces_comp hM' hC)
    rw [hf', mulVec_mulVec, ← Matrix.map_mul, this, Matrix.map_mul, ← mulVec_mulVec, hc c M' hM', mulVec_smul]
  let g := (LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ f'.codRestrict _ hmem
  have hg : ∀ y, j (g y) = f' y := fun y =>
    congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply ⟨f' y, hmem y⟩)
  have hgt : ∀ σ y, g ((t σ).val *ᵥ y) = fun a => (t₀ σ).val *ᵥ g y a := fun σ y => hj (by
    rw [hjt, hg, hg, hf', hf', hf, mulVec_mulVec, mulVec_mulVec, bar_comm ((h K ℓ A A S T _ hid).2.1 _ hC)]
    rfl)
  have hgx : g x ≠ 0 := fun h0 => hx (by
    have h1 : C'.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ f' x = 0 := by rw [← hg, h0, map_zero, mulVec_zero]
    rwa [hf', mulVec_mulVec, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at h1)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hgx
  exact embeds_of_ne ht (LinearMap.proj a ∘ₗ g) (fun σ y => congrFun (hgt σ y) a) x ha

def twist (P : Pair K ℂ) (χ : P.E →+* ℂ) : Pair K ℂ where
  A := P.A
  simple := P.simple
  φ c := χ (P.toImageField c)
  map_one c h := by rw [show P.toImageField c = 1 from Subtype.ext (P.map_one c h), map_one]
  map_add a b c h := by rw [show P.toImageField c = P.toImageField a + P.toImageField b from Subtype.ext (P.map_add a b c h), map_add]
  map_mul a b c h := by rw [show P.toImageField c = P.toImageField a * P.toImageField b from Subtype.ext (P.map_mul a b c h), map_mul]

end SimpleFactorConstituent

theorem simple_part (h₁ : St_centre_field) (h₂ : St_index) (h₃ : St_constituent) (h₄ : St_eigenspaces) (h₅ : St_lattice) (h₆ : St_schur) (h₇ : St_induced)
    (h₈ : St_section) (h₉ : St_constituent_unique) : St_simple_part := by
  intro K _ _ ℓ n _ κ B S t hB ht hS
  obtain ⟨P, rfl⟩ := (h₁ K).2 B hB
  obtain ⟨ψ₀, f, x, hx, hf, hc⟩ := exists_part h₁ h₄ h₅ h₇ P S t ht hS
  obtain ⟨d, hd⟩ := (h₂ K P).2.1.exists
  obtain ⟨n₀, t₀, h₀, -⟩ := h₃ K ℓ P ψ₀ d hd
  have hs := h₆ (GaloisGroup K) (PadicAlgCl ℓ) n n₀ t t₀
  have he : Equivalent t₀ t := (hs.2.2 (hs.2.1 ht h₀.2.1 (embeds_constituent h₇ S ht h₀ f x hx hf hc))).2.1
  have hcon : Constituent P.A (P.lam ψ₀) d t := (h₉ K ℓ P.A _ n₀ n d t₀ t h₀).2.1 he
  obtain ⟨ψ, hψ⟩ := h₈ ℓ κ (twist P (κ.comp ψ₀)).E (h₂ K _).1
  refine ⟨twist P (κ.comp ψ₀), ψ, d, hψ, ?_⟩
  have : (twist P (κ.comp ψ₀)).lam ψ = P.lam ψ₀ := funext fun c => κ.injective (DFunLike.congr_fun hψ _)
  rw [this]
  exact hcon

end MainClauses.AbelianCuspForms
