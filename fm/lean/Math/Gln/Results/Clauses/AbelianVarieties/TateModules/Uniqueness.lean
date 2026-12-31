import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Matrix Polynomial

namespace ConstituentUniqueness

section tate
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

omit [NumberField K] in
theorem induces_id {A : AbelianVariety K} (T : Tate ℓ A) : T.Induces T (𝟙 A.X) 1 := fun x => by
  rw [Matrix.one_mulVec, Category.comp_id]

omit [NumberField K] in
theorem induces_comp {A B C : AbelianVariety K} {R : Tate ℓ A} {S : Tate ℓ B} {T : Tate ℓ C} {φ : A.X ⟶ B.X} {ψ : B.X ⟶ C.X}
    {M : Matrix (Fin S.N) (Fin R.N) ℚ_[ℓ]} {N : Matrix (Fin T.N) (Fin S.N) ℚ_[ℓ]} (hM : R.Induces S φ M) (hN : S.Induces T ψ N) :
    R.Induces T (φ ≫ ψ) (N * M) := fun x => by
  rw [← Matrix.mulVec_mulVec, hN, hM, Category.assoc]

def InPart {A : AbelianVariety K} (T : Tate ℓ A) (lam : A.Centre → PadicAlgCl ℓ) (y : Fin T.N → PadicAlgCl ℓ) : Prop :=
  ∀ (e : A.Centre) (M : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]), T.Induces T e.1 M → M.map (algebraMap _ _) *ᵥ y = lam e • y

omit [NumberField K] in
theorem InPart.move {A : AbelianVariety K} {S T : Tate ℓ A} {lam : A.Centre → PadicAlgCl ℓ} {U : Matrix (Fin T.N) (Fin S.N) ℚ_[ℓ]}
    {V : Matrix (Fin S.N) (Fin T.N) ℚ_[ℓ]} (hU : S.Induces T (𝟙 A.X) U) (hV : T.Induces S (𝟙 A.X) V) (hUV : U * V = 1)
    {y : Fin S.N → PadicAlgCl ℓ} (hy : InPart S lam y) : InPart T lam (U.map (algebraMap _ _) *ᵥ y) := fun e M hM => by
  have h := induces_comp (induces_comp hU hM) hV
  rw [Category.comp_id, Category.id_comp] at h
  have h₁ := congrArg (fun z => U.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ z) (hy e _ h)
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h₁
  rw [← Matrix.map_mul, ← Matrix.mul_assoc, hUV, Matrix.one_mul, Matrix.map_mul] at h₁
  rw [Matrix.mulVec_mulVec, h₁]

structure Fills {A : AbelianVariety K} (T : Tate ℓ A) (lam : A.Centre → PadicAlgCl ℓ) (d : ℕ) {n : ℕ} (t : Rep K ℓ n)
    (j : (Fin d → Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin T.N → PadicAlgCl ℓ)) : Prop where
  inj : Function.Injective j
  gal : ∀ σ x, j (fun a => (t σ).val *ᵥ x a) = (T.ρ σ).val.map (algebraMap _ _) *ᵥ j x
  range : ∀ y, y ∈ Set.range j ↔ InPart T lam y

theorem constituent_iff {A : AbelianVariety K} (lam : A.Centre → PadicAlgCl ℓ) (d : ℕ) {n : ℕ} (t : Rep K ℓ n) :
    Constituent A lam d t ↔ 0 < d ∧ Irreducible t ∧ ∃ (T : Tate ℓ A) (j : _), Fills T lam d t j :=
  ⟨fun ⟨a, b, T, j, c, e, f⟩ => ⟨a, b, T, j, c, e, f⟩, fun ⟨a, b, T, j, c⟩ => ⟨a, b, T, j, c.inj, c.gal, c.range⟩⟩

theorem Fills.move (h : St_induced) {A : AbelianVariety K} {S : Tate ℓ A} {lam : A.Centre → PadicAlgCl ℓ} {d n : ℕ} {t : Rep K ℓ n}
    {j : (Fin d → Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin S.N → PadicAlgCl ℓ)} (hj : Fills S lam d t j) (T : Tate ℓ A) :
    ∃ j', Fills T lam d t j' := by
  obtain ⟨⟨U, hU, -⟩, hgal, -⟩ := h K ℓ A A S T (𝟙 A.X) inferInstance
  obtain ⟨⟨V, hV, -⟩, -⟩ := h K ℓ A A T S (𝟙 A.X) inferInstance
  have hVU : V * U = 1 := by
    have h₁ := induces_comp hU hV
    rw [Category.comp_id] at h₁
    exact (h K ℓ A A S S (𝟙 A.X) inferInstance).1.unique h₁ (induces_id S)
  have hUV : U * V = 1 := by
    have h₁ := induces_comp hV hU
    rw [Category.comp_id] at h₁
    exact (h K ℓ A A T T (𝟙 A.X) inferInstance).1.unique h₁ (induces_id T)
  have hl : ∀ y, V.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ (U.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hVU, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have hr : ∀ y, U.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ (V.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hUV, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  refine ⟨(Matrix.mulVecLin (U.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)))).comp j, fun x y hxy => hj.inj ?_, fun σ x => ?_, fun y => ⟨?_, fun hy => ?_⟩⟩
  · rw [← hl (j x), ← hl (j y)]
    exact congrArg _ hxy
  · simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [hj.gal, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hgal U hU σ]
  · rintro ⟨x, rfl⟩
    exact ((hj.range _).1 ⟨x, rfl⟩).move hU hV hUV
  · obtain ⟨x, hx⟩ := (hj.range _).2 (hy.move hV hU hVU)
    exact ⟨x, by simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]; rw [hx, hr]⟩
end tate

section algebra
variable {G k : Type} [Field k] {n n' d d' : ℕ}

theorem pi_single_mulVec (M : Matrix (Fin n) (Fin n) k) (a : Fin d) (x : Fin n → k) :
    (Pi.single a (M *ᵥ x) : Fin d → Fin n → k) = fun b => M *ᵥ (Pi.single a x : Fin d → Fin n → k) b := by
  funext b
  by_cases h : b = a
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Matrix.mulVec_zero]

theorem embeds_of_copies {t : G → GL (Fin n) k} {t' : G → GL (Fin n') k} (ht : Irreducible t) (hd : 0 < d)
    (e : (Fin d → Fin n → k) →ₗ[k] (Fin d' → Fin n' → k)) (he : Function.Injective e)
    (hg : ∀ g x, e (fun a => (t g).val *ᵥ x a) = fun a => (t' g).val *ᵥ e x a) : Embeds t t' := by
  let f : Fin d' → (Fin n → k) →ₗ[k] (Fin n' → k) := fun b =>
    (LinearMap.proj b).comp (e.comp (LinearMap.single k (fun _ : Fin d => Fin n → k) ⟨0, hd⟩))
  have hf : ∀ b x, f b x = e (Pi.single ⟨0, hd⟩ x) b := fun _ _ => rfl
  have hfg : ∀ b g x, f b ((t g).val *ᵥ x) = (t' g).val *ᵥ f b x := fun b g x => by
    rw [hf, hf, pi_single_mulVec, hg]
  by_contra hne
  have hzero : ∀ b x, f b x = 0 := fun b x => by
    have hs : Stable t (LinearMap.ker (f b)) := fun g y hy => by
      rw [LinearMap.mem_ker] at hy ⊢
      rw [hfg, hy, Matrix.mulVec_zero]
    rcases ht.2 _ hs with h | h
    · exact absurd ⟨f b, LinearMap.ker_eq_bot.1 h, hfg b⟩ hne
    · exact LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
  have h₁ : e (Pi.single ⟨0, hd⟩ 1) = e 0 := by
    rw [map_zero]
    exact funext fun b => hzero b 1
  have h₂ := congrFun (congrFun (he h₁) ⟨0, hd⟩) ⟨0, ht.1⟩
  simp at h₂
end algebra

theorem eq_of_polynomial {K : Type} [Field K] [NumberField K] {α β : System K} {v : Place K} (h : polynomial α 1 v = polynomial β 1 v) : α v = β v := by
  have hq : ((√(v.asIdeal.absNorm : ℝ) : ℝ) : ℂ) ^ 1 ≠ 0 := by
    have : v.asIdeal.absNorm ≠ 0 := fun h₀ => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h₀)
    have : (0 : ℝ) < v.asIdeal.absNorm := by exact_mod_cast Nat.pos_of_ne_zero this
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 this).ne')
  have hr : ∀ δ : System K, (polynomial δ 1 v).roots = (δ v).map fun z => ((√(v.asIdeal.absNorm : ℝ) : ℝ) : ℂ) ^ 1 * z := fun δ => by
    rw [← roots_multiset_prod_X_sub_C ((δ v).map _), Multiset.map_map]
    rfl
  have := congrArg roots h
  rw [hr, hr] at this
  exact Multiset.map_injective (mul_right_injective₀ hq) this

end ConstituentUniqueness

open ConstituentUniqueness

theorem constituent_unique (h₁ : St_induced) (h₂ : St_schur) : St_constituent_unique := by
  intro K _ _ ℓ _ A lam n n' d t t' hc
  obtain ⟨hd, ht, T, j, hj⟩ := (constituent_iff lam d t).1 hc
  refine ⟨fun d' hc' => ?_, fun he => ?_, fun S => ?_⟩
  · obtain ⟨hd', ht', T', j₀, hj₀⟩ := (constituent_iff lam d' t').1 hc'
    obtain ⟨j', hj'⟩ := hj₀.move h₁ T
    have hr : LinearMap.range j = LinearMap.range j' := Submodule.ext fun y => (hj.range y).trans (hj'.range y).symm
    let e := (LinearEquiv.ofInjective j hj.inj).trans ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective j' hj'.inj).symm)
    have hje : ∀ x, j' (e x) = j x := fun x =>
      congrArg Subtype.val ((LinearEquiv.ofInjective j' hj'.inj).apply_symm_apply (LinearEquiv.ofEq _ _ hr (LinearEquiv.ofInjective j hj.inj x)))
    have hE : Equivalent t t' := (h₂ _ _ n n' t t').2.1 ht ht' <| embeds_of_copies ht hd e.toLinearMap e.injective fun g x => hj'.inj <| by
      rw [hj'.gal]
      change j' (e _) = _ *ᵥ j' (e x)
      rw [hje, hje, hj.gal]
    refine ⟨?_, hE⟩
    have hn : n = n' := ((h₂ _ _ n n' t t').2.2 hE).1
    have hdim := e.finrank_eq
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one] at hdim
    rw [← hn] at hdim
    exact (Nat.eq_of_mul_eq_mul_right ht.1 hdim).symm
  · obtain ⟨-, ⟨i, hi⟩, hirr, -⟩ := (h₂ _ _ n n' t t').2.2 he
    let e : (Fin d → Fin n' → PadicAlgCl ℓ) ≃ₗ[PadicAlgCl ℓ] (Fin d → Fin n → PadicAlgCl ℓ) := LinearEquiv.piCongrRight fun _ => i
    refine (constituent_iff lam d t').2 ⟨hd, hirr ht, T, j.comp e.toLinearMap, hj.inj.comp e.injective, fun σ x => ?_, fun y => ?_⟩
    · change j (e _) = _ *ᵥ j (e x)
      rw [← hj.gal]
      exact congrArg j (funext fun a => hi σ (x a))
    · rw [← hj.range]
      exact ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨x, hx⟩ => ⟨e.symm x, (congrArg j (e.apply_symm_apply x)).trans hx⟩⟩
  · obtain ⟨j', hj'⟩ := hj.move h₁ S
    refine ⟨j'.comp (LinearMap.single _ (fun _ : Fin d => Fin n → PadicAlgCl ℓ) ⟨0, hd⟩), hj'.inj.comp (Pi.single_injective (M := fun _ : Fin d => Fin n → PadicAlgCl ℓ) _), fun g x => ?_⟩
    change j' (Pi.single _ _) = _ *ᵥ j' (Pi.single _ x)
    rw [pi_single_mulVec, hj'.gal]
    rfl

theorem system_unique (h₁ : St_constituent_unique) (h₂ : St_schur) (h₃ : St_index) (h₄ : St_section) (h₅ : IntegralRep.St_frobenius)
    (h₆ : IntegralRep.St_embedding) : St_system_unique := by
  intro K _ _ P α β ⟨Q, hQ, hα⟩
  refine ⟨fun ⟨Q', hQ', hβ⟩ => ?_, fun h => ⟨Q, ?_, hα⟩⟩
  · obtain ⟨κ⟩ := (h₆ 2).1
    obtain ⟨ψ, -⟩ := h₄ 2 κ P.E (h₃ K P).1
    obtain ⟨n, d, t, hc, ht⟩ := hα 2 ψ
    obtain ⟨n', d', t', hc', ht'⟩ := hβ 2 ψ
    have hE := ((h₁ K 2 P.A _ n n' d t t' hc).1 d' hc').2
    filter_upwards [hQ, hQ', ht, ht'] with v a a' b b'
    obtain ⟨⟨𝔓, h𝔓⟩, hσ, -⟩ := h₅ K v
    obtain ⟨σ, hσ⟩ := hσ 𝔓 h𝔓
    have hp : (Q v).map ψ = (Q' v).map ψ := by
      rw [← (b 𝔓 h𝔓.1 h𝔓.2 σ).2 hσ, ← (b' 𝔓 h𝔓.1 h𝔓.2 σ).2 hσ]
      exact (((h₂ _ _ n n' t t').2.2 hE).2.2.2 σ).1
    refine eq_of_polynomial ?_
    rw [← a, ← a', Polynomial.map_injective ψ ψ.injective hp]
  · filter_upwards [hQ, h] with v a b
    rw [a, polynomial, polynomial, b]

end MainClauses.AbelianCuspForms
