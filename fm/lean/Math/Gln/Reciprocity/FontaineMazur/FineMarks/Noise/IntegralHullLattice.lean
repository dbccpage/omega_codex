import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.NoiseBoxTower

noncomputable section

open Function Real FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped NNReal

namespace FontaineMazurTheory.Fine.Member

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W)

theorem elementNoiseWeight_coarse_mul {h : Γ} (hh : h ∈ T.coarse) (g : Γ) : T.elementNoiseWeight (h * g) = T.elementNoiseWeight g := by
  classical
  refine if_congr (exists_congr fun i => ?_) rfl rfl
  rw [← QuotientGroup.eq, ← QuotientGroup.eq, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h).2 hh, one_mul]

theorem elementNoiseWeight_le_index (g : Γ) : (T.elementNoiseWeight g : ℝ) ≤ T.coarse.index := by
  unfold elementNoiseWeight; split_ifs <;> simp

theorem χ_inv_pow_mul (g : Γ) : T.χ g⁻¹ ^ T.w * T.χ g ^ T.w = 1 := by rw [← mul_pow, ← map_mul]; simp

structure Hull where
  L : AdicRep Γ B
  source : FibrePointBoxesNoise.Source W L
  coarse_eq : L.coarse = T.coarse
  rank_eq : L.rank = T.rank
  weight_eq : source.weight = T.elementNoiseWeight
  incl : T.M →ₗ[B.Adic] L.M
  vec_eq : source.vec = incl T.vec
  form_incl : ∀ f, source.form (incl f) = T.reader.form 1 f
  ρ_incl : ∀ g f, L.ρ g (incl f) = T.χ g ^ T.w • incl (T.ρ g f)
  depth : ℕ
  exists_incl : ∀ y, ∃ f, incl f = B.gen ^ depth • y

theorem nonempty_hull : Nonempty T.Hull := by
  obtain ⟨g, basis, span⟩ := T.exists_basis
  let incl : T.M →ₗ[B.Adic] Fin T.rank → B.Adic := .pi fun i => T.reader.form (g i)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ y, ∃ f, incl f = B.gen ^ c • y := by
    let A : Matrix _ _ B.Adic := .of fun i j => T.reader.form (g i) (T.basis j)
    have det : A.det ≠ 0 := fun h => by
      obtain ⟨v, ne, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
      exact ne (funext (Fintype.linearIndependent_iff.1 basis.independent v (T.basis.ext fun j => by
        simpa [Matrix.vecMul, dotProduct, A] using congrFun hv j)))
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible B.Adic
    obtain ⟨c, hc⟩ := IsDiscreteValuationRing.associated_pow_irreducible det hu
    obtain ⟨d, hd⟩ := hc.dvd.trans (pow_dvd_pow_of_dvd (b := B.gen)
      (Ideal.mem_span_singleton.1 (hu.maximalIdeal_eq ▸ B.not_isUnit_gen)) c)
    refine ⟨c, fun y => ⟨∑ j, A.cramer (d • y) j • T.basis j, ?_⟩⟩
    rw [hd, mul_smul, ← A.mulVec_cramer]
    generalize A.cramer (d • y) = x
    ext i
    simp [incl, Matrix.mulVec, dotProduct, A, mul_comm]
  have ext {l l' : (Fin T.rank → B.Adic) →ₗ[B.Adic] B.Adic} (h : ∀ f, l (incl f) = l' (incl f)) (y) : l y = l' y := by
    obtain ⟨f, hf⟩ := hc y
    simpa [hf, B.gen_ne_zero] using h f
  have ext' {l l' : Module.End B.Adic (Fin T.rank → B.Adic)} (h : ∀ f, l (incl f) = l' (incl f)) : l = l' :=
    LinearMap.ext fun y => funext fun i => ext (l := .proj i ∘ₗ l) (l' := .proj i ∘ₗ l') (fun f => congrFun (h f) i) y
  have value (x) : ∃ E : (Fin T.rank → B.Adic) →ₗ[B.Adic] B.Adic, ∀ f, E (incl f) = T.reader.form x f := by
    obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (span x)
    exact ⟨∑ i, μ i • .proj i, fun f => by simp [← hμ, incl]⟩
  choose E hE using value
  obtain ⟨ρ, ρ_apply⟩ : ∃ ρ : Γ → Module.End B.Adic (Fin T.rank → B.Adic),
      ∀ k y i, ρ k y i = T.χ k ^ T.w * E (k⁻¹ * g i) y :=
    ⟨fun k => T.χ k ^ T.w • .pi fun i => E (k⁻¹ * g i), fun _ _ _ => rfl⟩
  have hρ (k f) : ρ k (incl f) = T.χ k ^ T.w • incl (T.ρ k f) := funext fun i => by
    rw [ρ_apply, hE, ← T.form_apply]; rfl
  let L : AdicRep Γ B :=
    { M := Fin T.rank → B.Adic
      ρ := ⟨⟨ρ, ext' (by simp [hρ])⟩, fun a b => ext' fun f => by simp [hρ, smul_smul, mul_pow, mul_comm]⟩
      coarse := T.coarse
      coarse_fixes := fun k hk y => by
        have (i : Fin T.rank) : ∃ x, ρ k y i = y i + B.gen * x := by
          obtain ⟨μ, hμ⟩ := basis.near i _ (inv_mem hk)
          obtain ⟨x, hx⟩ := (T.χ_coarse k hk).trans (sub_one_dvd_pow_sub_one _ T.w)
          have := ext (l := E (k⁻¹ * g i)) (l' := .proj i + B.gen • ∑ j, μ j • .proj j)
            (fun f => by rw [hE, hμ]; simp [incl]) y
          exact ⟨x * y i + T.χ k ^ T.w * ∑ j, μ j * y j, by
            simp [ρ_apply, this]; linear_combination y i * hx⟩
        choose x hx using this
        exact ⟨x, funext hx⟩ }
  obtain ⟨l, one⟩ : ∃ l : (Fin T.rank → B.Adic) →ₗ[B.Adic] B.Adic, l (incl T.vec) = 1 := by
    obtain ⟨f, hf⟩ := T.reader.surjective 1 1
    refine ⟨∑ i, T.basis.repr f i • E (T.marked i)⁻¹, ?_⟩
    conv_rhs => rw [← hf, ← T.basis.sum_repr f]
    simp [hE, T.basis_apply, T.form_apply]
  obtain ⟨K, hK⟩ := exists_nat_ge (T.coarse.index ⊔ T.w ⊔ T.bound : ℝ)
  simp only [sup_le_iff] at hK
  refine ⟨⟨L, ⟨incl T.vec, l, one, T.elementNoiseWeight, fun _ => T.elementNoiseWeight_coarse_mul, K,
    fun g => (T.elementNoiseWeight_le_index g).trans hK.1.1, E 1, ⟨_, g, ?_⟩, fun {p φ} frob => ?_⟩,
    rfl, Module.finrank_fin_fun _, rfl, incl, rfl, hE 1, hρ, c, hc⟩⟩
  · have (y : Fin T.rank → B.Adic) (i : Fin T.rank) : E 1 (ρ (g i)⁻¹ y) = T.χ (g i)⁻¹ ^ T.w * y i :=
      ext (l := E 1 ∘ₗ ρ (g i)⁻¹) (l' := T.χ (g i)⁻¹ ^ T.w • .proj i)
        (fun f => by rw [LinearMap.comp_apply, hρ, map_smul, hE, T.form_apply]; simp [incl]) y
    change Bijective fun y i => E 1 (ρ (g i)⁻¹ y)
    simp only [this]
    exact Bijective.piMap fun i => (((Group.isUnit (g i)⁻¹).map T.χ).pow T.w).unit.mulLeft_bijective
  · obtain ⟨a, value, size⟩ := T.pure_inv frob
    have one : (1 : ℝ) ≤ p := mod_cast (W.prime_of_isFrob frob).pos
    refine ⟨a, ?_, size.trans ?_⟩
    · change _ = E 1 (ρ φ (incl T.vec))
      simp [hρ, hE, value, T.form_apply, T.χ_frob frob]
    · exact mul_le_mul hK.2 ((pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_iff.2 ⟨p.cast_nonneg, by nlinarith⟩) _).trans
        (pow_le_pow_right₀ one (mod_cast hK.1.2))) (by positivity) (by positivity)

def hull : T.Hull := T.nonempty_hull.some

variable {T}

theorem Hull.level_le (H : T.Hull) {S : W.Stage} {X : ℝ} (sees : T.Sees S X) {n : ℕ}
    (le : (H.depth + n : ℕ) ≤ X) : S.level ≤ H.L.kernel n := fun k hk => by
  refine ⟨H.coarse_eq ▸ sees.coarse hk, Equiv.ext fun y => ?_⟩
  induction y using Base.Level.ind with | mk y => ?_
  obtain ⟨f, hf⟩ := H.exists_incl y
  obtain ⟨x, hx⟩ := (sees.χ _ le k hk).trans (sub_one_dvd_pow_sub_one _ T.w)
  have fix := Equiv.ext_iff.1 (T.act_eq_one (sees.kernel _ le hk)) (Submodule.Quotient.mk f)
  rw [AdicRep.act_apply, AdicRep.rep_mk, Equiv.Perm.one_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    B.mk_eq_zero] at fix ⊢
  obtain ⟨f', hf'⟩ := fix
  refine ⟨x • H.incl (T.ρ k f) + H.incl f', smul_right_injective _ (pow_ne_zero H.depth B.gen_ne_zero) ?_⟩
  dsimp only
  rw [smul_sub, ← map_smul (H.L.ρ k), ← hf, H.ρ_incl, smul_smul, ← pow_add, smul_add, smul_smul, ← hx,
    ← map_smul H.incl _ f', hf', map_sub, sub_smul, one_smul, sub_add_sub_cancel]

end FontaineMazurTheory.Fine.Member
