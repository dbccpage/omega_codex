import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.CentreOnTateModule

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory MonObj Matrix NumberField MainClauses.AbelianCuspForms MainClauses.AbelianCuspForms.SimpleFactorConstituent SimpleFactorLinearAlgebra
open EndomorphismAlgebraCentre (R)

theorem stPair (hA : StPairAlg) (hT : StLieTr) (hD : StLieDim) : StPair := by
  intro hF K _ _ τ B T κ F _ l z Λ' b n d t r v hl hb hd ht inj rg eqv hz
  obtain ⟨Λ⟩ := lat K B
  obtain ⟨U, U', h₁, h₂, ind⟩ := coords Λ T
  obtain ⟨tr, t₁, t₂, t₃⟩ := hT K B
  obtain ⟨ν, hν⟩ := extend Λ (fun φ => τ (tr φ)) fun φ φ' h h' => by rw [t₂ φ φ' h h', map_add]
  have memD (x) : x ∈ Λ.D ↔ ∃ (m : ℕ) (φ : B.X ⟶ B.X), 0 < m ∧ IsMonHom φ ∧ m • x = R Λ φ := HomologyLatticeEndomorphisms.mem_D_iff Λ x
  have back (u : SquareMatrix₁₄ T.N ℚ_[2]) : U * (U' * u * U) * U' = u := by
    calc U * (U' * u * U) * U' = (U * U') * u * (U * U') := by simp only [Matrix.mul_assoc]
      _ = u := by rw [h₁, Matrix.one_mul, Matrix.mul_one]
  have forth {φ} (hφ : IsMonHom φ) {m : ℕ} {u : SquareMatrix₁₄ T.N ℚ_[2]} (h : T.Induces T φ (m • u)) : m • (U' * u * U) = rat ℚ_[2] (R Λ φ) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, induces_unique h (ind φ hφ)]
    calc U' * (U * rat ℚ_[2] (R Λ φ) * U') * U = (U' * U) * rat ℚ_[2] (R Λ φ) * (U' * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₂, Matrix.one_mul, Matrix.mul_one]
  have indD (x : SquareMatrix₁₄ (2 * Λ.g) ℚ) (hx : x ∈ Λ.D) : ∃ (m : ℕ) (φ : B.X ⟶ B.X), 0 < m ∧ IsMonHom φ ∧ T.Induces T φ (m • (U * rat ℚ_[2] x * U')) := by
    obtain ⟨m, φ, hm, hφ, h⟩ := (memD x).1 hx
    exact ⟨m, φ, hm, hφ, by rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← rat_nsmul, h]; exact ind φ hφ⟩
  have barc (x : SquareMatrix₁₄ (2 * Λ.g) ℚ) : bar (U * rat ℚ_[2] x * U') = bar U * rat (PadicAlgCl 2) x * bar U' := by rw [bar_mul, bar_mul, bar_rat]
  have hz' (a) : ∃ x ∈ Λ.D, rat ℚ_[2] x = U' * z a * U ∧ ν x = ∑ φ : F →+* ℂ, (d * r φ : ℕ) * φ a := by
    have ha : a ∈ Submodule.span ℚ (Set.range b) := hb ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨k, φ, hk, hφ, h, h'⟩ := hz i
      obtain ⟨x, hx⟩ := rat_of_nsmul hk (forth hφ h)
      have e : k • x = R Λ φ := rat_inj (k := ℚ_[2]) (by rw [rat_nsmul, hx, forth hφ h])
      refine ⟨x, (memD x).2 ⟨k, φ, hk, hφ, e⟩, hx, cancel hk ?_⟩
      rw [← map_nsmul, e, hν φ hφ, nsmul_eq_mul, (t₁ φ hφ _ _ _).1 h']
    | zero => exact ⟨0, zero_mem _, by simp, by simp⟩
    | add a a' _ _ h h' =>
      obtain ⟨x, hx, e, f⟩ := h
      obtain ⟨x', hx', e', f'⟩ := h'
      exact ⟨x + x', add_mem hx hx', by rw [rat_add, e, e', map_add, Matrix.mul_add, Matrix.add_mul],
        by simp only [map_add, f, f', mul_add, Finset.sum_add_distrib]⟩
    | smul q a _ h =>
      obtain ⟨x, hx, e, f⟩ := h
      exact ⟨q • x, Λ.D.smul_mem hx q, by rw [rat_smul, e, map_rat_smul, Matrix.mul_smul, Matrix.smul_mul],
        by simp only [map_rat_smul, f, mul_smul_comm, Finset.smul_sum]⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : F →ₐ[ℚ] SquareMatrix₁₄ (2 * Λ.g) ℚ, ∀ a, rat ℚ_[2] (z₀ a) = U' * z a * U :=
    descend_one ((corner U' U h₁).comp z.toNonUnitalRingHom)
      (by change U' * z 1 * U = 1; rw [map_one, Matrix.mul_one, h₂]) fun a => (hz' a).imp fun _ h => h.2.1
  have hz₁ (a) : z₀ a ∈ Λ.D ∧ ν (z₀ a) = ∑ φ : F →+* ℂ, (d * r φ : ℕ) * φ a := by
    obtain ⟨x, hx, e, f⟩ := hz' a
    rw [rat_inj ((hz₀ a).trans e.symm)]
    exact ⟨hx, f⟩
  have hz₂ (a) : z a = U * rat ℚ_[2] (z₀ a) * U' := by rw [hz₀, back]
  have b₁ : bar U * bar U' = 1 := by rw [← bar_mul, h₁, bar_one]
  have b₂ : bar U' * bar U = 1 := by rw [← bar_mul, h₂, bar_one]
  obtain ⟨A₀, B₀, u₁, u₂, u₃, u₄, u₅⟩ := units z₀ _ _ b₁ b₂ _ (fun _ => rfl) l (fun σ => bar (T.ρ σ).val) (fun σ => (t σ).val) v inj
    (by simpa only [hz₂, barc] using rg) eqv fun a σ => by
      obtain ⟨m, φ, hm, hφ, h⟩ := indD _ (hz₁ a).1
      rw [← barc]
      exact gal_comm hφ hm h σ
  obtain ⟨B', S, m, i, p, hB', hS, hm, hi, hp, hip⟩ := factor B T t ht ⟨(A₀ ⟨0, hd⟩).mulVecLin, fun x y h => by
    simpa [u₁] using congrArg (B₀ ⟨0, hd⟩ *ᵥ ·) h, fun σ x => by
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec]
      exact congrArg (· *ᵥ x) (u₂ _ σ).symm⟩
  obtain ⟨Q, l', d', rfl, _, hl', hc⟩ := SimpleFactorLinearAlgebra.simple_part hF κ B' S t hB' ht hS
  obtain ⟨N', z', V, V', Z, k₁, k₂, hZ, Z1, den, hv⟩ := centre Q S
  obtain ⟨v', inj', rg', eqv'⟩ := hv l' n d' t hc
  obtain ⟨A₁, B₁, w₁, w₂, w₃, w₄, w₅⟩ := units z' (bar V) (bar V') (by rw [← bar_mul, k₁, bar_one]) (by rw [← bar_mul, k₂, bar_one])
    (fun a => bar (Z a)) (fun a => by rw [hZ, bar_mul, bar_mul, bar_rat]) l' (fun σ => bar (S.ρ σ).val) (fun σ => (t σ).val) v' inj'
    rg' eqv' fun a σ => by
      obtain ⟨m, e, hm, -, h⟩ := den a
      exact gal_comm e.2.1 hm h σ
  obtain ⟨⟨I, hI, -⟩, gI, -⟩ := induced K 2 _ _ S T i hi
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin S.N) (Fin T.N) ℚ_[2], T.Induces S p (m • P) := by
    obtain ⟨P, hP⟩ := (induced K 2 _ _ T S p hp).1.exists
    exact ⟨(m : ℚ)⁻¹ • P, by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]⟩
  have PI : P * I = 1 := cancel hm (by
    rw [← Matrix.smul_mul]
    exact induces_unique (induces_comp hI hP) (hip ▸ induces_pow S m))
  have gI' (σ) : bar I * bar (S.ρ σ).val = bar (T.ρ σ).val * bar I := by rw [← bar_mul, gI I hI, bar_mul]
  have gP (σ) : bar P * bar (T.ρ σ).val = bar (S.ρ σ).val * bar P := by
    have := (induced K 2 _ _ T S p hp).2.1 _ hP σ
    rw [Matrix.smul_mul, Matrix.mul_smul] at this
    rw [← bar_mul, cancel hm this, bar_mul]
  have bPI : bar P * bar I = 1 := by rw [← bar_mul, PI, bar_one]
  have den' (a) : ∃ (k : ℕ) (e : Q.A.Centre), 0 < k ∧ k • a = Q.toImageField e ∧ IsMonHom (p ≫ e.1 ≫ i) ∧
      (k * m) • (U' * (I * Z a * P) * U) = rat ℚ_[2] (R Λ (p ≫ e.1 ≫ i)) := by
    obtain ⟨k, e, hk, h, h'⟩ := den a
    have hom := HomologyLatticeEndomorphisms.hom_comp hp (HomologyLatticeEndomorphisms.hom_comp e.2.1 hi)
    refine ⟨k, e, hk, h, hom, forth hom ?_⟩
    have := induces_comp hP (induces_comp h' hI)
    rwa [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm m] at this
  obtain ⟨w, hw⟩ : ∃ w : Q.E →ₙ+* SquareMatrix₁₄ (2 * Λ.g) ℚ, ∀ a, rat ℚ_[2] (w a) = U' * (I * Z a * P) * U :=
    descend ((corner U' U h₁).comp ((corner I P PI).comp Z)) fun a => by
      obtain ⟨k, e, hk, -, -, h⟩ := den' a
      exact rat_of_nsmul (Nat.mul_pos hk hm) h
  have hw₁ (a) : ∃ (k : ℕ) (e : Q.A.Centre), 0 < k ∧ k • a = Q.toImageField e ∧ IsMonHom (p ≫ e.1 ≫ i) ∧ (k * m) • w a = R Λ (p ≫ e.1 ≫ i) := by
    obtain ⟨k, e, hk, h, hom, h'⟩ := den' a
    exact ⟨k, e, hk, h, hom, rat_inj (k := ℚ_[2]) (by rw [rat_nsmul, hw, h'])⟩
  have hw₂ (a) : bar U * rat (PadicAlgCl 2) (w a) * bar U' = bar I * bar (Z a) * bar P := by rw [← barc, hw, back, bar_mul, bar_mul]
  obtain ⟨mult, m₁, m₂⟩ := hD K Q τ
  obtain ⟨tr', s₁, s₂, -⟩ := hT K Q.A
  refine (alg hA F Q.E Λ.D ν z₀ w r mult κ l l' hl hl' _ _ b₁ b₂ (Sum.elim A₀ fun a => bar I * A₁ a)
    (Sum.elim B₀ fun a => B₁ a * bar P) ht.1 hd hc.1 (fun x hx y hy => ?_) (fun a => (hz₁ a).1) (fun a => ?_) (fun a y hy => ?_)
    (fun a => (hz₁ a).2) (fun a => ?_) u₁ (fun a b => ?_) (fun a b => ?_) u₄ (fun a x => ?_) u₅ ?_).elim
    fun le hle => ⟨Q, le, l', d', hl', hc, fun s => (m₁ _ _).2 (hle s).symm⟩
  · obtain ⟨k, φ, hk, hφ, h⟩ := (memD x).1 hx
    obtain ⟨k', φ', hk', hφ', h'⟩ := (memD y).1 hy
    refine cancel (Nat.mul_pos hk hk') ?_
    rw [← map_nsmul, ← smul_mul_smul_comm, mul_comm k, ← map_nsmul, ← smul_mul_smul_comm, h, h', ← EndomorphismAlgebraCentre.R_comp Λ hφ hφ',
      ← EndomorphismAlgebraCentre.R_comp Λ hφ' hφ, hν _ (HomologyLatticeEndomorphisms.hom_comp hφ hφ'), hν _ (HomologyLatticeEndomorphisms.hom_comp hφ' hφ)]
    exact congrArg τ ((t₁ _ (HomologyLatticeEndomorphisms.hom_comp hφ hφ') _ _ _).1 (t₃ B φ' φ hφ' hφ))
  · obtain ⟨k, e, hk, -, hom, h⟩ := hw₁ a
    exact (memD _).2 ⟨_, _, Nat.mul_pos hk hm, hom, h⟩
  · obtain ⟨k, φ, hk, hφ, h⟩ := indD y hy
    obtain ⟨k', e, hk', -, h'⟩ := den a
    have h₃ := induces_comp hI (induces_comp h hP)
    have := induces_unique (induces_comp h₃ h')
      (e.2.2 _ (HomologyLatticeEndomorphisms.hom_comp hi (HomologyLatticeEndomorphisms.hom_comp hφ hp)) ▸ induces_comp h' h₃)
    have c : Z a * (P * (U * rat ℚ_[2] y * U') * I) = P * (U * rat ℚ_[2] y * U') * I * Z a := by
      refine cancel (Nat.mul_pos hk (Nat.mul_pos hm hk')) ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at this
      convert this using 2 <;> ring
    refine rat_inj (k := ℚ_[2]) ?_
    simp only [rat_mul, hw, Z1, Matrix.mul_one]
    simpa only [Matrix.mul_assoc] using congrArg (fun u => U' * (I * u * P) * U) c
  · obtain ⟨k, e, hk, h, hom, h'⟩ := hw₁ a
    have pw (j : ℕ) : tr' (e.1 ^ j) = j • tr' e.1 := by
      induction j with
      | zero =>
        have := s₂ 1 1 HomologyLatticeEndomorphisms.hom_one HomologyLatticeEndomorphisms.hom_one
        rw [_root_.mul_one] at this
        rw [pow_zero, zero_smul, left_eq_add.1 this]
      | succ j ih => rw [pow_succ, s₂ _ _ (HomologyLatticeEndomorphisms.hom_pow e.2.1 j) e.2.1, ih, succ_nsmul]
    have := t₃ Q.A p (e.1 ≫ i) hp (HomologyLatticeEndomorphisms.hom_comp e.2.1 hi)
    rw [Category.assoc, hip, MonObj.comp_pow, Category.comp_id, s₁ _ (HomologyLatticeEndomorphisms.hom_pow e.2.1 m), RingHom.id_apply, pw] at this
    refine cancel (Nat.mul_pos hk hm) ?_
    rw [← map_nsmul, h', hν _ hom, this, map_nsmul, ← (s₁ _ e.2.1 _ _ _).1 (m₂ e), ← h, mul_comm k, mul_smul]
    simp only [map_nsmul, mul_smul_comm, ← Finset.smul_sum]
  · change B₁ a * bar P * (bar I * A₁ b) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (bar P), bPI, Matrix.one_mul, w₁]
  · have x₁ (a σ) : bar (T.ρ σ).val * Sum.elim A₀ (fun a => bar I * A₁ a) a = Sum.elim A₀ (fun a => bar I * A₁ a) a * (t σ).val := by
      rcases a with a | a
      · exact u₂ a σ
      · change _ * (bar I * A₁ a) = bar I * A₁ a * _
        rw [← Matrix.mul_assoc, ← gI', Matrix.mul_assoc, w₂, Matrix.mul_assoc]
    have x₂ (a σ) : Sum.elim B₀ (fun a => B₁ a * bar P) a * bar (T.ρ σ).val = (t σ).val * Sum.elim B₀ (fun a => B₁ a * bar P) a := by
      rcases a with a | a
      · exact u₃ a σ
      · change B₁ a * bar P * _ = _ * (B₁ a * bar P)
        rw [Matrix.mul_assoc, gP, ← Matrix.mul_assoc, w₃, Matrix.mul_assoc]
    refine Submodule.span_mono ?_ ((fal hF K 2 B T).2 _ fun σ => ?_)
    · rintro _ ⟨φ, M, hφ, hM, rfl⟩
      exact ⟨_, EndomorphismAlgebraCentre.R_mem Λ hφ, by rw [induces_unique hM (ind φ hφ)]; exact barc _⟩
    · change _ * bar (T.ρ σ).val = bar (T.ρ σ).val * _
      rw [Matrix.mul_assoc, x₂, ← Matrix.mul_assoc, ← x₁, Matrix.mul_assoc]
  · change _ * (bar I * A₁ a) = _ • (bar I * A₁ a)
    rw [hw₂, Matrix.mul_assoc, ← Matrix.mul_assoc (bar P), bPI, Matrix.one_mul, Matrix.mul_assoc, w₄, Matrix.mul_smul]
  · have : ∑ a, bar I * A₁ a * (B₁ a * bar P) = bar I * (∑ a, A₁ a * B₁ a) * bar P := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    change ∑ a, bar I * A₁ a * (B₁ a * bar P) ∈ _
    rw [this]
    generalize ∑ a, A₁ a * B₁ a = u at w₅
    induction w₅ using Submodule.span_induction with
    | mem u hu => obtain ⟨a, rfl⟩ := hu; exact Submodule.subset_span ⟨a, hw₂ a⟩
    | zero => simp
    | add u u' _ _ hu hu' => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hu hu'
    | smul c u _ hu => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hu

end AbelianMotives.ClassicalResults₂.HalfTwist₂
