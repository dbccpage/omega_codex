import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Filter Matrix Polynomial
open scoped Classical

namespace MShimura
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N]

omit [NumberField K] in
theorem le_one_of_isIntegral (𝔓 : Place N) (φ : K →+* N) {x : K} (hx : IsIntegral ℤ x) : 𝔓.valuation N (φ x) ≤ 1 :=
  𝔓.valuation_le_one (K := N) ⟨φ x, hx.map φ.toIntAlgHom⟩

theorem local_map (𝔓 : Place N) (τ : K →+* N) (v : Place K) (hv : ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ 𝔓.valuation N (τ x) < 1) (x : ringAt v) :
    𝔓.valuation N (τ.comp (ringAt v).subtype x) ≤ 1 ∧
      (𝔓.valuation N (τ.comp (ringAt v).subtype x) < 1 ↔ x ∈ IsLocalRing.maximalIdeal (ringAt v)) := by
  obtain ⟨n, d, h⟩ := v.exists_primeCompl_mul_eq_of_integer (x : K) x.2
  have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
  have h1 : 𝔓.valuation N (τ (d : 𝓞 K)) = 1 :=
    le_antisymm (le_one_of_isIntegral 𝔓 τ (d : 𝓞 K).2) (not_lt.1 fun h' => hd ((hv _).2 h'))
  have h2 : 𝔓.valuation N (τ.comp (ringAt v).subtype x) = 𝔓.valuation N (τ n) := by
    have := congrArg (fun y => 𝔓.valuation N (τ y)) h
    simp only [map_mul] at this
    rw [show 𝔓.valuation N (τ (algebraMap (𝓞 K) K d)) = 1 from h1, _root_.mul_one] at this
    exact this
  have h3 : v.valuation K (x : K) = v.valuation K (n : K) := by
    have := congrArg (v.valuation K) h
    rw [map_mul, (v.valuation_eq_one_iff_notMem (K := K)).2 hd, _root_.mul_one] at this
    exact this
  rw [h2, Valuation.mem_maximalIdeal_iff, h3, ← hv]
  exact ⟨le_one_of_isIntegral 𝔓 τ n.2, (v.valuation_lt_one_iff_mem n).symm⟩

theorem norm_lt_one (𝔓 : Place N) : 𝔓.valuation N (ResidueFieldCard₂ 𝔓 : N) < 1 := by
  have := (𝔓.valuation_lt_one_iff_mem (K := N) _).2 (Ideal.absNorm_mem 𝔓.asIdeal)
  simpa [ResidueFieldCard₂] using this

theorem valuation_nat (𝔓 : Place N) (hp : (ResidueFieldCard₂ 𝔓).Prime) {n : ℕ} (hn : n ≠ 0) :
    𝔓.valuation N (n : N) = 𝔓.valuation N (ResidueFieldCard₂ 𝔓 : N) ^ padicValNat (ResidueFieldCard₂ 𝔓) n := by
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn _ hp.ne_one
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
  have := Fact.mk hp
  have h1 : 𝔓.valuation N (u : N) = 1 := by
    have : (u : 𝓞 N) ∉ 𝔓.asIdeal := fun h => by
      have hc : IsCoprime ((ResidueFieldCard₂ 𝔓 : ℕ) : 𝓞 N) (u : 𝓞 N) := ((Nat.Prime.coprime_iff_not_dvd hp).2 hu).cast
      obtain ⟨a, b, hab⟩ := hc
      exact 𝔓.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (hab ▸ add_mem (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _)) (Ideal.mul_mem_left _ _ h)))
    simpa using (𝔓.valuation_eq_one_iff_notMem (K := N)).2 this
  rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hu0, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hu, add_zero, Nat.cast_mul, Nat.cast_pow,
    map_mul, map_pow, h1, _root_.mul_one]

theorem exists_pow_lt (𝔓 : Place N) {y : N} (hy : y ≠ 0) (g : ℕ) : ∃ M, g < M ∧ 𝔓.valuation N (ResidueFieldCard₂ 𝔓 : N) ^ M < 𝔓.valuation N y := by
  have h0 : 𝔓.valuation N y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  obtain ⟨M, hM⟩ := exists_pow_lt₀ (norm_lt_one 𝔓) (Units.mk0 _ h0)
  exact ⟨M + (g + 1), by omega, lt_of_le_of_lt (pow_le_pow_right_of_le_one' (norm_lt_one 𝔓).le (by omega)) hM⟩

omit [NumberField K] in
theorem toE_eq_one_sub {k : Type} [Field k] (P : Pair K k) (a b : P.A.Centre) (h : a.1 * b.1 = 𝟙 P.A.X) : P.toImageField b = 1 - P.toImageField a := by
  let e : P.A.Centre := ⟨𝟙 _, inferInstance, fun f _ => by simp⟩
  have := P.map_add a b e h.symm
  rw [P.map_one e rfl] at this
  ext
  change P.φ b = 1 - P.φ a
  rw [this]; ring

end MShimura
open MShimura

theorem shimuraTaniyama_holds (h₁ : St_lie_eigen) (h₂ : St_lie_free) (h₃ : St_lie_add) (h₄ : St_lie_base) (h₅ : St_lie_count) (h₆ : St_reduction) (h₇ : St_slope)
    (h₈ : St_centre_idempotent) (h₉ : St_degree_norm) (h₁₀ : St_norm_valuation) (h₁₁ : St_below) (h₁₂ : St_index) (h₁₃ : St_dimension) : ShimuraTaniyamaFormula := by
  intro K _ _ P τ
  obtain ⟨m, hm, heig⟩ := h₁ K P τ
  refine ⟨m, hm, fun N _ _ _ j τ₀ φ₀ hτ hφ => ?_⟩
  have := (h₁₂ K P).1
  obtain ⟨g, hg, -⟩ := h₁₃ K P.A
  obtain ⟨bl, hbl, hb⟩ := h₁₁ K N τ₀
  filter_upwards [hbl.eventually (h₆ K P.A g hg), hbl.eventually (h₉ K P g), h₈ K P N φ₀] with 𝔓 ⟨𝓡⟩ hdeg hid hp v hv ℓ _ hℓ ψ n d t σ δ hc hσ hδ
  obtain rfl := ((hb 𝔓).1 v).1 hv
  have hN := (hb 𝔓).2 hp
  obtain ⟨Q, hQ, hint, hQ0, hdeg⟩ := hdeg 𝓡
  obtain ⟨hch, hdeg⟩ := hdeg ℓ hℓ ψ n d t σ hc hσ
  have hδ' : 𝔓.valuation N (φ₀ δ) = 𝔓.valuation N (φ₀ (Q.coeff 0)) := by
    have : δ = (-1) ^ n * Q.coeff 0 := ψ.injective <| by
      rw [← hδ, Matrix.det_eq_sign_charpoly_coeff, hch, coeff_map]; simp
    rw [this]; simp
  obtain ⟨M, hgM, hM⟩ := exists_pow_lt 𝔓 ((_root_.map_ne_zero φ₀).2 hQ0) g
  obtain ⟨a, b, c, hab, habc, ha1, haM, ha0⟩ := hid hp M
  obtain ⟨𝔇⟩ := h₂ _ 𝓡.𝒜.X g 𝓡.smooth
  obtain ⟨da, hda, -⟩ := (h₃ _ _ _ 𝔇).2 (𝓡.ext a.1) (𝓡.ext_spec a.1 a.2.1).1
  rw [← Matrix.toLin'_toMatrix' da] at hda
  set D := LinearMap.toMatrix' da
  obtain ⟨hidem, hne, hrank⟩ := h₇ K P.A _ g M 𝓡 a.1 b.1 c.1 𝔇 D (hN ▸ hp) a.2.1 b.2.1 c.2.1 hab (hN ▸ habc) hgM hda
  obtain ⟨𝔈, h𝔈⟩ := h₄ _ _ _ _ _ 𝓡.pr g 𝔇 𝓡.generic
  obtain ⟨w, hw, hchar⟩ := heig N j τ₀ φ₀ hτ hφ g 𝔈
  have hchar := hchar a _ (h𝔈 _ _ D (𝓡.ext_spec a.1 a.2.1).2 hda)
  have hcount := h₅ _ N 𝔓 (τ₀.comp (ringAt (bl 𝔓)).subtype) g D (fun i => w i (P.toImageField a)) (local_map 𝔓 τ₀ _ hv)
    (by rw [← hchar, Matrix.map_map]; rfl) (fun i => by
      by_cases h : w i = φ₀
      · exact .inr (h ▸ ha1)
      · exact .inl (ha0 _ h)) hidem
  have hiff (i) : 𝔓.valuation N (w i (P.toImageField a) - 1) < 1 ↔ w i = φ₀ := by
    refine ⟨fun h => by_contra fun h' => ?_, fun h => h ▸ ha1⟩
    rw [Valuation.map_sub_swap, Valuation.map_one_sub_of_lt _ (ha0 _ h')] at h
    exact lt_irrefl _ h
  have hrank' : padicValNat (ResidueFieldCard₂ 𝔓) (𝓡.B.deg ((𝓡.bar a.1 ≫ 𝓡.π) * 𝓡.bar b.1)) = m := by
    rw [← hN, hrank, hcount, ← hw]
    exact Nat.card_congr (Equiv.subtypeEquivRight hiff)
  have hnorm := h₁₀ P.E N 𝔓 φ₀ Q (P.toImageField a) hQ (fun φ i => le_one_of_isIntegral 𝔓 φ (hint i)) ha0 ha1 (haM.trans_lt hM)
  have hd := congrArg (fun x : ℚ => 𝔓.valuation N (x : N)) (hdeg a b)
  simp only [Rat.cast_natCast, Rat.cast_pow, map_pow] at hd
  rw [toE_eq_one_sub P a b hab, hnorm, valuation_nat 𝔓 hp hne, hrank'] at hd
  rw [hδ', hd]

end MainClauses.AbelianCuspForms
