import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.RowLevel
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfAdditiveCharacter

noncomputable section

open Matrix SymplecticTransfer Filter Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (IsWhittakerFunctionalGL WhittakerFunctionalData Wf emb Xs lR QuotientZetaIntegral f0 tρ tΛ residueCardNegPow_ne_zero)

namespace FontaineMazurTheory.Automorphy.Twists.Local

variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m f : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : V →ₗ[ℂ] ℂ} {y : V}
  {π : Representation ℂ (GL (Fin (m + 2)) (Fv F v)) V} {g : GL (Fin (m + 2)) (Fv F v)}

theorem inv_q_pow_anti (v : Pl F) {a b : ℕ} (h : a ≤ b) : (qv v)⁻¹ ^ b ≤ (qv v)⁻¹ ^ a :=
  pow_le_pow_of_le_one (inv_pos.2 (q_pos v)).le (inv_le_one_of_one_le₀ (one_lt_residueCard₇ v).le) h

theorem unram_inv (h : Unram v ψ) : Unram v ψ⁻¹ :=
  ⟨fun x hx => by rw [AddChar.inv_apply', h.1 x hx, inv_one],
    h.2.imp fun x hx => ⟨hx.1, by rw [AddChar.inv_apply', inv_ne_one]; exact hx.2⟩⟩

theorem norm_le_of_column (hΛ : IsWhittakerFunctionalGL π ψ Λ) (unr : Unram v ψ) (shape : ∀ a b, b ≠ 0 → g.val a b = if a = b then 1 else 0)
    (ne : Λ (π g y) ≠ 0) {i j : Fin (m + 2)} (hij : j.val = i + 1) {R l : ℕ} (hR : ∀ a, j ≤ a → ‖g.val a 0‖ ≤ qv v ^ R)
    (fix : ∀ k : GL (Fin (m + 2)) (Fv F v), k.val.det = 1 → Cong v l k.val →
      (∀ a b, b ≠ 0 → j ≠ b → (k.val - 1) a b = 0) → π k y = y) : ‖g.val i 0‖ ≤ qv v ^ (2 * R + l + 1) := by
  by_contra! big
  have pos := q_pos v
  have one : 1 ≤ qv v ^ R := one_le_pow₀ (one_lt_residueCard₇ v).le
  obtain ⟨z, hz, bad⟩ := unr.2
  let e (a : Fin (m + 2)) := if a = 0 then 1 else if j ≤ a then -g.val a 0 else 0
  have j0 : j ≠ 0 := by rintro rfl; simp at hij
  have val (a) : (g.val *ᵥ (z / g.val i 0) • e) a = z / g.val i 0 * if j ≤ a then 0 else g.val a 0 := by
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [shape _ _ (Fin.succ_ne_zero _), ite_mul, one_mul, zero_mul]
    congr 1
    cases a using Fin.cases with
    | zero => simp [e, j0, (Fin.succ_ne_zero _).symm]
    | succ a => by_cases h : j ≤ a.succ <;> simp [e, h]
  have := psi_eq_one hΛ ne ((z / g.val i 0) • e) hij (fun a ha => by simp [val, ha]) fun k det hk =>
    fix k det (fun a b => by
      have h1 : ‖e a‖ ≤ qv v ^ R := by
        simp only [e]
        split_ifs with _ h
        exacts [by simpa, by simpa using hR a h, by simpa using zero_le_one.trans one]
      have h2 : ‖g.val j b‖ ≤ qv v ^ R := by
        rcases eq_or_ne b 0 with rfl | h
        · exact hR j le_rfl
        · exact le_trans (by rw [shape j b h]; split_ifs <;> simp) one
      rw [hk, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_div, _root_.inv_pow]
      calc _ ≤ qv v / qv v ^ (2 * R + l + 1) * qv v ^ R * qv v ^ R := by gcongr
        _ = _ := by field_simp; ring) fun a b h h' => by rw [hk, shape j b h, if_neg h', mul_zero]
  rw [val, if_neg (by omega), div_mul_cancel₀ _ (norm_pos_iff.1 (big.trans' (by positivity)))] at this
  exact bad this

theorem norm_corner_le (hΛ : IsWhittakerFunctionalGL π ψ Λ) (unr : Unram v ψ) (shape : ∀ a b, b ≠ 0 → g.val a b = if a = b then 1 else 0)
    (last : g.val (Fin.last _) 0 = 0) (ne : Λ (π g y) ≠ 0) (fix : ∀ k : GL (Fin (m + 2)) (Fv F v), k.val.det = 1 →
      Cong v 1 k.val → (∀ a, ‖(k.val - 1) a 1‖ ≤ (qv v)⁻¹ ^ f) → π k y = y) :
    ‖g.val 0 0‖ ≤ qv v ^ (2 * 4 ^ m + (f + 1) + 1) := by
  have pos := q_pos v
  have step : ∀ s ≤ m, ∀ a : Fin (m + 2), m + 1 ≤ a + s → ‖g.val a 0‖ ≤ qv v ^ 4 ^ s := by
    intro s
    induction s with
    | zero =>
      intro _ a ha
      rw [show a = Fin.last _ from Fin.ext (by simp; omega), last, norm_zero]; positivity
    | succ s ih =>
      intro hs a ha
      have : 0 < 4 ^ s := by positivity
      by_cases h : m + 1 ≤ a + s
      · exact (ih (by omega) a h).trans (pow_le_pow_right₀ (one_lt_residueCard₇ v).le (by omega))
      refine (norm_le_of_column hΛ unr shape ne (j := ⟨a + 1, by omega⟩) rfl
        (fun b (hb : a.val + 1 ≤ b) => ih (by omega) b (by omega)) fun k det c zero => fix k det c fun b => ?_).trans
        (pow_le_pow_right₀ (one_lt_residueCard₇ v).le (by omega))
      rw [zero b 1 one_ne_zero (Fin.ne_of_val_ne (by simp only [Fin.val_one]; omega)), norm_zero]; positivity
  exact norm_le_of_column hΛ unr shape ne (j := 1) (by simp)
    (fun a ha => step m le_rfl a (by rw [Fin.le_def, Fin.val_one] at ha; omega)) fun k det c _ =>
    fix k det (fun a b => (c a b).trans (inv_q_pow_anti v (by omega))) fun a => (c a 1).trans (inv_q_pow_anti v f.le_succ)

theorem tendsto_localTerm_zero (v : Pl F) : Tendsto (Xs v) lR (𝓝 0) := LocalHarmonicAnalysis.MirabolicRankinSelberg.tendsto_Xs_nhdsNE_zero.mono_right nhdsWithin_le_nhds

theorem exists_tendsto {φ : GL (Fin 1) (Fv F v) → ℂ} (cv : LocalHarmonicAnalysis.MirabolicRankinSelberg.Cv φ) {D : ℕ} (h : ∀ g, φ g ≠ 0 → ‖g.val 0 0‖ ≤ qv v ^ D)
    {P : Polynomial ℂ} {c : ℂ} {e : ℂ → ℂ} (he : AutomorphicRepresentationsGL.Quot v P (QuotientZetaIntegral c φ) e) : ∃ L, Tendsto (fun s => e s * Xs v s ^ D) lR (𝓝 L) := by
  have sp : LocalHarmonicAnalysis.WhittakerTypeLFactors.Sp D φ := fun μ k hk ne i => by
    have h1 := h _ ne
    have h2 := (mem_integralGL_iff_norm_det.1 hk).2
    rw [det_fin_one] at h2
    simp only [Units.val_mul, tμ, dg, diagonal_mul, norm_mul, h2, mul_one, Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif,
      _root_.inv_zpow', ← zpow_natCast, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)] at h1
    rw [Subsingleton.elim i 0]; omega
  refine ⟨_, ((((CyclicBaseChange.L.DualFunctionSupport.ser_lim sp.c (LocalHarmonicAnalysis.WhittakerTypeLFactors.eventually_hasSum_zetaIntegral cv)).comp (BaseChangeAndInduction.S1.sh_lR (-c))).mul
    ((P.continuous.tendsto 0).comp (tendsto_localTerm_zero v))).mul_const (Xs v c ^ D)).congr' ?_⟩
  filter_upwards [(LocalHarmonicAnalysis.MirabolicRankinSelberg.quot_iff.1 he).2] with s hs
  have := residueCardNegPow_ne_zero (v := v) c
  simp only [Function.comp_apply, hs, ← LocalHarmonicAnalysis.WhittakerTypeLFactors.zetaIntegral_shift, zero_sub, neg_neg, one_mul, _root_.zpow_neg, zpow_natCast, div_inv_eq_mul,
    BaseChangeAndInduction.S1.residueCardPow_add, BaseChangeAndInduction.S1.Xs_neg_eq_inv, mul_pow, _root_.inv_pow]
  field_simp

theorem nonneg_of_tendsto {Q : Polynomial ℂ} (hQ : Q.eval 0 ≠ 0) {a : ℤ} {L : ℂ}
    (h : Tendsto (fun s => Q.eval (Xs v s) * Xs v s ^ a) lR (𝓝 L)) : 0 ≤ a := by
  by_contra! neg
  obtain ⟨b, rfl⟩ := Int.eq_negSucc_of_lt_zero neg
  refine hQ (tendsto_nhds_unique ((Q.continuous.tendsto 0).comp (tendsto_localTerm_zero v)) ?_)
  simpa [residueCardNegPow_ne_zero, Function.comp_def] using h.mul ((tendsto_localTerm_zero v).pow (b + 1))

theorem exponent_le {e e' : ℂ → ℂ} (he : LocalFactorsTheory.IsLaurentPolynomialInPower (qv v) e) (ne : e ≠ 0) {C L L' : ℂ} (hC : C ≠ 0) {k : ℤ} {D D' : ℕ}
    (h : Tendsto (fun s => e s * Xs v s ^ D) lR (𝓝 L)) (h' : Tendsto (fun s => e' s * Xs v s ^ D') lR (𝓝 L'))
    (fe : ∀ s, e' (1 - s) = C * Xs v s ^ k * e s) : k ≤ D + D' := by
  obtain ⟨P, N, hP⟩ := he
  have eq (s) : e s = P.eval (Xs v s)⁻¹ * Xs v s ^ N := by
    have : (qv v : ℂ) ^ s = (Xs v s)⁻¹ := by rw [Xs, Complex.cpow_neg, inv_inv]
    rw [← this, ← hP, this]; simp [residueCardNegPow_ne_zero]
  obtain ⟨Q, hQ, Q0⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (fun z => ne (funext fun s => by simp [eq, z])) 0
  rw [Polynomial.dvd_iff_isRoot] at Q0
  generalize P.rootMultiplicity 0 = t at hQ
  simp only [hQ, map_zero, sub_zero, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at eq
  have h1 := nonneg_of_tendsto (v := v) (Q := Q.reverse) (a := N + D - t - Q.natDegree)
    (by rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse, Polynomial.leadingCoeff_ne_zero]
        rintro rfl; simp at Q0) <| h.congr fun s => by
      have x0 := residueCardNegPow_ne_zero (v := v) s
      let _ := invertibleOfNonzero (inv_ne_zero x0)
      have := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) (Xs v s)⁻¹ Q
      simp only [invOf_eq_inv, inv_inv, Polynomial.eval₂_id] at this
      simp only [eq, ← this, zpow_sub₀ x0, zpow_add₀ x0, zpow_natCast, _root_.inv_pow]
      ring
  have h2 := nonneg_of_tendsto (v := v) Q0 (a := t + D' - N - k) <|
    ((h'.comp (BaseChangeAndInduction.S1.sh_lR 1)).div_const (C * Xs v 1 ^ D')).congr fun s => by
      have x0 := residueCardNegPow_ne_zero (v := v) s
      have x1 := residueCardNegPow_ne_zero (v := v) 1
      have := fe (-s)
      rw [sub_neg_eq_add, add_comm] at this
      simp only [Function.comp_apply, this, eq, BaseChangeAndInduction.S1.residueCardPow_add, BaseChangeAndInduction.S1.Xs_neg_eq_inv, inv_inv, zpow_sub₀ x0, zpow_add₀ x0, zpow_natCast,
        _root_.inv_pow, _root_.inv_zpow, mul_pow]
      field_simp
  omega

set_option synthInstance.maxHeartbeats 200000 in
theorem haar_probability (v : Pl F) (n : ℕ) : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) := inferInstance

theorem quot_ne_zero {φ : GL (Fin 1) (Fv F v) → ℂ} (cv : LocalHarmonicAnalysis.MirabolicRankinSelberg.Cv φ) {a c : ℂ} (ha : a ≠ 0) (h : ∀ k ∈ IntegralGLSubgroup v (Fin 1), φ k = a)
    {P : Polynomial ℂ} (hP : P ≠ 0) {e : ℂ → ℂ} (he : AutomorphicRepresentationsGL.Quot v P (QuotientZetaIntegral c φ) e) : e ≠ 0 := by
  rintro rfl
  have zero := BaseChangeAndInduction.S1.coef cv (c := c) (C := 0) (D := 0) (by
    filter_upwards [(LocalHarmonicAnalysis.MirabolicRankinSelberg.quot_iff.1 he).2, LocalHarmonicAnalysis.MirabolicRankinSelberg.poly_ev (v := v) hP] with s h1 h2
    simpa [h2] using h1.symm) 0
  have fibre : (fun μ : Fin 1 → ℤ => ∑ i, μ i) ⁻¹' {0} = {0} := by ext μ; simp [funext_iff]
  have one : tμ 1 v 0 = 1 := Units.ext (by simp [tμ, dg])
  rw [LocalHarmonicAnalysis.WhittakerTypeLFactors.cN, fibre, tsum_singleton, LocalHarmonicAnalysis.WhittakerTypeLFactors.aμ] at zero
  simp only [one, one_mul, h _ (Subtype.prop _)] at zero
  have := haar_probability v 1
  simp [δnh, ha] at zero

theorem exists_exponent_le (hn : 2 ≤ n) {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} (hc : Continuous ψ) (unr : Unram v ψ) (good : ρ.Good)
    (gen : AutomorphicRepresentationsGL.Generic ρ ψ) {c : ℕ} (i : Fin n) {y : ρ.Y} (ne : y ≠ 0)
    (level : ∀ g ∈ rowLevel v i c, (∀ a, ‖(g.val - 1) a i‖ ≤ (qv v)⁻¹ ^ c) → ρ.π g y = y)
    {χ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 1) v)} (hχ : χ.Good) (triv : ∀ g y, χ.π g y = y) {P Pd ε} (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ χ ψ P Pd ε) :
    ∃ C : ℂ, ∃ k ≤ ((4 * c + 4 ^ n : ℕ) : ℤ), ε = fun s : ℂ => C * (qv v : ℂ) ^ (-(k * s)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have lt : 1 < m + 2 := hn
  replace L : AutomorphicRepresentationsGL.LEpsilonFactorsOfLt ρ χ ψ P Pd ε := by rcases L with h | ⟨h, -⟩ | ⟨h, -⟩; exacts [h.2, by omega, by omega]
  obtain ⟨Λ, S⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic hc (by rintro rfl; exact unr.2.choose_spec.2 rfl) good gen
  obtain ⟨C, k, hC, hε⟩ := LocalHarmonicAnalysis.Ja.mono_lt S lt L
  refine ⟨C, k, ?_, funext hε⟩
  obtain ⟨y₁, ne₁, fix₁⟩ := exists_rowLevel i (Fin.last _) ne level
  obtain ⟨z, fix₂, a, ha, val⟩ := exists_good S unr ne₁ fix₁
  have fix (g : GL (Fin (m + 2)) (Fv F v)) (det : g.val.det = 1) (cong : Cong v 1 g.val)
      (row : ∀ b, ‖(g.val - 1) (Fin.last _) b‖ ≤ (qv v)⁻¹ ^ (2 * c)) : ρ.π g z = z :=
    have mem := mem_integralGL_iff_norm_det.2 ⟨isIntegralMatrix_of_congruent cong, by simp [det]⟩
    fix₂ g ⟨cong, fun a => ((rowLevel v a 1).inv_mem ⟨mem, cong a⟩).2⟩ ⟨mem, row⟩
  have := hχ.2.1
  obtain ⟨x, hx⟩ := exists_ne (0 : χ.Y)
  obtain ⟨Λ', hΛ'⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  have S' : WhittakerFunctionalData χ.π ψ⁻¹ Λ' := ⟨S.tilde_whittakerData.c, S.tilde_whittakerData.c1, hχ.1, hχ.2, fun u _ y => by simp [triv, supA, CovBy],
    fun h => hΛ' (h ▸ rfl)⟩
  have mem (y) : Wf ρ.π Λ y ∈ AutomorphicRepresentationsGL.Wh ρ ψ := ⟨Λ, S.w, y, rfl⟩
  have mem' : Wf χ.π Λ' x ∈ AutomorphicRepresentationsGL.Wh χ ψ⁻¹ := ⟨Λ', S'.w, x, rfl⟩
  let w := AutomorphicRepresentationsGL.partialLongWeylElement₂ (m + 2) 1 v
  obtain ⟨z', hz'⟩ := (LocalHarmonicAnalysis.MirabolicRankinSelberg.lowerUnipotentIntegral_eq_whittakerFunction (j := m + 2 - 1 - 1) S.tilde_whittakerData lt.le (by omega) (tρ ρ.π w z)).1
  let b : ℂ := (AutomorphicRepresentationsGL.selfDualVolume₂ ψ ^ ((m + 2 - 1 - 1) * 1) : ℝ)
  obtain ⟨e, he⟩ := L.1.2.1 _ ⟨_, mem z, _, mem', rfl⟩
  obtain ⟨e', he'⟩ := L.2.1.2.1 _ ⟨_, mem (b • z'), _, mem', rfl⟩
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.tilde_Wf, LocalHarmonicAnalysis.MirabolicRankinSelberg.tilde_Wf, LocalHarmonicAnalysis.MirabolicRankinSelberg.psi_zero_eq_quotientZetaIntegral _ lt.le] at he'
  have fe := L.2.2 _ (mem z) _ mem' e e' he <| by
    convert he' using 1
    ext s
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.tilde_Wf, LocalHarmonicAnalysis.MirabolicRankinSelberg.tilde_Wf]
    refine congrArg AutomorphicRepresentationsGL.intN (funext fun g => congrArg (· * _ * _) ?_)
    refine Eq.trans ?_ (show b * Wf (tρ ρ.π) (tΛ ρ.π Λ) z' (emb lt.le g) = _ by simp only [Wf, map_smul, smul_eq_mul])
    rw [← hz']
    simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.LowerUnipotentIntegral, LocalHarmonicAnalysis.MirabolicRankinSelberg.blk_eq lt.le, rt, Wf, act_mul]
    rfl
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.psi_zero_eq_quotientZetaIntegral _ lt.le] at he
  obtain ⟨_, lim⟩ := exists_tendsto (D := 2 * 0 + (2 * c + 1) + 1) (LocalHarmonicAnalysis.MirabolicRankinSelberg.convergent_f0 S S' lt _) (fun g hg => by
    have := norm_le_of_column S.w unr (g := emb lt.le g) (fun a b h => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, h, one_apply])
      (left_ne_zero_of_mul hg) (i := 0) (j := 1) (by simp) (R := 0) (l := 2 * c + 1)
      (fun a h => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, (Fin.zero_lt_one.trans_le h).ne'])
      fun k det cong _ => fix k det (fun a b => (cong a b).trans (inv_q_pow_anti v (by omega)))
        fun b => (cong _ b).trans (inv_q_pow_anti v (by omega))
    simpa [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply] using this) he
  have dual (g : GL (Fin (m + 2)) (Fv F v)) (det : g.val.det = 1) (cong : Cong v 1 g.val)
      (col : ∀ a, ‖(g.val - 1) a 1‖ ≤ (qv v)⁻¹ ^ (2 * c)) : tρ ρ.π g (tρ ρ.π w z) = tρ ρ.π w z := by
    let σ := LocalHarmonicAnalysis.MirabolicRankinSelberg.sg lt.le
    have eq (a b) : (((invTranspose (w⁻¹ * g * w))⁻¹).val - 1) a b = (g.val - 1) (σ.symm b) (σ.symm a) := by
      have := LocalHarmonicAnalysis.MirabolicRankinSelberg.w_conj lt.le (w⁻¹ * g * w) (σ.symm b) (σ.symm a)
      rw [σ.apply_symm_apply, σ.apply_symm_apply, show AutomorphicRepresentationsGL.partialLongWeylElement₂ _ 1 v * (w⁻¹ * g * w) * (AutomorphicRepresentationsGL.partialLongWeylElement₂ _ 1 v)⁻¹ = g by
        simp only [w]; group] at this
      rw [Matrix.sub_apply, Matrix.sub_apply, this]
      congr 1
      simp [one_apply, eq_comm]
    have last : σ.symm (Fin.last _) = 1 := Fin.ext (by simp [σ, LocalHarmonicAnalysis.MirabolicRankinSelberg.sg])
    have := fix (invTranspose (w⁻¹ * g * w))⁻¹ ((det_transpose _).trans ((det_conj w g).trans det))
      (fun a b => eq a b ▸ cong _ _) fun b => by rw [eq, last]; exact col _
    exact fixes_of_conj ((Representation.inv_apply_eq_iff _).1 this).symm
  obtain ⟨_, lim'⟩ := exists_tendsto (D := 2 * 4 ^ m + (2 * c + 1) + 1) (LocalHarmonicAnalysis.MirabolicRankinSelberg.convergent_f0 S.tilde_whittakerData S'.tilde_whittakerData lt _) (fun g hg => by
    have h1 := left_ne_zero_of_mul hg
    simp only [Wf, map_smul, smul_eq_mul] at h1
    obtain ⟨t, ht⟩ := exists_ne_zero_of_integral_ne_zero ((hz' g).trans_ne (right_ne_zero_of_mul h1))
    rw [← LocalHarmonicAnalysis.MirabolicRankinSelberg.blk_eq] at ht
    simpa [LocalLanglandsCorrespondence.psi.AddCharDiagonalTwist.blk_val lt.le] using norm_corner_le S.tilde_whittakerData.w (unram_inv unr)
      (fun a b h => by simp [LocalLanglandsCorrespondence.psi.AddCharDiagonalTwist.blk_val lt.le, h]) (by simp [LocalLanglandsCorrespondence.psi.AddCharDiagonalTwist.blk_val lt.le]) ht dual) he'
  have le := exponent_le he.1 (quot_ne_zero (LocalHarmonicAnalysis.MirabolicRankinSelberg.convergent_f0 S S' lt _) (mul_ne_zero ha hΛ')
    (fun k hk => by simp only [f0, Wf, val k hk, triv]) (fun h => by simpa [h] using L.1.1) he)
    (mul_ne_zero (pow_ne_zero (m + 2 - 1) (LocalHarmonicAnalysis.MirabolicRankinSelberg.sgn_ne hχ)) hC) lim lim' (k := k) fun s => by
      rw [fe, hε, Xs, ← Complex.cpow_int_mul, mul_neg, ← mul_assoc]
  have : 0 < 4 ^ m := by positivity
  rw [← Nat.cast_add] at le
  exact le.trans (Nat.cast_le.2 (by rw [pow_add]; omega))

end FontaineMazurTheory.Automorphy.Twists.Local
