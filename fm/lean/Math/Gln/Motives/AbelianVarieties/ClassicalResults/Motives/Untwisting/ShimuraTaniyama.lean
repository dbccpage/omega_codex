import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.PrimeRestriction
import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.Untwisting.IrreducibleConstituent

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open Matrix Filter Topology NumberField Polynomial

section
open MainClauses.AbelianCuspForms

theorem along_E {K : Type} [Field K] (P : Pair K ℂ) (χ : P.E →+* ℂ) : (along P χ).E = χ.fieldRange := by
  have top : Subfield.closure (Set.range P.toImageField) = ⊤ := eq_top_iff.2 fun x _ => by
    have : (x : ℂ) ∈ (Subfield.closure (Set.range P.toImageField)).map P.E.subtype := by
      rw [RingHom.map_field_closure, ← Set.range_comp]
      exact x.2
    obtain ⟨y, hy, e⟩ := this
    exact Subtype.ext e ▸ hy
  rw [RingHom.fieldRange_eq_map, ← top, RingHom.map_field_closure, ← Set.range_comp]
  rfl

theorem shimuraTaniyama_along (h : ShimuraTaniyamaFormula) {K : Type} [Field K] [NumberField K] (P : Pair K ℂ) (τ : K →+* ℂ)
    (χ : P.E →+* ℂ) : ∃ m : ℕ, (along P χ).LieDim τ m ∧
    ∀ (N : Type) [Field N] [NumberField N] [IsGalois ℚ N] (j : N →+* ℂ) (τ₀ : K →+* N) (φ₀ : P.E →+* N),
      j.comp τ₀ = τ → j.comp φ₀ = χ → ∀ᶠ 𝔓 : Place N in cofinite, (ResidueFieldCard₂ 𝔓).Prime →
      ∀ v : Place K, (∀ x : 𝓞 K, x ∈ v.asIdeal ↔ 𝔓.valuation N (τ₀ x) < 1) → ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        (ℓ : 𝓞 K) ∉ v.asIdeal → ∀ (ψ : P.E →+* PadicAlgCl ℓ) (n d : ℕ) (t : Rep K ℓ n) (σ : GaloisGroup K) (δ : P.E),
        Constituent P.A (P.lam ψ) d t → IsFrobeniusAt v σ → (t σ).val.det = ψ δ →
        𝔓.valuation N (φ₀ δ) ^ d = 𝔓.valuation N (ResidueFieldCard₂ 𝔓 : N) ^ m := by
  obtain ⟨m, hm, H⟩ := h K (along P χ) τ
  let q : P.E ≃+* (along P χ).E := χ.rangeRestrictFieldEquiv.trans (RingEquiv.subfieldCongr (along_E P χ).symm)
  have hq (x) : (q x : ℂ) = χ x := rfl
  refine ⟨m, hm, fun N _ _ _ j τ₀ φ₀ hτ hφ => ?_⟩
  refine (H N j τ₀ (φ₀.comp q.symm.toRingHom) hτ (RingHom.ext fun x => ?_)).mono
    fun 𝔓 H hp v hv ℓ _ hℓ ψ n d t σ δ con fr det => ?_
  · exact (DFunLike.congr_fun hφ (q.symm x)).trans ((hq _).symm.trans (congrArg Subtype.val (q.apply_symm_apply x)))
  · have lam : (along P χ).lam (ψ.comp q.symm.toRingHom) = P.lam ψ :=
      funext fun e => congrArg ψ (q.symm_apply_apply (P.toImageField e))
    have := H hp v hv ℓ hℓ (ψ.comp q.symm.toRingHom) n d t σ (q δ) (lam ▸ con) fr
      (det.trans (congrArg ψ (q.symm_apply_apply δ).symm))
    rwa [show (φ₀.comp q.symm.toRingHom) (q δ) = φ₀ δ from congrArg φ₀ (q.symm_apply_apply δ)] at this

end

open ShtukaTheory.Abelian

theorem exists_lift {E L : Type} [Field E] [NumberField E] [Field L] [CharZero L] (j : Qbar →+* L) (ψ : E →+* L) :
    ∃ s : E →+* Qbar, j.comp s = ψ := by
  have h (x : E) : ψ x ∈ j.fieldRange := by
    have hi : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral _
    have hs : ((minpoly ℚ x).map (algebraMap ℚ Qbar)).Splits := IsAlgClosed.splits _
    have hr : ψ x ∈ (((minpoly ℚ x).map (algebraMap ℚ Qbar)).map j).roots := by
      rw [Polynomial.map_map, mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hi)), IsRoot.def, eval_map,
        Subsingleton.elim (j.comp _) (ψ.comp (algebraMap ℚ E)), ← Polynomial.hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
    rw [hs.roots_map] at hr
    obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 hr
    exact ⟨y, hy⟩
  exact ⟨j.rangeRestrictFieldEquiv.symm.toRingHom.comp (ψ.codRestrict _ h),
    RingHom.ext fun x => j.rangeRestrictFieldEquiv_apply_symm_apply ⟨ψ x, h x⟩⟩

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem slopes_of_constituent (pub : NumberFieldAbelianVarietyTheorems) {K : Type} [Field K] [NumberField K] [Algebra K Qbar]
    (ι : AlgebraicClosure K ≃ₐ[K] Qbar) (e : Qbar →+* ℂ) (j : Qbar →+* PadicAlgCl ℓ) (P : MainClauses.AbelianCuspForms.Pair K ℂ)
    (s : P.E →+* Qbar) {m d : ℕ} {t : MainClauses.AbelianCuspForms.Rep K ℓ m} {β : GalQ → Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)}
    (con : MainClauses.AbelianCuspForms.Constituent P.A (P.lam (j.comp s)) d t) (rd : Reads ι t β) :
    ∃ (M : GalQ → ℕ) (N : IntermediateField ℚ Qbar), FiniteDimensional ℚ N ∧
      (∀ c : GalQ, (along P (e.comp ((c : Qbar →+* Qbar).comp s))).LieDim (e.comp (algebraMap K Qbar)) (M c)) ∧
      AtSplit fun p v σ => ∃ a ∈ N, j a = (β σ).det ∧
        ∀ c : GalQ, d ∣ M c ∧ v (c a) = (p : ℝ) ^ (-((M c / d : ℕ) : ℤ)) := by
  have l := leaves pub
  have : NumberField P.E := (l.index K P).1
  choose M hM ST using shimuraTaniyama_along l.shimuraTaniyama P (e.comp (algebraMap K Qbar))
  obtain ⟨Q, hQ⟩ := l.compatible K P
  let N : IntermediateField ℚ Qbar :=
    IntermediateField.normalClosure ℚ K Qbar ⊔ IntermediateField.normalClosure ℚ P.E Qbar
  have : FiniteDimensional ℚ N := IntermediateField.finiteDimensional_sup _ _
  have nor (E : Type) [Field E] [NumberField E] : Normal ℚ (IntermediateField.normalClosure ℚ E Qbar) :=
    (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := E) (L := Qbar) fun _ => IsAlgClosed.splits _).normal
  have := nor K
  have := nor P.E
  have : Normal ℚ N := IntermediateField.normal_sup ℚ Qbar _ _
  have : NumberField N := {}
  have : IsGalois ℚ N := {}
  have hK (x : K) : algebraMap K Qbar x ∈ N :=
    (le_sup_left : _ ≤ N) ((algebraMap K Qbar).toRatAlgHom.fieldRange_le_normalClosure ⟨x, rfl⟩)
  have hE (φ : P.E →+* Qbar) (x) : φ x ∈ N :=
    (le_sup_right : _ ≤ N) (φ.toRatAlgHom.fieldRange_le_normalClosure ⟨x, rfl⟩)
  let val : N →+* Qbar := N.val.toRingHom
  let τ₀ : K →+* N := (algebraMap K Qbar).codRestrict N hK
  have fin : Finite (P.E →+* N) := inferInstance
  obtain ⟨p₁, h₁⟩ := exists_bound ((eventually_all.2 fun φ₀ : P.E →+* N =>
    ST _ N (e.comp val) τ₀ φ₀ rfl rfl).and (eventually_valuation_prime N))
  obtain ⟨p₂, h₂⟩ := exists_bound (hQ.and (MainClauses.AbelianCuspForms.DeterminantValuation.finite_mem (N := K) (y := (ℓ : 𝓞 K))
    (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)).eventually_cofinite_notMem)
  refine ⟨fun c => M _, N, ‹_›, fun c => hM _, max p₁ p₂, ?_⟩
  filter_upwards [rd, N.fixingSubgroup_isOpen.mem_nhds N.fixingSubgroup.one_mem] with γ rd fix p v hv le fr
  have fix (x : N) : γ (val x) = val x := fix x
  let γ' : Gal(Qbar/K) := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => fix (τ₀ x)
  let σ := ι.autCongr.symm γ'
  have hσ (x) : ι (σ x) = γ (ι x) := ι.apply_symm_apply _
  have F := isFrobeniusAt_placeAt hv ι fr hσ
  have nN := norm_placeAt_eq_of_frobenius_fixes hv val fr fix
  have nK := norm_placeAt_eq_of_frobenius_fixes hv (algebraMap K Qbar) fr fun x => fix (τ₀ x)
  obtain ⟨st, unr⟩ := h₁ (placeAt hv val) ((le_of_max_le_left le).trans nN.ge)
  obtain ⟨pol, hℓ⟩ := h₂ (placeAt hv (algebraMap K Qbar)) ((le_of_max_le_right le).trans nK.ge)
  have char : (t σ).val.charpoly = (Q (placeAt hv (algebraMap K Qbar))).map (j.comp s) := by
    obtain ⟨I, hI, hIv, hIσ⟩ := F
    exact (pol ℓ hℓ _ m d t con I hI hIv σ).2 hIσ
  obtain ⟨δ, det⟩ : ∃ δ, (t σ).val.det = j.comp s δ := ⟨(-1) ^ m * (Q (placeAt hv (algebraMap K Qbar))).coeff 0, by
    rw [Matrix.det_eq_sign_charpoly_coeff, char, Fintype.card_fin, coeff_map, map_mul, map_pow, map_neg, map_one]⟩
  refine ⟨s δ, hE s δ, by rw [rd σ hσ, det]; rfl, fun c => ?_⟩
  have := st (((c : Qbar →+* Qbar).comp s).codRestrict N (hE _)) (by rw [nN]; exact hv.prime) _
    (fun x => ((MainClauses.AbelianCuspForms.DeterminantValuation.lt_one_iff τ₀ (placeAt hv val) x).symm :)) ℓ hℓ _ m d t σ δ con F det
  rw [nN] at this
  exact abs_eq_of_pow hv val con.1 (unr p hv.prime (p_mem_idealAt hv val)) this

variable (ℓ)

theorem u5a [ShtukaTheory.Chebotarev] : U5a ℓ := by
  intro pub K _ _ _ ι κ j P ψ m d t β hψ con rd
  have : NumberField P.E := ((leaves pub).index K P).1
  obtain ⟨s, rfl⟩ := exists_lift j ψ
  obtain ⟨M, N, _, lie, p₀, h⟩ := slopes_of_constituent pub ι (κ.comp j) j P s con rd
  obtain ⟨γ, ⟨p, v, hv, le, fr⟩, hγ⟩ := ((Twist.frequently_frob p₀).and_eventually h).exists
  obtain ⟨_, -, -, dvd⟩ := hγ p v hv le fr
  refine ⟨fun c => M c / d, ⟨N, ‹_›, p₀, h.mono fun σ h p v hv le fr => ?_⟩, fun c φ hφ => ?_⟩
  · obtain ⟨a, ha, e, k⟩ := h p v hv le fr
    exact ⟨a, ha, e, fun c => (k c).2⟩
  · obtain rfl : φ = (κ.comp j).comp ((c : Qbar →+* Qbar).comp s) :=
      RingHom.ext fun x => hφ (s x) x (DFunLike.congr_fun hψ x)
    rw [Nat.mul_div_cancel' (dvd c).1]
    exact lie c

theorem u5 : U5 ℓ := by
  intro pub m _ j β hβ sp
  obtain ⟨κ⟩ := Weights.Examples.exists_j ℓ
  obtain ⟨K, _, _, _, ι, P, ψ, d, t, -, con, rd⟩ := u5b ℓ pub m κ β hβ sp
  have : NumberField P.E := ((leaves pub).index K P).1
  obtain ⟨s, rfl⟩ := exists_lift j ψ
  obtain ⟨M, N, _, -, p₀, h⟩ := slopes_of_constituent pub ι (κ.comp j) j P s con rd
  refine ⟨fun c => (M c / d : ℕ), N, ‹_›, p₀, h.mono fun σ h p v hv le fr => ?_⟩
  obtain ⟨a, ha, e, k⟩ := h p v hv le fr
  exact ⟨a, ha, e, fun c => (k c).2⟩

end AbelianMotives.ClassicalResults₂.Hodge
