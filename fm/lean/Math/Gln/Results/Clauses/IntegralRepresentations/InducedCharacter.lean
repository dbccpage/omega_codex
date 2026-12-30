import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial
open scoped Classical Pointwise

namespace InducedCharacter

section
variable {G B F : Type} [Group G] [CommRing B] [MulSemiringAction G B] [CommRing F] [IsDomain F]

lemma exists_smul_of_finite (φ ψ : B →+* F) (h : ∀ b, (∀ g : G, g • b = b) → φ b = ψ b) (b : B)
    (hb : (MulAction.orbit G b).Finite) : ∃ g : G, ψ b = φ (g • b) := by
  have := hb.fintype
  set P : B[X] := ∏ c : MulAction.orbit G b, (X - C c.1) with hP
  have hinv (g : G) : g • P = P := by
    rw [hP, Finset.smul_prod']
    exact Fintype.prod_bijective _ (MulAction.bijective g) _ _ fun c => by simp [smul_sub]
  have hmap : P.map φ = P.map ψ := by
    ext n
    rw [coeff_map, coeff_map]
    exact h _ fun g => by rw [← coeff_smul, hinv]
  have h0 : (P.map φ).eval (ψ b) = 0 := by
    rw [hmap, hP, Polynomial.map_prod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨b, MulAction.mem_orbit_self b⟩) (by simp)
  rw [hP, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨⟨_, g, rfl⟩, -, hg⟩ := h0
  exact ⟨g, by simpa [sub_eq_zero] using hg⟩

lemma finite_orbit_polynomial (hB : ∀ b : B, (MulAction.orbit G b).Finite) (P : B[X]) : (MulAction.orbit G P).Finite := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    refine (hP.image2 (· + ·) hQ).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, _, ⟨g, rfl⟩, (smul_add g P Q).symm⟩
  | monomial n b =>
    refine ((hB b).image (monomial n)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, (smul_monomial g n b).symm⟩

lemma exists_coeff (s : Finset B) : ∃ P : B[X], ∀ b ∈ s, ∃ n, P.coeff n = b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨C a + X * P, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ⟨0, by simp⟩
    · obtain ⟨n, hn⟩ := hP b hb
      exact ⟨n + 1, by simp [hn]⟩

lemma exists_smul [TopologicalSpace G] [CompactSpace G] (hc : ∀ b : B, IsLocallyConstant fun g : G => g • b) (φ ψ : B →+* F)
    (h : ∀ b, (∀ g : G, g • b = b) → φ b = ψ b) : ∃ g : G, ∀ b, ψ b = φ (g • b) := by
  have key := isCompact_univ.inter_iInter_nonempty (fun b : B => {g : G | φ (g • b) = ψ b})
    (fun b => ((hc b).comp φ).isClosed_fiber _) fun s => by
      obtain ⟨P, hP⟩ := exists_coeff s
      obtain ⟨g, hg⟩ := exists_smul_of_finite (G := G) (mapRingHom φ) (mapRingHom ψ) (fun Q hQ => by
        ext n
        simpa using h (Q.coeff n) fun g => by rw [← coeff_smul, hQ]) P (finite_orbit_polynomial (fun b => (hc b).range_finite) P)
      refine ⟨g, trivial, Set.mem_iInter₂.2 fun b hb => ?_⟩
      obtain ⟨n, rfl⟩ := hP b hb
      simpa using (congrArg (coeff · n) hg).symm
  obtain ⟨g, -, hg⟩ := key
  exact ⟨g, fun b => (Set.mem_iInter.1 hg b).symm⟩

end

section
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {v : Place K}

lemma norm_eq_card (v : Place K) : norm v = Nat.card (𝓞 K ⧸ v.asIdeal) := by
  rw [norm, Ideal.absNorm_apply, Submodule.cardQuot_apply]

lemma liesOver_norm (v : Place K) : LiesOver v (norm v) := Ideal.absNorm_mem _

lemma exists_int (hp : p.Prime) (hv : norm v = p) (x : 𝓞 K) : ∃ n : ℤ, x - n ∈ v.asIdeal := by
  have := Fact.mk hp
  obtain ⟨n, hn⟩ := mem_zmultiples_of_prime_card ((norm_eq_card v).symm.trans hv) (g' := Ideal.Quotient.mk _ x) one_ne_zero
  exact ⟨n, Ideal.Quotient.eq.1 (by simpa using hn.symm)⟩

lemma norm_eq_iff (hp : p.Prime) (hv : LiesOver v p) : norm v = p ↔ ∀ x, x ^ p - x ∈ v.asIdeal := by
  have := Fact.mk hp
  let _ := Ideal.Quotient.field v.asIdeal
  have : CharP (𝓞 K ⧸ v.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 hv)
  constructor
  · intro h x
    obtain ⟨n, hn⟩ := exists_int hp h x
    rw [← Ideal.Quotient.eq] at hn ⊢
    rw [map_pow, hn, map_intCast]
    exact map_intCast (frobenius _ p) n
  · intro h
    rw [norm_eq_card, ← Subfield.card_bot (𝓞 K ⧸ v.asIdeal) p]
    refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun x => ?_)).symm
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Subfield.mem_bot_iff_pow_eq_self _ p).2 (by simpa using Ideal.Quotient.eq.2 (h x))

end

lemma isGalois : IsGalois ℚ Qbar :=
  have h (F : Type) [Field F] [CharZero F] : IsGalois F (AlgebraicClosure F) := inferInstance
  h ℚ

attribute [local instance] isGalois

lemma isOpen_stabilizer (x : 𝓞 Qbar) : IsOpen (MulAction.stabilizer AbsoluteGaloisRat x : Set AbsoluteGaloisRat) := by
  convert stabilizer_isOpen_of_isIntegral (K := ℚ) (x : Qbar) using 1
  ext g
  exact RingOfIntegers.ext_iff

lemma isLocallyConstant_smul (x : 𝓞 Qbar) : IsLocallyConstant fun g : AbsoluteGaloisRat => g • x := by
  let _ : TopologicalSpace (𝓞 Qbar) := ⊥
  have : DiscreteTopology (𝓞 Qbar) := ⟨rfl⟩
  have := continuousSMul_iff_stabilizer_isOpen.2 isOpen_stabilizer
  exact (IsLocallyConstant.iff_continuous _).2 (continuous_id.smul continuous_const)

lemma transitive {p : ℕ} (hp : p.Prime) (𝔓 𝔔 : Ideal (𝓞 Qbar)) [𝔓.IsPrime] [𝔔.IsPrime] (h : (p : 𝓞 Qbar) ∈ 𝔓)
    (h' : (p : 𝓞 Qbar) ∈ 𝔔) : ∃ g : AbsoluteGaloisRat, ∀ x, g • x ∈ 𝔓 ↔ x ∈ 𝔔 := by
  let _ : TopologicalSpace (𝓞 Qbar) := ⊥
  have : DiscreteTopology (𝓞 Qbar) := ⟨rfl⟩
  have := continuousSMul_iff_stabilizer_isOpen.2 isOpen_stabilizer
  have : Algebra.IsInvariant ℤ (𝓞 Qbar) AbsoluteGaloisRat := ⟨fun x hx => by
    obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x : Qbar)).2 fun g => RingOfIntegers.ext_iff.1 (hx g)
    have hi : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := Qbar)).1 (hq ▸ x.2)
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    exact ⟨n, RingOfIntegers.ext (by simpa using hq)⟩⟩
  have hu (I : Ideal (𝓞 Qbar)) [I.IsPrime] (hI : (p : 𝓞 Qbar) ∈ I) : Ideal.span {(p : ℤ)} = I.under ℤ :=
    (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible).eq_of_le Ideal.IsPrime.ne_top'
      (by simpa [Ideal.span_le] using hI)
  obtain ⟨g, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := ℤ) (G := AbsoluteGaloisRat) 𝔔 𝔓 ((hu 𝔔 h').symm.trans (hu 𝔓 h))
  exact ⟨g, fun x => Ideal.smul_mem_pointwise_smul_iff⟩

section
variable (k : IntermediateField ℚ Qbar) (𝔓 : Ideal (𝓞 Qbar))

def red (g : AbsoluteGaloisRat) : 𝓞 Qbar →+* 𝓞 Qbar ⧸ 𝔓 := (Ideal.Quotient.mk 𝔓).comp (MulSemiringAction.toRingHom AbsoluteGaloisRat _ g)

lemma red_apply (g : AbsoluteGaloisRat) (x : 𝓞 Qbar) : red 𝔓 g x = Ideal.Quotient.mk 𝔓 (g • x) := rfl

def redOn (g : AbsoluteGaloisRat) : 𝓞 k →+* 𝓞 Qbar ⧸ 𝔓 := (red 𝔓 g).comp (algebraMap _ _)

lemma redOn_apply (g : AbsoluteGaloisRat) (x : 𝓞 k) : redOn k 𝔓 g x = Ideal.Quotient.mk 𝔓 (g • algebraMap _ (𝓞 Qbar) x) := rfl

variable [NumberField k] [𝔓.IsPrime] {p : ℕ}

lemma redOn_eq_iff (hu : (ofSub k).Unram p) (hp : (p : 𝓞 Qbar) ∈ 𝔓) (g g' : AbsoluteGaloisRat) :
    redOn k 𝔓 g = redOn k 𝔓 g' ↔ g⁻¹ * g' ∈ k.fixingSubgroup := by
  constructor
  · intro he
    have : CompactSpace k.fixingSubgroup := isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed k).isCompact
    obtain ⟨h, hh⟩ := exists_smul (G := k.fixingSubgroup)
      (fun x : 𝓞 Qbar => (isLocallyConstant_smul x).comp_continuous continuous_subtype_val) (red 𝔓 g) (red 𝔓 g') fun x hx => by
        have hk : (x : Qbar) ∈ k := (InfiniteGalois.fixedField_fixingSubgroup k).le fun h => RingOfIntegers.ext_iff.1 (hx h)
        exact RingHom.congr_fun he ⟨⟨x, hk⟩, (isIntegral_algebraMap_iff (B := Qbar)).1 x.2⟩
    have hi : (g * h.1)⁻¹ * g' ∈ k.fixingSubgroup := by
      refine hu _ ⟨RingHom.ker (red 𝔓 (g * h.1)), RingHom.ker_isPrime _, ?_, fun x => ?_⟩
      · simpa using Ideal.Quotient.eq_zero_iff_mem.2 hp
      · rw [RingHom.mem_ker, map_sub, sub_eq_zero, red_apply, red_apply, smul_smul, mul_inv_cancel_left, mul_smul]
        exact hh x
    simpa [mul_assoc] using mul_mem h.2 hi
  · intro h
    refine RingHom.ext fun x => ?_
    have hx : (g⁻¹ * g') • algebraMap _ (𝓞 Qbar) x = algebraMap _ (𝓞 Qbar) x := RingOfIntegers.ext (h (x : k))
    rw [mul_smul, inv_smul_eq_iff] at hx
    rw [redOn_apply, redOn_apply, hx]

end

end InducedCharacter

open InducedCharacter in
theorem induced_frobenius (hs : St_sub_facts) : St_induced_frobenius := by
  rintro k _ A _ p τ f a hp hu ⟨𝔓, h𝔓, hp𝔓, hτ⟩ hf
  have hpk (g : AbsoluteGaloisRat) : (p : 𝓞 k) ∈ RingHom.ker (redOn k 𝔓 g) := by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hp𝔓
  let v (g : AbsoluteGaloisRat) : Place k := ⟨RingHom.ker (redOn k 𝔓 g), RingHom.ker_isPrime _, fun h => hp.ne_zero (by simpa [h] using hpk g)⟩
  have hv (g x) : x ∈ (v g).asIdeal ↔ redOn k 𝔓 g x = 0 := Iff.rfl
  have hpow (g x) : red 𝔓 (τ * g) x = red 𝔓 g x ^ p := by
    rw [red_apply, red_apply, mul_smul, ← map_pow]
    exact Ideal.Quotient.eq.2 (hτ _)
  have hfix (g : AbsoluteGaloisRat) : g⁻¹ * τ * g ∈ k.fixingSubgroup ↔ norm (v g) = p := by
    rw [mul_assoc, ← redOn_eq_iff k 𝔓 hu hp𝔓, norm_eq_iff (v := v g) hp (hpk g), RingHom.ext_iff]
    refine forall_congr' fun x => ?_
    rw [hv, map_sub, map_pow, sub_eq_zero, eq_comm]
    exact Eq.congr_left (hpow g _)
  have hbij : Set.BijOn (fun x : AbsoluteGaloisRat ⧸ k.fixingSubgroup => v x.out) {x | norm (v x.out) = p} {w | norm w = p} := by
    refine ⟨fun _ hx => hx, fun x hx y _ (hxy : v x.out = v y.out) => ?_, fun w (hw : norm w = p) => ?_⟩
    · rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq, ← redOn_eq_iff k 𝔓 hu hp𝔓]
      refine RingHom.ext fun z => ?_
      obtain ⟨n, hn⟩ := exists_int hp hx z
      have hn' : z - n ∈ (v y.out).asIdeal := hxy ▸ hn
      rw [hv, map_sub, map_intCast, sub_eq_zero] at hn hn'
      rw [hn, hn']
    · obtain ⟨_, 𝔔, h𝔔, hl, -⟩ := (hs k).frob w
      have hm := Ideal.mem_of_liesOver 𝔔 w.asIdeal
      obtain ⟨g, hg⟩ := transitive hp 𝔓 𝔔 hp𝔓 (by simpa [hw] using (hm _).1 (liesOver_norm w))
      have he : v (g : AbsoluteGaloisRat ⧸ k.fixingSubgroup).out = w := by
        ext x
        rw [hv, (redOn_eq_iff k 𝔓 hu hp𝔓 _ g).2 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)), redOn_apply,
          Ideal.Quotient.eq_zero_iff_mem, hg, hm]
      exact ⟨g, (congrArg norm he).trans hw, he⟩
  rw [← finsum_mem_eq_of_bijOn (f := fun x : AbsoluteGaloisRat ⧸ k.fixingSubgroup => a (v x.out)) _ hbij fun _ _ => rfl]
  refine finsum_congr fun x => ?_
  by_cases h : x.out⁻¹ * τ * x.out ∈ k.fixingSubgroup
  · have hn := (hfix _).1 h
    rw [dite_eq_left h, hf (v x.out) _ (hpk _)]
    · simp [hn]
    · refine ⟨RingHom.ker (red 𝔓 x.out), RingHom.ker_isPrime _, ⟨rfl⟩, fun z => ?_⟩
      rw [RingHom.mem_ker, map_sub, map_pow, sub_eq_zero, hn, ← hpow, red_apply, red_apply, smul_smul]
      simp only [mul_assoc, mul_inv_cancel_left]
  · rw [dite_eq_right h]
    simp [(hfix _).not.1 h]

namespace InducedCharacter

lemma sum_embeddings {E : Type} [Field E] [NumberField E] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (x : 𝓞 E) :
    ∑ μ : E →+* L, μ x = (Algebra.trace ℤ (𝓞 E) x : ℤ) := by
  have h := trace_eq_sum_embeddings (K := ℚ) L (x := (x : E))
  rw [← Algebra.coe_trace_int, map_intCast] at h
  rw [h]
  exact Fintype.sum_equiv (RingHom.equivRatAlgHom E L) _ _ fun _ => rfl

lemma iso_of_constituent {K : Type} [Field K] [NumberField K] {ℓ d e : ℕ} [Fact ℓ.Prime] {U : Rep K ℓ d} {T : Rep K ℓ e}
    (hU : U.IsIrreducible) (hT : T.IsConstituent U) : Iso U.mat T.mat := by
  obtain ⟨hT, V, π, hπ⟩ := hT
  have : Nonempty (Fin e) := ⟨⟨0, hT.1⟩⟩
  have ho := hπ.onto
  obtain rfl | rfl := hU.2 V hπ.stable
  · simp at ho
  have hc (σ x) := hπ.comm σ x trivial
  obtain hk | hk := hU.2 (LinearMap.ker π) fun σ x (hx : π x = 0) => by simp [hc, hx]
  · exact ⟨.ofBijective π ⟨LinearMap.ker_eq_bot.1 hk, LinearMap.range_eq_top.1 (by simpa using ho)⟩, hc⟩
  · simp [LinearMap.ker_eq_top.1 hk] at ho

end InducedCharacter

open InducedCharacter in
theorem coefficients (hpl : St_places) (hse : St_series_facts) (hpu : St_purity) (hiso : St_iso_charpoly) : St_coefficients := by
  intro K _ _ ℓ _ E _ _ m r a θ C hd n ρ hρ
  have S := hse K ℓ
  obtain ⟨htr, hcon⟩ := S.of_directSum r ρ hρ
  have hθ : ρ.HasExponent θ := by
    refine ⟨Fintype.card (E →+* ℂ) * C, (hpl K).mono ?_ hd⟩
    rintro v ⟨h₁, h₂⟩ σ hσ
    refine ⟨Algebra.trace ℤ (𝓞 E) (a v), ?_, ?_⟩
    · rw [(htr σ).2.1, ← sum_embeddings]
      exact Finset.sum_congr rfl fun μ _ => h₁ μ σ hσ
    · rw [← Complex.norm_intCast, ← sum_embeddings]
      refine (norm_sum_le_of_le _ fun τ _ => h₂ τ).trans ?_
      simp [mul_assoc]
  refine ⟨hθ, fun μ d U hU => ?_⟩
  have hUρ : U.IsConstituent ρ := (hcon U).2 ⟨μ, hU⟩
  obtain ⟨c⟩ := S.series ρ
  obtain ⟨w, hw⟩ := hpu K ℓ n ρ ⟨θ, hθ⟩ c
  obtain ⟨i, hi⟩ := (S.constituent ρ c U).1 hUρ
  have hwU : ρ.HasWeight U (w i) := fun v σ hv hσ => by
    rw [((hiso _ _ _ _ U.mat (c.factor i).mat hi).2.1 σ).1]
    exact hw.weight i v σ hv hσ
  refine ⟨hUρ, w i, hwU, fun e T hT => ?_⟩
  have h := (hiso _ _ _ _ _ _ (iso_of_constituent hU.1 hT)).2.1
  obtain ⟨-, b, B, hB⟩ := (S.constituent_iff ρ U).1 hUρ
  refine ⟨(S.constituent_iff ρ T).2 ⟨hT.1, b, B, fun σ => by rw [hB, (h σ).2]⟩, fun v σ hv hσ => ?_⟩
  rw [← (h σ).1]
  exact hwU v σ hv hσ

end MainClauses.IntegralRep
