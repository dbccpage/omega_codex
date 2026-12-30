import Gln.Results.Clauses.AbelianVarieties.Statements.InfinitePlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open NumberField IsDedekindDomain Filter
open scoped ComplexConjugate Classical

namespace HeckeCharacterProductFormula
variable {K : Type} [Field K] [NumberField K]

lemma prod_embeddings (f : (K →+* ℂ) → ℂ) : ∏ τ, f τ =
    ∏ w : InfinitePlace K, if w.IsReal then f w.embedding else f w.embedding * f (ComplexEmbedding.conjugate w.embedding) := by
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk f]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h : (Finset.univ.filter fun φ : K →+* ℂ => InfinitePlace.mk φ = w) = {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    conv_lhs => rw [← InfinitePlace.mk_embedding w, InfinitePlace.mk_eq_iff, ComplexEmbedding.conjugate, star_involutive.eq_iff]
  rw [h]
  split_ifs with hw
  · rw [ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw), Finset.pair_eq_singleton, Finset.prod_singleton]
  · refine Finset.prod_pair ?_
    rwa [Ne, eq_comm, ← ComplexEmbedding.isReal_iff, ← InfinitePlace.isReal_iff]

lemma local_value (v : Place K) (χ : (v.adicCompletion K)ˣ →* ℂ) (a : ℂ)
    (h : ∀ t : (v.adicCompletion K)ˣ, Valued.v t.val = WithZero.exp (-1 : ℤ) → χ t = a) (m : ℕ) (t : (v.adicCompletion K)ˣ)
    (ht : Valued.v t.val = WithZero.exp (-(m : ℤ))) : χ t = a ^ m := by
  obtain ⟨p, hp⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K v (WithZero.exp (-1 : ℤ))
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp
    exact WithZero.exp_ne_zero hp.symm
  set π : (v.adicCompletion K)ˣ := Units.mk0 p hp0 with hπ
  have h1 : χ π = a := h π hp
  have ha : a ≠ 0 := by
    rw [← h1]
    exact ((Group.isUnit π).map χ).ne_zero
  have h2 : χ (t * (π ^ m)⁻¹ * π) = a := by
    apply h
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_mul, map_inv₀, map_pow, hπ, Units.val_mk0, hp, ht]
    rw [← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_add]
    congr 1
    simp
  rw [map_mul, h1] at h2
  have h3 : χ (t * (π ^ m)⁻¹) = 1 := mul_right_cancel₀ ha (by rw [h2, one_mul])
  calc χ t = χ (t * (π ^ m)⁻¹ * π ^ m) := by rw [inv_mul_cancel_right]
    _ = a ^ m := by rw [map_mul, h3, one_mul, map_pow, h1]

def ofInfinite : InfiniteAdeleRing K →* AdeleRing (𝓞 K) K := MonoidHom.inl (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)

lemma snd_mul (a b : AdeleRing (𝓞 K) K) (w : Place K) : (a * b).2 w = a.2 w * b.2 w := rfl
lemma fst_mul (a b : AdeleRing (𝓞 K) K) : (a * b).1 = a.1 * b.1 := rfl

lemma ofAdic_same (v : Place K) (t : v.adicCompletion K) : (AdeleRing.ofAdicCompletion (𝓞 K) K v t).2 v = t :=
  RestrictedProduct.mulSingle_eq_same (fun w : Place K => w.adicCompletionIntegers K) v t

lemma ofAdic_ne (v w : Place K) (t : v.adicCompletion K) (h : w ≠ v) : (AdeleRing.ofAdicCompletion (𝓞 K) K v t).2 w = 1 :=
  RestrictedProduct.mulSingle_eq_of_ne (fun w : Place K => w.adicCompletionIntegers K) t h

lemma split (y : Kˣ) (v : Place K) : ∃ z : (AdeleRing (𝓞 K) K)ˣ,
    Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom y =
      Units.map ofInfinite (Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom y) *
        IdeleGroup.ofAdicCompletion (𝓞 K) K v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom y) * z ∧
    z.val.1 = 1 ∧ z.val.2 v = 1 ∧ ∀ w, w ≠ v → z.val.2 w = algebraMap K (w.adicCompletion K) y := by
  set A := Units.map ofInfinite (Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom y)
  set B := IdeleGroup.ofAdicCompletion (𝓞 K) K v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom y)
  set Y := Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom y
  obtain ⟨z, hz⟩ : ∃ z, Y = A * B * z := ⟨(A * B)⁻¹ * Y, by rw [mul_inv_cancel_left]⟩
  have hv : Y.val = A.val * B.val * z.val := by rw [hz]; rfl
  refine ⟨z, hz, ?_, ?_, fun w hw => ?_⟩
  · have h1 : algebraMap K (InfiniteAdeleRing K) y = algebraMap K (InfiniteAdeleRing K) y * 1 * z.val.1 := congrArg Prod.fst hv
    rw [mul_one] at h1
    exact ((y.isUnit.map (algebraMap K (InfiniteAdeleRing K))).mul_eq_left).mp h1.symm
  · have h1 : algebraMap K (v.adicCompletion K) y = 1 * B.val.2 v * z.val.2 v := congrArg (fun a : AdeleRing (𝓞 K) K => a.2 v) hv
    have h2 : B.val.2 v = algebraMap K (v.adicCompletion K) y := ofAdic_same v _
    rw [h2, one_mul] at h1
    exact ((y.isUnit.map (algebraMap K (v.adicCompletion K))).mul_eq_left).mp h1.symm
  · have h1 : algebraMap K (w.adicCompletion K) y = 1 * B.val.2 w * z.val.2 w := congrArg (fun a : AdeleRing (𝓞 K) K => a.2 w) hv
    have h2 : B.val.2 w = 1 := ofAdic_ne v w _ hw
    rw [h2, one_mul, one_mul] at h1
    exact h1.symm

lemma infinite_value {ω : (AdeleRing (𝓞 K) K)ˣ →* ℂ} {a : Place K → ℂ} {n : ℕ} {k : (K →+* ℂ) → ℕ}
    (H : HeckeCharacter ω a (fun τ => (n : ℂ) / 2 - (k τ : ℂ))) (x : Kˣ) :
    (ω (Units.map ofInfinite (Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom (x ^ 2))) *
      (∏ τ : K →+* ℂ, τ x ^ k τ) ^ 2) ^ 2 = ((∏ τ : K →+* ℂ, τ x) ^ 2) ^ n := by
  have hne : ∀ τ : K →+* ℂ, τ x ^ 2 ≠ 0 := fun τ => pow_ne_zero _ ((map_ne_zero τ).mpr x.ne_zero)
  rw [H.infinite _ (fun w => Complex.log (w.embedding x ^ 2)) rfl ?_ ?_]
  · rw [Complex.exp_sum, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow, prod_embeddings, prod_embeddings,
      ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ => ?_
    have key : ∀ (L u : ℂ) (m : ℕ), Complex.exp L = u ^ 2 → (Complex.exp (((n : ℂ) / 2 - m) * L) * (u ^ m) ^ 2) ^ 2 = (u ^ 2) ^ n := by
      intro L u m h
      rw [← pow_mul, mul_comm m 2, pow_mul, ← h, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e1 := Complex.exp_log (hne w.embedding)
    have e2 : Complex.exp (conj (Complex.log (w.embedding x ^ 2))) = ComplexEmbedding.conjugate w.embedding x ^ 2 := by
      rw [Complex.exp_conj, e1, map_pow, ComplexEmbedding.conjugate_coe_eq]
    split_ifs with hw
    · exact key _ _ _ e1
    · rw [Complex.exp_add, ← key _ _ (k w.embedding) e1, ← key _ _ (k (ComplexEmbedding.conjugate w.embedding)) e2]
      ring
  · intro w hw
    have hr : w.embedding x = ((w.embedding x).re : ℂ) := by
      refine (Complex.conj_eq_iff_re.mp ?_).symm
      rw [← ComplexEmbedding.conjugate_coe_eq, ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw)]
    rw [Complex.log_im, hr, ← Complex.ofReal_pow]
    exact Complex.arg_ofReal_of_nonneg (sq_nonneg _)
  · intro w
    rw [Complex.exp_log (hne w.embedding), ← map_pow]
    exact InfinitePlace.Completion.extensionEmbedding_coe w _

lemma norm_sq (v : Place K) (x : 𝓞 K) (h : ℕ) (hx : Ideal.span {x} = v.asIdeal ^ h) :
    (∏ τ : K →+* ℂ, τ x) ^ 2 = (ResidueFieldCard₂ v : ℂ) ^ (2 * h) := by
  have h1 : (Algebra.norm ℤ x).natAbs = ResidueFieldCard₂ v ^ h := by rw [← Ideal.absNorm_span_singleton, hx, map_pow, ResidueFieldCard₂]
  have h2 : (Algebra.norm ℤ x) ^ 2 = (ResidueFieldCard₂ v : ℤ) ^ (2 * h) := by
    rw [← Int.natAbs_sq, h1]; push_cast; ring
  have h3 : ∏ τ : K →+* ℂ, τ x = ((Algebra.norm ℤ x : ℤ) : ℂ) := by
    rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => f x) (fun φ => φ x) fun _ => by simp [RingHom.equivRatAlgHom_apply],
      ← Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K), ← Algebra.coe_norm_int]
    simp
  rw [h3]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h2

end HeckeCharacterProductFormula
open HeckeCharacterProductFormula

theorem product_formula (h₁ : St_unit_ideles) : St_product_formula := by
  intro K _ _ ω α n k hn H
  filter_upwards [hn, H.finite] with v hcard hv x h hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero] at hx
    exact pow_ne_zero h v.ne_bot hx.symm
  set X : Kˣ := Units.mk0 (x : K) (by exact_mod_cast hx0) with hX
  obtain ⟨z, hz, hz1, hzv, hzw⟩ := split (X ^ 2) v
  obtain ⟨M, hM, hzM⟩ := h₁ K ω (x ^ 2) z H.cont hz1 fun w => by
    by_cases hw : w = v
    · exact Or.inl (hw ▸ hzv)
    · refine Or.inr ⟨by rw [hzw w hw]; simp [hX], fun hm => hw ?_⟩
      have h1 : v.asIdeal ^ h ≤ w.asIdeal := by
        rw [← hx, Ideal.span_singleton_le_iff_mem]
        exact w.isPrime.mem_of_pow_mem 2 hm
      have := w.isPrime
      exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le h1)).symm
  have hloc : ω (IdeleGroup.ofAdicCompletion (𝓞 K) K v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom (X ^ 2))) =
      (α v).prod ^ (2 * h) := by
    refine local_value v (ω.comp (IdeleGroup.ofAdicCompletion (𝓞 K) K v)) _ (fun t ht => ?_) _ _ ?_
    · refine hv _ rfl (fun w hw => ofAdic_ne v w _ hw) ?_
      have : (IdeleGroup.ofAdicCompletion (𝓞 K) K v t).val.2 v = t.val := ofAdic_same v _
      rw [this, ht]
    · have h1 : Valued.v (algebraMap K (v.adicCompletion K) (x : K)) = WithZero.exp (-(h : ℤ)) := by
        refine (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (x : K)).trans ?_
        rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx0, hx,
          multiplicity_pow_self_of_prime v.prime]
      rw [map_pow, Units.val_pow_eq_pow_val, map_pow]
      refine (congrArg (· ^ 2) h1).trans ?_
      rw [← WithZero.exp_nsmul]
      congr 1
      simp
  have hinf := infinite_value H X
  have hp := H.principal (X ^ 2)
  rw [hz, map_mul, map_mul, hloc] at hp
  rw [show (∏ τ : K →+* ℂ, τ X) = ∏ τ : K →+* ℂ, τ x from rfl, norm_sq v x h hx,
    show (∏ τ : K →+* ℂ, τ X ^ k τ) = ∏ τ : K →+* ℂ, τ x ^ k τ from rfl] at hinf
  refine ⟨4 * M, by omega, ?_⟩
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard, Multiset.map_id']
  generalize ω (Units.map ofInfinite (Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom (X ^ 2))) = I at hinf hp
  generalize (∏ τ : K →+* ℂ, τ x ^ k τ) = P at hinf ⊢
  generalize (α v).prod = a at hp ⊢
  have hs : (ResidueFieldCard₂ v : ℂ) = (√(ResidueFieldCard₂ v : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [hs] at hinf
  generalize (√(ResidueFieldCard₂ v : ℝ) : ℂ) = s at hinf ⊢
  have hp' : (I * a ^ (2 * h)) ^ M = 1 := by rw [← one_pow M, ← hp, mul_pow (I * a ^ (2 * h)), hzM, mul_one]
  calc (s ^ n * a) ^ (h * (4 * M)) = (((s ^ 2) ^ (2 * h)) ^ n) ^ M * (a ^ (2 * h)) ^ (2 * M) := by ring
    _ = ((I * a ^ (2 * h)) ^ M) ^ 2 * P ^ (4 * M) := by rw [← hinf]; ring
    _ = P ^ (4 * M) := by rw [hp', one_pow, one_mul]

end MainClauses.AbelianCuspForms
