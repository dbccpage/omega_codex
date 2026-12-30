import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.PowerBases
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.FFinite
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocalRings

noncomputable section
namespace RamanujanBound
open Finset Module IsLocalRing
variable {R S : Type*} [CommRing R] [CommRing S] {p d : ℕ} {ι : Type*} [Fintype ι]

theorem smallMonomial_cons (x : R) (v : Fin d → R) (α : Fin (d + 1) → Fin p) :
    smallMonomial (Fin.cons x v) α = x ^ (α 0 : ℕ) * smallMonomial v (Fin.tail α) := by
  simp [smallMonomial, Fin.prod_univ_succ, Fin.tail]

private theorem nakayama {f : R →+* S} (F : f.Finite) {x : R} (hx : x ∈ (⊥ : Ideal R).jacobson) {e : ι → S}
    (h : ∀ b, ∃ (c : ι → R) (b' : S), ∑ i, f (c i) * e i + f x * b' = b) (b : S) : ∃ c : ι → R, ∑ i, f (c i) * e i = b := by
  algebraize [f]
  refine (Submodule.mem_span_range_iff_exists_fun R).1 (Submodule.le_of_le_smul_of_le_jacobson_bot (N' := ⊤) Finite.fg_top
    ((Ideal.span_singleton_le_iff_mem _).2 hx) (fun b _ => ?_) trivial)
  obtain ⟨c, b', rfl⟩ := h b
  exact Submodule.add_mem_sup ((Submodule.mem_span_range_iff_exists_fun R).2 ⟨c, rfl⟩)
    (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) trivial)

variable [hp : Fact p.Prime]

open IntermediateField Polynomial in
private theorem exists_basis (F K : Type) [Field F] [Field K] [Algebra F K] [CharDvd K p] [FiniteDimensional F K]
    (h : ∀ y : K, ∃ a, algebraMap F K a = y ^ p) : ∃ (d : ℕ) (v : Fin d → K) (b : Basis (Fin d → Fin p) F K), ⇑b = smallMonomial v := by
  induction hn : finrank F K using Nat.strong_induction_on generalizing F with | _ n ih
  by_cases! H : ∀ y : K, ∃ a, algebraMap F K a = y
  · exact ⟨0, 0, (Basis.singleton _ F).map (.ofBijective (Algebra.linearMap F K) ⟨(algebraMap F K).injective, H⟩), 
      by ext; rw [Basis.map_apply, Basis.singleton_apply]; exact map_one (algebraMap F K)⟩
  obtain ⟨y, hy⟩ := H
  obtain ⟨a, ha⟩ := h y
  let B := adjoin.powerBasis (IsIntegral.of_finite F y)
  have dim : B.dim = p := by
    rw [adjoin.powerBasis_dim, ← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp.out (a := a) ?_) (by simp [ha])
      (monic_X_pow_sub_C a hp.out.ne_zero), natDegree_X_pow_sub_C]
    exact fun b e => hy b ((frob K p 1).injective (by simp [← ha, ← e]))
  obtain ⟨d, v, b, hb⟩ := ih (finrank F⟮y⟯ K)
    (by rw [← hn, ← finrank_mul_finrank F F⟮y⟯ K, B.finrank, dim]; exact lt_mul_left finrank_pos hp.out.one_lt) F⟮y⟯
    (fun z => (h z).elim fun a e => ⟨algebraMap F _ a, e⟩) rfl
  exact ⟨d + 1, Fin.cons y v, ((B.basis.reindex (finCongr dim)).smulTower b).reindex (Fin.consEquiv fun _ => Fin p),
    by ext; simp [smallMonomial_cons, hb, Algebra.smul_def, B]⟩

variable (p) in
theorem exists_pBasis_of_field (K : Type) [Field K] [CharDvd K p] [h : FFinite K p] : ∃ (d : ℕ) (v : Fin d → K), IsPBasis p v := by
  let F := (AddPow.hom K p).fieldRange
  let σ : K ≃+* F := (AddPow.hom K p).rangeRestrictFieldEquiv
  have : FiniteDimensional F K := by
    obtain ⟨n, e, h⟩ := h.out
    exact .of_surjective (Fintype.linearCombination F e) fun a => (h a).elim fun c H => ⟨σ ∘ c, H⟩
  obtain ⟨d, v, b, hb⟩ := exists_basis (p := p) F K fun y => ⟨σ y, rfl⟩
  refine ⟨d, v, ?_⟩
  unfold IsPBasis IsFrobBasis
  convert b.equivFun.symm.bijective.comp σ.bijective.comp_left
  simp only [Function.comp, Basis.equivFun_symm_apply, hb]
  rfl

theorem IsFrobBasis.of_quotient [IsNoetherianRing R] [CharDvd R p] [FFinite R p] {x : R} (hx : x ∈ (⊥ : Ideal R).jacobson) (r : IsRegular x)
    {e : ι → R} (h : IsFrobBasis p fun i => Ideal.Quotient.mk (.span {x}) (e i)) : IsFrobBasis p fun i : Fin p × ι => x ^ (i.1 : ℕ) * e i.2 := by
  obtain ⟨ind, span⟩ := isFrobBasis_iff.1 h
  have split (c : Fin p × ι → R) : ∑ i, c i ^ p * (x ^ (i.1 : ℕ) * e i.2) = ∑ j : Fin p, x ^ (j : ℕ) * ∑ i, c (j, i) ^ p * e i := by
    simp [Fintype.sum_prod_type, mul_sum, mul_left_comm]
  refine isFrobBasis_iff.2 ⟨?_, ?_⟩
  · let φ := frobComb p fun i : Fin p × ι => x ^ (i.1 : ℕ) * e i.2
    refine (LinearMap.ker_eq_bot' (f := φ)).1 (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _) (fun c z => ?_)
      ((Ideal.span_singleton_le_iff_mem _).2 hx))
    have (j : Fin p) : ∀ i, x ∣ c (j, i) := by
      induction j using WellFoundedLT.induction with | _ j ih
      have : x ∣ ∑ i, c (j, i) ^ p * e i := by
        have z := (split c).symm.trans z
        rw [← add_sum_erase _ _ (mem_univ j), add_eq_zero_iff_eq_neg] at z
        rw [← (r.pow j).left.dvd_cancel_left, z, dvd_neg, ← pow_succ]
        refine dvd_sum fun l n => ?_
        rcases (ne_of_mem_erase n).lt_or_gt with H | H
        · exact .mul_left (dvd_sum fun i _ => (pow_dvd_pow_of_dvd_of_le (ih l H i) j.2).mul_right _) _
        · exact (pow_dvd_pow x H).mul_right _
      simp only [← Ideal.Quotient.eq_zero_iff_dvd] at this ⊢
      exact congrFun (ind _ (by simpa using this))
    choose b hb using fun i : Fin p × ι => this i.1 i.2
    obtain rfl : c = x • b := funext hb
    refine Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) ((r.pow p).left.mul_left_eq_zero_iff.1 ?_)
    exact (φ.map_smulₛₗ x b).symm.trans z
  · have (n : ℕ) (b : R) : ∃ (c : Fin n → ι → R) (b' : R), ∑ j : Fin n, x ^ (j : ℕ) * ∑ i, c j i ^ p * e i + x ^ n * b' = b := by
      induction n with
      | zero => exact ⟨0, b, by simp⟩
      | succ n ih =>
        obtain ⟨c, a, rfl⟩ := ih
        obtain ⟨d, hd⟩ := span a
        obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left d
        obtain ⟨b, hb⟩ : x ∣ a - ∑ i, d i ^ p * e i := by simpa [← Ideal.Quotient.eq_zero_iff_dvd, sub_eq_zero] using hd.symm
        refine ⟨Fin.snoc c d, b, ?_⟩
        simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
        linear_combination -x ^ n * hb
    simpa using nakayama (FFinite.finite R p 1) hx (e := fun i : Fin p × ι => x ^ (i.1 : ℕ) * e i.2) fun b =>
      let ⟨c, b', H⟩ := this p b
      ⟨c.uncurry, b', by simpa [split] using H⟩

theorem IsPBasis.cons [IsNoetherianRing R] [CharDvd R p] [FFinite R p] {x : R} (hx : x ∈ (⊥ : Ideal R).jacobson) (r : IsRegular x)
    {v : Fin d → R} (h : IsPBasis p fun i => Ideal.Quotient.mk (.span {x}) (v i)) : IsPBasis p (Fin.cons x v : _ → R) :=
  (IsFrobBasis.of_quotient (e := smallMonomial (Q := p) v) hx r (by simpa only [map_smallMonomial] using h)).reindex
    (Fin.consEquiv fun _ => Fin p).symm fun α => (smallMonomial_cons x v α).symm

variable (p) in
theorem exists_pBasis (R : Type) [CommRing R] [IsRegularLocalRing R] [CharDvd R p] [FFinite R p] : ∃ (d : ℕ) (v : Fin d → R), IsPBasis p v := by
  induction hn : (maximalIdeal R).spanFinrank using Nat.strong_induction_on generalizing R with | _ n ih
  by_cases F : IsField R
  · let := F.toField
    exact exists_pBasis_of_field p R
  obtain ⟨x, m, h⟩ : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 := Set.not_subset.1 fun h => F <| isField_iff_maximalIdeal_eq.2 <|
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _) (by rwa [sq] at h) (maximalIdeal_le_jacobson _)
  have r : IsRegular x := .of_ne_zero (by rintro rfl; simp at h)
  have := RegularLocal.quotient_singleton m h
  have dim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim r.left.isSMulRegular m
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, ← IsRegularLocalRing.spanFinrank_maximalIdeal] at dim
  norm_cast at dim
  obtain ⟨d, v, hv⟩ := ih _ (by omega) (R ⧸ Ideal.span {x}) rfl
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left v
  exact ⟨_, _, IsPBasis.cons (maximalIdeal_le_jacobson _ m) r hv⟩

end RamanujanBound
