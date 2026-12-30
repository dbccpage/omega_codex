import Gln.Reciprocity.RegularWeight.GaloisCohomology.CentralExtensions.GaloisFixedElement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Consistency
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Mathlib.RingTheory.Noetherian.Nilpotent
import Gln.Reciprocity.RegularWeight.GaloisCohomology.CentralExtensions.HassePrinciple
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Reciprocity.RegularWeight.GaloisCohomology.CentralExtensions.Realisation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.Interpolation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.Scalars
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial

noncomputable section
namespace FramedDeformation.TruncatedRingLocal
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

abbrev TruncationIdeal₂ (x : OE E) (N : ℕ) : Ideal (OE E)[X] := Ideal.span {C x, X} ^ N
def mkL (x : OE E) (N : ℕ) : (OE E)[X] →+* FramedDeformation.LinearPaths.Lam (OE E) x N := Ideal.Quotient.mk _

theorem mkL_surj (x : OE E) (N : ℕ) : Function.Surjective (mkL x N) := Ideal.Quotient.mk_surjective
theorem mkL_zero {x : OE E} {N : ℕ} {a : (OE E)[X]} : mkL x N a = 0 ↔ a ∈ TruncationIdeal₂ x N :=
  Ideal.Quotient.eq_zero_iff_mem
theorem alg_eq (x : OE E) (N : ℕ) (o : OE E) :
    algebraMap (OE E) (FramedDeformation.LinearPaths.Lam (OE E) x N) o = mkL x N (C o) := rfl
theorem sVar_eq (x : OE E) (N : ℕ) : FramedDeformation.LinearPaths.sVar x N = mkL x N X := rfl

theorem barChains_pow (x : OE E) (N : ℕ) : (mkL x N (C x)) ^ N = 0 := by
  rw [← map_pow, mkL_zero]
  exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) N

theorem mk_X_pow_eq_zero (x : OE E) (N : ℕ) : (mkL x N X) ^ N = 0 := by
  rw [← map_pow, mkL_zero]
  exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) N

theorem nil_C {x : OE E} (N : ℕ) (hx : (x : Ql l) ≠ 0) {o : OE E} (ho : ‖(o : Ql l)‖ < 1) :
    IsNilpotent (mkL x N (C o)) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hx) ho
  obtain ⟨u, hu⟩ : x ∣ o ^ k := LocalLiftingRing.dvd_of_norm hx (by simpa using hk.le)
  refine ⟨k * N, ?_⟩
  rw [pow_mul, ← map_pow, ← C_pow, hu, C_mul, map_mul, mul_pow, barChains_pow, zero_mul]

theorem mk_eq_C {x : OE E} {N : ℕ} {a b : OE E} (h : x ^ N ∣ a - b) :
    mkL x N (C a) = mkL x N (C b) := by
  obtain ⟨u, hu⟩ := h
  rw [← sub_eq_zero, ← map_sub, ← C_sub, hu, C_mul, C_pow, map_mul, map_pow, barChains_pow, zero_mul]

theorem split (x : OE E) (N : ℕ) (p : (OE E)[X]) : ∃ q : (OE E)[X],
    mkL x N p = mkL x N (C (p.coeff 0)) + mkL x N X * mkL x N q := by
  obtain ⟨q, hq⟩ : X ∣ p - C (p.coeff 0) := X_dvd_iff.2 (by simp)
  refine ⟨q, ?_⟩
  rw [← map_mul, ← map_add, ← hq]
  congr 1; ring

theorem isNilpotent_mk_X_mul (x : OE E) (N : ℕ) (q : (OE E)[X]) : IsNilpotent (mkL x N X * mkL x N q) :=
  ⟨N, by rw [mul_pow, mk_X_pow_eq_zero, zero_mul]⟩

theorem unit_or_nil {x : OE E} (N : ℕ) (hx : (x : Ql l) ≠ 0) (y : FramedDeformation.LinearPaths.Lam (OE E) x N) :
    IsUnit y ∨ IsNilpotent y := by
  obtain ⟨p, rfl⟩ := mkL_surj x N y
  obtain ⟨q, he⟩ := split x N p
  rw [he]
  by_cases hc : ‖((p.coeff 0 : OE E) : Ql l)‖ < 1
  · exact Or.inr ((Commute.all _ _).isNilpotent_add (nil_C N hx hc) (isNilpotent_mk_X_mul x N q))
  · have hu : IsUnit (p.coeff 0) := LocalLiftingRing.unit_iff.2 hc
    exact Or.inl ((isNilpotent_mk_X_mul x N q).isUnit_add_left_of_commute ((hu.map C).map _) (Commute.all _ _))

theorem nontriv {x : OE E} {N : ℕ} (hx1 : ‖(x : Ql l)‖ < 1) (hN : 0 < N) :
    Nontrivial (FramedDeformation.LinearPaths.Lam (OE E) x N) := by
  refine Ideal.Quotient.nontrivial_iff.2 fun htop => ?_
  have hJ : Ideal.span {C x, X} ≤
      RingHom.ker ((Ideal.Quotient.mk (Ideal.span {x})).comp (constantCoeff (R := OE E))) := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl) <;> simp
  have h1 : (1 : (OE E)[X]) ∈ Ideal.span {C x, X} ^ N := by rw [htop]; exact Submodule.mem_top
  have h2 := hJ (Ideal.pow_le_self hN.ne' h1)
  rw [RingHom.mem_ker, map_one] at h2
  have h3 : IsUnit x := Ideal.span_singleton_eq_top.1 (Ideal.Quotient.zero_eq_one_iff.1 h2.symm)
  exact (LocalLiftingRing.unit_iff.1 h3) hx1

end FramedDeformation.TruncatedRingLocal
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial

noncomputable section
namespace FramedDeformation.TruncatedRingFinite
open FramedDeformation.TruncatedRingLocal
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem sum_eq (x : OE E) (N : ℕ) (p : (OE E)[X]) (c : ℕ → OE E) (hc : ∀ i, x ^ N ∣ p.coeff i - c i) :
    mkL x N p = ∑ i ∈ Finset.range N, mkL x N (C (c i)) * mkL x N X ^ i := by
  have hp : mkL x N p = ∑ i ∈ Finset.range (max N (p.natDegree + 1)),
      mkL x N (C (p.coeff i)) * mkL x N X ^ i := by
    conv_lhs => rw [p.as_sum_range' (max N (p.natDegree + 1)) (by omega)]
    simp only [map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  have hz : ∀ i ∈ Finset.range (max N (p.natDegree + 1)), i ∉ Finset.range N →
      mkL x N (C (c i)) * mkL x N X ^ i = 0 := fun i _ hi => by
    have hi' : N ≤ i := by simpa using hi
    rw [← Nat.add_sub_cancel' hi', pow_add, mk_X_pow_eq_zero, zero_mul, mul_zero]
  rw [hp, Finset.sum_subset (Finset.range_subset_range.2 (le_max_left _ _)) hz]
  exact Finset.sum_congr rfl fun i _ => by rw [mk_eq_C (hc i)]

theorem fin (fd : FiniteDimensional ℚ_[l] E) {x : OE E} {N : ℕ} (hx : (x : Ql l) ≠ 0) :
    Finite (FramedDeformation.LinearPaths.Lam (OE E) x N) := by
  have hxN : ((x ^ N : OE E) : Ql l) ≠ 0 := by simpa using pow_ne_zero N hx
  obtain ⟨T, hT⟩ := LocalLiftingRing.net fd (norm_pos_iff.2 hxN)
  choose t ht h using hT
  refine Finite.of_surjective (fun c : Fin N → T =>
    ∑ i : Fin N, mkL x N (C (c i : OE E)) * mkL x N X ^ (i : ℕ)) fun y => ?_
  obtain ⟨p, rfl⟩ := mkL_surj x N y
  refine ⟨fun i => ⟨t (p.coeff i), ht _⟩, ?_⟩
  rw [sum_eq x N p (fun i => t (p.coeff i)) (fun i => LocalLiftingRing.dvd_of_norm hxN (h _).le), Finset.sum_range]

theorem loc {x : OE E} {N : ℕ} (hx : (x : Ql l) ≠ 0) (hx1 : ‖(x : Ql l)‖ < 1) (hN : 0 < N) :
    IsLocalRing (FramedDeformation.LinearPaths.Lam (OE E) x N) := by
  haveI := nontriv hx1 hN
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => (unit_or_nil N hx a).imp id fun h => ?_
  simpa [sub_eq_add_neg] using h.neg.isUnit_add_left_of_commute isUnit_one (Commute.all _ _)

theorem nil_mem {x : OE E} {N : ℕ} (hx : (x : Ql l) ≠ 0) (hx1 : ‖(x : Ql l)‖ < 1) (hN : 0 < N)
    {y : FramedDeformation.LinearPaths.Lam (OE E) x N} (h : IsNilpotent y) :
    letI := loc hx hx1 hN; y ∈ maximalIdeal (FramedDeformation.LinearPaths.Lam (OE E) x N) := by
  letI := loc hx hx1 hN
  obtain ⟨k, hk⟩ := h
  exact (mem_maximalIdeal _).2 (mem_nonunits_iff.2 fun hu => (hu.pow k).ne_zero hk)

theorem isAdicComplete_of_pow_eq_bot₂ {R : Type} [CommRing R] {I : Ideal R} {k : ℕ} (hk : I ^ k = ⊥) : IsAdicComplete I R where
  toIsHausdorff := LocalLiftingRing.haus_of fun y hy => by simpa [hk] using hy k
  toIsPrecomplete := LocalLiftingRing.prec_of fun f hf => ⟨f k, fun M => ⟨max M k, le_max_left _ _, by
    have h := hf k (max M k) (le_max_right _ _)
    rw [hk, Ideal.mem_bot] at h
    rw [← neg_sub, h, neg_zero]; exact zero_mem _⟩⟩

theorem max_pow (fd : FiniteDimensional ℚ_[l] E) {x : OE E} {N : ℕ} (hx : (x : Ql l) ≠ 0)
    (hx1 : ‖(x : Ql l)‖ < 1) (hN : 0 < N) :
    letI := loc hx hx1 hN; ∃ k, maximalIdeal (FramedDeformation.LinearPaths.Lam (OE E) x N) ^ k = ⊥ := by
  letI := loc hx hx1 hN
  haveI := LocalLiftingRing.noethO fd
  have hfg := IsNoetherian.noetherian (maximalIdeal (FramedDeformation.LinearPaths.Lam (OE E) x N))
  obtain ⟨k, hk⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical hfg).2 fun y hy =>
    mem_nilradical.2 ((unit_or_nil N hx y).resolve_left (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 hy)))
  exact ⟨k, by simpa using hk⟩

def truncatedRingCNL (fd : FiniteDimensional ℚ_[l] E) (x : OE E) (N : ℕ) (hx : (x : Ql l) ≠ 0)
    (hx1 : ‖(x : Ql l)‖ < 1) (hN : 0 < N) : CompleteNoetherianLocalAlgebra E :=
  letI := loc hx hx1 hN
  haveI := LocalLiftingRing.noethO fd
  { R := FramedDeformation.LinearPaths.Lam (OE E) x N
    complete := isAdicComplete_of_pow_eq_bot₂ (max_pow fd hx hx1 hN).choose_spec
    lam := fun o ho => nil_mem hx hx1 hN (by rw [alg_eq]; exact nil_C N hx ho)
    res := fun r => by
      obtain ⟨p, rfl⟩ := mkL_surj x N r
      obtain ⟨q, he⟩ := split x N p
      exact ⟨p.coeff 0, nil_mem hx hx1 hN (by rw [he, alg_eq, add_sub_cancel_left]; exact isNilpotent_mk_X_mul x N q)⟩ }

end FramedDeformation.TruncatedRingFinite
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial

noncomputable section
namespace FramedDeformation.TruncatedRingMaps
open FramedDeformation.TruncatedRingLocal FramedDeformation.TruncatedRingFinite
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem aeval_eq_zero_of_mem_Jd (x ϖ : OE E) (N N' : ℕ) (A : Type) [CommRing A] [Algebra (OE E) A] (t : A)
    (h : ϖ ^ N' ∣ x ^ N) :
    ∀ a ∈ TruncationIdeal₂ x N, aeval (Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ N' A) (algebraMap (OE E) A x * t)) a = 0 := by
  intro a ha
  have h1 : Ideal.span {C x, X} ≤ (Ideal.span {algebraMap (OE E) (A ⧸ FramedDeformation.spanAlgebraMapPow ϖ N' A) x}).comap
      (aeval (Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ N' A) (algebraMap (OE E) A x * t))) := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.mem_comap.2 (by simp [Ideal.mem_span_singleton_self])
    · refine Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 ⟨Ideal.Quotient.mk _ t, ?_⟩)
      simp [Ideal.Quotient.algebraMap_eq]
  have h3 : algebraMap (OE E) (A ⧸ FramedDeformation.spanAlgebraMapPow ϖ N' A) x ^ N = 0 := by
    obtain ⟨v, hv⟩ := h
    rw [← map_pow, hv]
    show Ideal.Quotient.mk _ (algebraMap (OE E) A (ϖ ^ N' * v)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h4 := ((Ideal.pow_right_mono h1 N).trans (Ideal.le_comap_pow _ N)) ha
  rw [Ideal.mem_comap, Ideal.span_singleton_pow, h3, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h4
  exact h4

def jm (x ϖ : OE E) (N N' : ℕ) (A : Type) [CommRing A] [Algebra (OE E) A] (t : A)
    (h : ϖ ^ N' ∣ x ^ N) : FramedDeformation.LinearPaths.Lam (OE E) x N →ₐ[OE E] A ⧸ FramedDeformation.spanAlgebraMapPow ϖ N' A :=
  Ideal.Quotient.liftₐ _ (aeval (Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ N' A) (algebraMap (OE E) A x * t)))
    (aeval_eq_zero_of_mem_Jd x ϖ N N' A t h)

theorem jm_sVar (x ϖ : OE E) (N N' : ℕ) (A : Type) [CommRing A] [Algebra (OE E) A] (t : A)
    (h : ϖ ^ N' ∣ x ^ N) :
    jm x ϖ N N' A t h (FramedDeformation.LinearPaths.sVar x N) = Ideal.Quotient.mk _ (algebraMap (OE E) A x * t) := by
  show Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ X) = _
  exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _)

theorem spanAlgebraMapPow_le_comap {A : Type} [CommRing A] [Algebra (OE E) A] (ϖ : OE E) (N' : ℕ) (a : A →ₐ[OE E] OE E) :
    FramedDeformation.spanAlgebraMapPow ϖ N' A ≤ (FramedDeformation.spanAlgebraMapPow ϖ N' (OE E)).comap a := by
  unfold FramedDeformation.spanAlgebraMapPow
  rw [Ideal.span_le]
  rintro _ rfl
  exact Ideal.mem_comap.2 (Ideal.subset_span (by simp))

theorem ev_of {B : Type} [CommRing B] [Algebra (OE E) B] {x : OE E} {N : ℕ}
    (ψ : FramedDeformation.LinearPaths.Lam (OE E) x N →ₐ[OE E] B) {d y : FramedDeformation.LinearPaths.Lam (OE E) x N} {o : OE E} (hd : ψ d = 0)
    (h : d ∣ y - algebraMap _ _ o) : ψ y = algebraMap _ _ o := by
  obtain ⟨z, hz⟩ := h
  have := congrArg ψ hz
  rw [map_sub, AlgHom.commutes, map_mul, hd, zero_mul, sub_eq_zero] at this
  exact this

theorem key {A : Type} [CommRing A] [Algebra (OE E) A] {x ϖ : OE E} {N N' : ℕ} (t : A)
    (h : ϖ ^ N' ∣ x ^ N) (a : A →ₐ[OE E] OE E) {d y : FramedDeformation.LinearPaths.Lam (OE E) x N} {o : OE E} {s : A}
    (hd : ((Ideal.quotientMapₐ _ a (spanAlgebraMapPow_le_comap ϖ N' a)).comp (jm x ϖ N N' A t h)) d = 0)
    (hy : d ∣ y - algebraMap _ _ o) (hs : Ideal.Quotient.mk _ s = jm x ϖ N N' A t h y) :
    o - a s ∈ FramedDeformation.spanAlgebraMapPow ϖ N' (OE E) := by
  have e1 := ev_of _ hd hy
  rw [AlgHom.comp_apply, ← hs, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.algebraMap_eq] at e1
  exact Ideal.Quotient.eq.1 e1.symm

theorem psi_s {A : Type} [CommRing A] [Algebra (OE E) A] {x ϖ : OE E} {N N' : ℕ} (t : A)
    (h : ϖ ^ N' ∣ x ^ N) (a : A →ₐ[OE E] OE E) :
    ((Ideal.quotientMapₐ _ a (spanAlgebraMapPow_le_comap ϖ N' a)).comp (jm x ϖ N N' A t h)) (FramedDeformation.LinearPaths.sVar x N) =
      Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ N' (OE E)) (x * a t) := by
  rw [AlgHom.comp_apply, jm_sVar, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, map_mul, AlgHom.commutes]
  rfl

theorem psi_1 {A : Type} [CommRing A] [Algebra (OE E) A] {x ϖ : OE E} {N N' : ℕ} (t : A)
    (h : ϖ ^ N' ∣ x ^ N) (a : A →ₐ[OE E] OE E) (ha : a t = 0) :
    ((Ideal.quotientMapₐ _ a (spanAlgebraMapPow_le_comap ϖ N' a)).comp (jm x ϖ N N' A t h)) (FramedDeformation.LinearPaths.sVar x N) = 0 := by
  rw [psi_s, ha, mul_zero, map_zero]

theorem psi_0 {A : Type} [CommRing A] [Algebra (OE E) A] {x ϖ : OE E} {N N' : ℕ} (t : A)
    (h : ϖ ^ N' ∣ x ^ N) (a : A →ₐ[OE E] OE E) (ha : a t = x) :
    ((Ideal.quotientMapₐ _ a (spanAlgebraMapPow_le_comap ϖ N' a)).comp (jm x ϖ N N' A t h))
      (FramedDeformation.LinearPaths.sVar x N - algebraMap (OE E) _ x ^ 2) = 0 := by
  rw [map_sub, map_pow, AlgHom.commutes, psi_s, ha, sub_eq_zero, ← sq, Ideal.Quotient.algebraMap_eq]
  exact map_pow _ _ _

end FramedDeformation.TruncatedRingMaps
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial

noncomputable section
namespace FramedDeformation.TruncatedRingConclusion
open FramedDeformation.TruncatedRingLocal FramedDeformation.TruncatedRingFinite FramedDeformation.TruncatedRingMaps

theorem truncatedAndPowerSeriesRings : FramedDeformation.LinearPaths.TruncatedAndPowerSeriesRings₂ := by
  intro l _ E x ϖ N N' fd hx0 hx1 hN
  have hx : (x : Ql l) ≠ 0 := fun h => hx0 (Subtype.ext h)
  refine ⟨fin fd hx, fun hdvd => ?_⟩
  obtain ⟨⟨A, f, u, hA⟩, -⟩ := PolarisedDeformation.C.cop l E Empty (fun v => v.elim) 1 fd
  have hD : FramedDeformation.IsDisc A (u 0) := by
    unfold FramedDeformation.IsDisc
    convert hA using 1
    funext i; rw [Subsingleton.elim i 0]
  obtain ⟨a₀, ⟨-, h0⟩, -⟩ := hA.up (LocalLiftingRing.integersCompleteLocal E fd) (fun v => v.elim) (fun _ => x)
    fun _ => LocalLiftingRing.mem_lam.2 hx1
  obtain ⟨a₁, ⟨-, h1⟩, -⟩ := hA.up (LocalLiftingRing.integersCompleteLocal E fd) (fun v => v.elim) (fun _ => 0)
    fun _ => zero_mem _
  refine ⟨A, truncatedRingCNL fd x N hx hx1 hN, u 0, AlgEquiv.refl, jm x ϖ N N' A.R (u 0) hdvd, a₀, a₁, hD,
    h0 0, h1 0, nil_mem hx hx1 hN ⟨N, mk_X_pow_eq_zero x N⟩, fun y o s hs => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · exact key (u 0) hdvd a₁ (psi_1 (u 0) hdvd a₁ (h1 0)) hy hs
  · exact key (u 0) hdvd a₀ (psi_0 (u 0) hdvd a₀ (h0 0)) hy hs

end FramedDeformation.TruncatedRingConclusion
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.CyclotomicCharacterEstimates

theorem mem_Gal_cyc {N : ℕ} {σ : G} (h : ∀ z : Qb, z ^ N = 1 → σ z = z) : σ ∈ Gal (cyc N) := by
  have := (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ (S := {z : Qb | z ^ N = 1}) σ).2
    (fun z hz => h z hz)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 this

theorem root_of_mem {N : ℕ} {σ : G} (h : σ ∈ Gal (cyc N)) {z : Qb} (hz : z ^ N = 1) : σ z = z :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 h z (IntermediateField.subset_adjoin _ _ hz)

theorem exists_pow_act {N : ℕ} (hN : 0 < N) (a : G) : ∃ r : ℕ, ∀ z : Qb, z ^ N = 1 → a z = z ^ r := by
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 : (a ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨r, -, hr⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨r, fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, ← hr, ← pow_mul, ← pow_mul, mul_comm]

theorem comm_root {N : ℕ} (hN : 0 < N) (a b : G) {z : Qb} (hz : z ^ N = 1) : a (b z) = b (a z) := by
  obtain ⟨r, hr⟩ := exists_pow_act hN a
  obtain ⟨s, hs⟩ := exists_pow_act hN b
  rw [hs z hz, map_pow, hr z hz, hs _ (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow])]

theorem part3 (n : ℕ) (g g' : G) (hn : 0 < n) : g * g' * g⁻¹ * g'⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc n) := by
  refine mem_Gal_cyc fun z hz => ?_
  have hw : ((g⁻¹ * g'⁻¹) z) ^ n = 1 := by rw [← map_pow, hz, map_one]
  calc (g * g' * g⁻¹ * g'⁻¹) z = g (g' ((g⁻¹ * g'⁻¹) z)) := rfl
    _ = g' (g ((g⁻¹ * g'⁻¹) z)) := comm_root hn g g' hw
    _ = z := by
      show (g' * g * (g⁻¹ * g'⁻¹)) z = z
      rw [mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
      rfl

variable {l : ℕ} [Fact l.Prime]

abbrev chi (l : ℕ) [Fact l.Prime] (g : G) : ℤ_[l] :=
  ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l])

theorem eps_eq (g : G) : eps l g = algebraMap ℚ_[l] (Ql l) (chi l g : ℚ_[l]) := rfl

theorem norm_alg (z : ℤ_[l]) : ‖algebraMap ℚ_[l] (Ql l) (z : ℚ_[l])‖ = ‖z‖ := by
  rw [PadicInt.norm_def]; exact PadicAlgCl.norm_extends (p := l) _

theorem norm_sub (g : G) (z : ℤ_[l]) :
    ‖eps l g - algebraMap ℚ_[l] (Ql l) (z : ℚ_[l])‖ = ‖chi l g - z‖ := by
  rw [eps_eq, ← map_sub, ← PadicInt.coe_sub, norm_alg]

theorem norm_l : ‖(l : Ql l)‖ = (l : ℝ)⁻¹ := by
  have : (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [this]
  exact (PadicAlgCl.norm_extends (p := l) _).trans Padic.norm_p

theorem norm_l_pow (n : ℕ) : ‖(l : Ql l)‖ ^ n = (l : ℝ) ^ (-n : ℤ) := by
  rw [norm_l, inv_pow, zpow_neg, zpow_natCast]

theorem norm_eps_le (g : G) : ‖eps l g‖ ≤ 1 := by
  rw [eps_eq, norm_alg]; exact PadicInt.norm_le_one _

theorem chi_congr (n j : ℕ) (g : G) (h : ∀ ζ : Qb, ζ ^ l ^ n = 1 → g ζ = ζ ^ j) :
    chi l g - j ∈ Ideal.span {(l : ℤ_[l]) ^ n} := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ n)
  have h1 := cyclotomicCharacter.spec l g.toRingEquiv ζ hζ.pow_eq_one
  have e : ζ ^ j = ζ ^ ((chi l g).toZModPow n).val := (h ζ hζ.pow_eq_one).symm.trans h1
  have hpos : 0 < l ^ n := pow_pos (Fact.out : l.Prime).pos n
  haveI : NeZero (l ^ n) := ⟨hpos.ne'⟩
  have e2 : ζ ^ (j % l ^ n) = ζ ^ ((chi l g).toZModPow n).val := by
    rw [← pow_eq_pow_mod j hζ.pow_eq_one]; exact e
  have e3 := hζ.pow_inj (Nat.mod_lt _ hpos) (ZMod.val_lt _) e2
  have h2 : (j : ZMod (l ^ n)) = (chi l g).toZModPow n := by
    rw [← ZMod.natCast_mod j (l ^ n), e3, ZMod.natCast_zmod_val]
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, h2, sub_self]

theorem part2 (n j : ℕ) (g : G) (h : ∀ ζ : Qb, ζ ^ l ^ n = 1 → g ζ = ζ ^ j) :
    ‖eps l g - j‖ ≤ ‖(l : Ql l)‖ ^ n := by
  have hj : (j : Ql l) = algebraMap ℚ_[l] (Ql l) ((j : ℤ_[l]) : ℚ_[l]) := by simp
  rw [hj, norm_sub, norm_l_pow]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (chi_congr n j g h)

theorem part1 (n : ℕ) (g g' : G) (h : g⁻¹ * g' ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ n))) :
    ‖eps l g - eps l g'‖ ≤ ‖(l : Ql l)‖ ^ n := by
  have h1 := part2 n 1 (g⁻¹ * g') fun ζ hζ => by rw [pow_one]; exact root_of_mem h hζ
  have e : eps l g' = eps l g * eps l (g⁻¹ * g') := by rw [← GaloisComparison.eps_mul, mul_inv_cancel_left]
  have h2 : ‖1 - eps l (g⁻¹ * g')‖ ≤ ‖(l : Ql l)‖ ^ n := by rw [norm_sub_rev]; simpa using h1
  rw [e, ← mul_one_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_eps_le g)).trans h2

end FramedDeformation.CyclotomicCharacterEstimates
end
end
section

noncomputable section
namespace FramedDeformation.PadicUnitPowerEstimates
open FramedDeformation.CyclotomicCharacterEstimates
variable {l : ℕ} [Fact l.Prime]

theorem norm_prime_padicInt_eq_inv : ‖(l : ℤ_[l])‖ = (l : ℝ)⁻¹ := PadicInt.norm_p

theorem norm_prime_padicInt_pos : 0 < ‖(l : ℤ_[l])‖ := by
  rw [norm_prime_padicInt_eq_inv]; exact inv_pos.2 (by exact_mod_cast (Fact.out : l.Prime).pos)

theorem norm_prime_padicInt_lt_one : ‖(l : ℤ_[l])‖ < 1 := by
  rw [norm_prime_padicInt_eq_inv]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem dvd_iff {z : ℤ_[l]} {M : ℕ} : (l : ℤ_[l]) ^ M ∣ z ↔ ‖z‖ ≤ ‖(l : ℤ_[l])‖ ^ M := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, norm_prime_padicInt_eq_inv, inv_pow, zpow_neg,
    zpow_natCast]

theorem geom_eq (y : ℤ_[l]) (m : ℕ) : ∃ r : ℤ_[l], y ^ m - 1 = ((m : ℤ_[l]) + (y - 1) * r) * (y - 1) := by
  have h1 : (y - 1) ∣ ∑ i ∈ Finset.range m, (y ^ i - 1) :=
    Finset.dvd_sum fun i _ => by simpa using sub_dvd_pow_sub_pow y 1 i
  obtain ⟨r, hr⟩ := h1
  refine ⟨r, ?_⟩
  rw [← geom_sum_mul, ← hr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]
  ring

theorem norm_pow_sub_one_of_norm_sub_one_lt (y : ℤ_[l]) (m : ℕ) (h : ‖y - 1‖ < ‖(m : ℤ_[l])‖) :
    ‖y ^ m - 1‖ = ‖(m : ℤ_[l])‖ * ‖y - 1‖ := by
  obtain ⟨r, hr⟩ := geom_eq y m
  have h2 : ‖(y - 1) * r‖ < ‖(m : ℤ_[l])‖ := lt_of_le_of_lt (by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one r)) h
  rw [hr, norm_mul, PadicInt.norm_add_eq_max_of_ne h2.ne', max_eq_left h2.le]

theorem norm_pow_sub_one_of_norm_sub_one_le_sq (a : ℤ_[l]) (ha : ‖a - 1‖ ≤ ‖(l : ℤ_[l])‖ ^ 2) (k : ℕ) :
    ‖a ^ k - 1‖ = ‖(k : ℤ_[l])‖ * ‖a - 1‖ := by
  have hl2 : ‖(l : ℤ_[l])‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) norm_prime_padicInt_lt_one two_ne_zero
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : l ∣ k
    · obtain ⟨k₂, rfl⟩ := hk
      rcases Nat.eq_zero_or_pos k₂ with rfl | hk2
      · simp
      have hlt : k₂ < l * k₂ := lt_mul_left hk2 (Fact.out : l.Prime).one_lt
      have e := ih k₂ hlt
      have h3 : ‖a ^ k₂ - 1‖ < ‖(l : ℤ_[l])‖ := by
        rw [e]
        calc ‖(k₂ : ℤ_[l])‖ * ‖a - 1‖ ≤ 1 * ‖(l : ℤ_[l])‖ ^ 2 :=
              mul_le_mul (PadicInt.norm_le_one _) ha (norm_nonneg _) zero_le_one
          _ < ‖(l : ℤ_[l])‖ := by rw [one_mul, sq]; exact mul_lt_of_lt_one_left norm_prime_padicInt_pos norm_prime_padicInt_lt_one
      rw [pow_mul', norm_pow_sub_one_of_norm_sub_one_lt _ l h3, e, Nat.cast_mul, norm_mul, mul_assoc]
    · have h1 : ‖(k : ℤ_[l])‖ = 1 :=
        PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hk)
      rw [norm_pow_sub_one_of_norm_sub_one_lt a k (by rw [h1]; exact ha.trans_lt hl2)]

theorem exists_prime_pow_dvd_pow_sub (u b : ℤ_[l]) (w : ℕ) (hw : 2 ≤ w) (hu : ‖u - 1‖ = ‖(l : ℤ_[l])‖ ^ w)
    (hb : ‖b - 1‖ ≤ ‖(l : ℤ_[l])‖ ^ w) (M : ℕ) : ∃ m : ℕ, (l : ℤ_[l]) ^ M ∣ u ^ m - b := by
  induction M with
  | zero => exact ⟨0, by simp⟩
  | succ M ih =>
    by_cases hM : M + 1 ≤ w
    · refine ⟨0, dvd_iff.2 ?_⟩
      rw [pow_zero, norm_sub_rev]
      exact hb.trans (pow_le_pow_of_le_one (norm_nonneg _) norm_prime_padicInt_lt_one.le hM)
    · rw [not_le] at hM
      obtain ⟨m, α, hα⟩ := ih
      obtain ⟨y, hyd⟩ : ∃ y, y = u ^ (l ^ (M - w)) := ⟨_, rfl⟩
      have hy : ‖y - 1‖ = ‖(l : ℤ_[l])‖ ^ M := by
        rw [hyd, norm_pow_sub_one_of_norm_sub_one_le_sq u (hu ▸ pow_le_pow_of_le_one (norm_nonneg _) norm_prime_padicInt_lt_one.le hw), Nat.cast_pow, norm_pow,
          hu, ← pow_add, Nat.sub_add_cancel (by omega)]
      obtain ⟨β, hβ⟩ := dvd_iff.2 hy.le
      have hβ1 : ‖β‖ = 1 := by
        have h := hy
        rw [hβ, norm_mul, norm_pow] at h
        exact (mul_eq_left₀ (pow_ne_zero _ norm_prime_padicInt_pos.ne')).1 h
      have hu1 : ‖u‖ = 1 := by
        have hlt : ‖u - 1‖ < 1 := by rw [hu]; exact pow_lt_one₀ (norm_nonneg _) norm_prime_padicInt_lt_one (by omega)
        have h := PadicInt.norm_add_eq_max_of_ne (q := 1) (r := u - 1) (by rw [norm_one]; exact hlt.ne')
        rwa [add_sub_cancel, norm_one, max_eq_left hlt.le] at h
      obtain ⟨ι, hι⟩ := (((PadicInt.isUnit_iff.2 hu1).pow m).mul (PadicInt.isUnit_iff.2 hβ1)).exists_right_inv
      obtain ⟨t, -, ht⟩ := PadicInt.exists_mem_range (-α * ι)
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at ht
      obtain ⟨ρ, hρ⟩ := ht
      obtain ⟨r, hr⟩ := geom_eq y t
      have hγ : y ^ t - 1 - t * (y - 1) = (y - 1) ^ 2 * r := by rw [hr]; ring
      refine ⟨m + l ^ (M - w) * t, ?_⟩
      have e1 : u ^ (m + l ^ (M - w) * t) = u ^ m * y ^ t := by rw [pow_add, pow_mul, hyd]
      have key : u ^ m * y ^ t - b = (l : ℤ_[l]) ^ (M + 1) * (-(ρ * u ^ m * β)) +
          ((l : ℤ_[l]) ^ M) ^ 2 * (u ^ m * β ^ 2 * r) := by
        linear_combination u ^ m * hγ + hα + (u ^ m * t + u ^ m * r * (y - 1 + (l : ℤ_[l]) ^ M * β)) * hβ -
          (l : ℤ_[l]) ^ M * α * hι - (l : ℤ_[l]) ^ M * u ^ m * β * hρ
      rw [e1, key]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (by
        rw [← pow_mul]; exact pow_dvd_pow _ (by omega)) _)

end FramedDeformation.PadicUnitPowerEstimates
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Filter

noncomputable section
namespace FramedDeformation.CyclotomicCharacterPowers
open FramedDeformation.CyclotomicCharacterEstimates FramedDeformation.PadicUnitPowerEstimates
variable {l : ℕ} [Fact l.Prime]

theorem chi_mul (g h : G) : chi l (g * h) = chi l g * chi l h := by
  have : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  simp only [chi, this, map_mul, Units.val_mul]

theorem chi_pow (g : G) (j : ℕ) : chi l (g ^ j) = chi l g ^ j := by
  induction j with
  | zero =>
    have : ((1 : G)).toRingEquiv = 1 := rfl
    simp only [pow_zero, chi, this, map_one, Units.val_one]
  | succ j ih => rw [pow_succ, chi_mul, ih, pow_succ]

theorem act_of_dvd {n : ℕ} {g h : G} (hd : (l : ℤ_[l]) ^ n ∣ chi l h - chi l g) :
    g * h⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ n)) := by
  have he : (chi l h).toZModPow n = (chi l g).toZModPow n := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact hd
  refine mem_Gal_cyc fun ζ hζ => ?_
  have h1 : (h⁻¹ ζ) ^ l ^ n = 1 := by rw [← map_pow, hζ, map_one]
  have e1 := cyclotomicCharacter.spec l h.toRingEquiv (h⁻¹ ζ) h1
  have e2 := cyclotomicCharacter.spec l g.toRingEquiv (h⁻¹ ζ) h1
  have e3 : h (h⁻¹ ζ) = ζ := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  show g (h⁻¹ ζ) = ζ
  calc g (h⁻¹ ζ) = g.toRingEquiv (h⁻¹ ζ) := rfl
    _ = h.toRingEquiv (h⁻¹ ζ) := by rw [e1, e2]; exact congrArg (fun c => (h⁻¹ ζ) ^ (ZMod.val c)) he.symm
    _ = ζ := e3

theorem mem_of_mapClusterPt_of_eventually_mem {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsClosed S) {u : ℕ → X} {τ : X}
    (hτ : MapClusterPt τ atTop u) (hu : ∀ᶠ i in atTop, u i ∈ S) : τ ∈ S := by
  by_contra h
  have h1 := (mapClusterPt_iff_frequently.1 hτ) Sᶜ (hS.isOpen_compl.mem_nhds h)
  obtain ⟨i, hi⟩ := (h1.and_eventually hu).exists
  exact hi.1 hi.2

theorem norm_prime_eq_norm_padicInt : ‖(l : Ql l)‖ = ‖(l : ℤ_[l])‖ := by rw [norm_l, norm_prime_padicInt_eq_inv]

theorem one_eq : (1 : Ql l) = algebraMap ℚ_[l] (Ql l) ((1 : ℤ_[l]) : ℚ_[l]) := by simp

theorem exists_w {z : ℤ_[l]} (hz : z ≠ 0) : ∃ w : ℕ, ‖z‖ = ‖(l : ℤ_[l])‖ ^ w :=
  ⟨z.valuation, by rw [PadicInt.norm_eq_zpow_neg_valuation hz, norm_prime_padicInt_eq_inv, inv_pow, zpow_neg, zpow_natCast]⟩

end FramedDeformation.CyclotomicCharacterPowers
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Filter

noncomputable section
namespace FramedDeformation.CyclotomicConclusion
open FramedDeformation.CyclotomicCharacterEstimates FramedDeformation.PadicUnitPowerEstimates FramedDeformation.CyclotomicCharacterPowers

theorem part4 {l : ℕ} [Fact l.Prime] (δ : ℝ) (k : ℕ) (hδ : 0 < δ) (hk : 0 < k) :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ‖(l : Ql l)‖ ^ N₁ < δ ∧ ∀ (σ g : G) (H : Subgroup G),
    δ ≤ ‖eps l σ - 1‖ → ‖eps l σ - 1‖ ≤ ‖(l : Ql l)‖ ^ 2 → g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁)) → σ ^ k ∈ H →
    (∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ H) → ∃ τ ∈ H, ∀ n : ℕ, g * τ⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ n)) := by
  have hκ : 0 < ‖(k : ℤ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hk.ne')
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (mul_pos hδ hκ) (norm_prime_padicInt_lt_one (l := l))
  have hle : ‖(l : ℤ_[l])‖ ^ (N₀ + 2) ≤ ‖(l : ℤ_[l])‖ ^ N₀ :=
    pow_le_pow_of_le_one (norm_nonneg _) norm_prime_padicInt_lt_one.le (by omega)
  have hκ1 : ‖(k : ℤ_[l])‖ ≤ 1 := PadicInt.norm_le_one _
  refine ⟨N₀ + 2, by omega, ?_, fun σ g H h1 h2 hg hσ ⟨N, hN, hNH⟩ => ?_⟩
  · rw [norm_prime_eq_norm_padicInt]; exact hle.trans_lt (hN₀.trans_le (mul_le_of_le_one_right hδ.le hκ1))
  have ha1 : ‖eps l σ - 1‖ = ‖chi l σ - 1‖ := by rw [one_eq, norm_sub]
  have ha2 : ‖chi l σ - 1‖ ≤ ‖(l : ℤ_[l])‖ ^ 2 := by rw [← ha1, ← norm_prime_eq_norm_padicInt]; exact h2
  have ha3 : δ ≤ ‖chi l σ - 1‖ := ha1 ▸ h1
  have hc := norm_pow_sub_one_of_norm_sub_one_le_sq (chi l σ) ha2 k
  have hc0 : δ * ‖(k : ℤ_[l])‖ ≤ ‖chi l σ ^ k - 1‖ := by
    rw [hc, mul_comm]; exact mul_le_mul_of_nonneg_left ha3 hκ.le
  have hne : chi l σ ^ k - 1 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (mul_pos hδ hκ) hc0)
  obtain ⟨w, hw⟩ := exists_w hne
  have hw2 : 2 ≤ w := by
    have : ‖(l : ℤ_[l])‖ ^ w ≤ ‖(l : ℤ_[l])‖ ^ 2 := by
      rw [← hw, hc]; exact (mul_le_of_le_one_left (norm_nonneg _) hκ1).trans ha2
    exact (pow_le_pow_iff_right_of_lt_one₀ norm_prime_padicInt_pos norm_prime_padicInt_lt_one).1 this
  have hb : ‖chi l g - 1‖ ≤ ‖(l : ℤ_[l])‖ ^ w := by
    have h3 := chi_congr (N₀ + 2) 1 g (fun ζ hζ => by rw [pow_one]; exact root_of_mem hg hζ)
    rw [Nat.cast_one, Ideal.mem_span_singleton] at h3
    refine (dvd_iff.1 h3).trans ?_
    rw [← hw]; exact hle.trans (hN₀.le.trans hc0)
  choose m hm using exists_prime_pow_dvd_pow_sub (chi l σ ^ k) (chi l g) w hw2 hw hb
  have hxH : ∀ i, (σ ^ k) ^ m i ∈ H := fun i => H.pow_mem hσ _
  have hchi : ∀ i, chi l ((σ ^ k) ^ m i) = (chi l σ ^ k) ^ m i := fun i => by rw [chi_pow, chi_pow]
  haveI := hN
  have hHo : IsOpen (H : Set G) := Subgroup.isOpen_mono hNH (CharactersWithLocalConditions.isOpen_Gal N)
  have hHc : IsClosed (H : Set G) := Subgroup.isClosed_of_isOpen H hHo
  obtain ⟨τ, -, hτ⟩ := isCompact_univ.exists_mapClusterPt (f := atTop)
    (u := fun i => (σ ^ k) ^ m i) (by simp)
  refine ⟨τ, mem_of_mapClusterPt_of_eventually_mem hHc hτ (Eventually.of_forall hxH), fun n => ?_⟩
  have hS : IsClosed {h : G | g * h⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ n))} :=
    (CharactersWithLocalConditions.isClosed_Gal _).preimage (continuous_const.mul continuous_inv)
  refine mem_of_mapClusterPt_of_eventually_mem hS hτ ((eventually_ge_atTop n).mono fun i hi => ?_)
  exact act_of_dvd ((pow_dvd_pow _ hi).trans (by rw [hchi]; exact hm i))

theorem cyclo : FramedDeformation.LinearPaths.Cyclo := fun l _ => ⟨fun n g g' h => part1 n g g' h, fun n j g h => part2 n j g h,
  fun n g g' => part3 (l ^ n) g g' (pow_pos (Fact.out : l.Prime).pos n), fun δ k hδ hk => part4 δ k hδ hk⟩

end FramedDeformation.CyclotomicConclusion
end
end
section

theorem FramedDeformation.LinearPaths.truncatedAndPowerSeriesRings_holds : FramedDeformation.LinearPaths.TruncatedAndPowerSeriesRings₂ := FramedDeformation.TruncatedRingConclusion.truncatedAndPowerSeriesRings

theorem FramedDeformation.LinearPaths.cyclo_holds : FramedDeformation.LinearPaths.Cyclo := FramedDeformation.CyclotomicConclusion.cyclo

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.BlockProductPaths

section
variable {m : ℕ} {A : Type} [CommRing A]

theorem toBlocks11_mul₅ (u v : FramedDeformation.BlockMatrix₃ m A) : (u * v).toBlocks₁₁ = u.toBlocks₁₁ * v.toBlocks₁₁ + u.toBlocks₁₂ * v.toBlocks₂₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks u, ← Matrix.fromBlocks_toBlocks v, Matrix.fromBlocks_multiply]
  rfl
theorem toBlocks12_mul₃ (u v : FramedDeformation.BlockMatrix₃ m A) : (u * v).toBlocks₁₂ = u.toBlocks₁₁ * v.toBlocks₁₂ + u.toBlocks₁₂ * v.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks u, ← Matrix.fromBlocks_toBlocks v, Matrix.fromBlocks_multiply]
  rfl
theorem toBlocks21_mul (u v : FramedDeformation.BlockMatrix₃ m A) : (u * v).toBlocks₂₁ = u.toBlocks₂₁ * v.toBlocks₁₁ + u.toBlocks₂₂ * v.toBlocks₂₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks u, ← Matrix.fromBlocks_toBlocks v, Matrix.fromBlocks_multiply]
  rfl
theorem toBlocks22_mul (u v : FramedDeformation.BlockMatrix₃ m A) : (u * v).toBlocks₂₂ = u.toBlocks₂₁ * v.toBlocks₁₂ + u.toBlocks₂₂ * v.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks u, ← Matrix.fromBlocks_toBlocks v, Matrix.fromBlocks_multiply]
  rfl

def Blk (e : Prop) (γ : FramedDeformation.BlockMatrix₃ m A) : Prop :=
  (e → γ.toBlocks₁₂ = 0 ∧ γ.toBlocks₂₁ = 0) ∧ (¬ e → γ.toBlocks₁₁ = 0 ∧ γ.toBlocks₂₂ = 0)

theorem blk_mul {e f : Prop} {u v : FramedDeformation.BlockMatrix₃ m A} (hu : Blk e u) (hv : Blk f v) : Blk (e ↔ f) (u * v) := by
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> by_cases he : e <;> by_cases hf : f
  · obtain ⟨a1, a2⟩ := hu1 he; obtain ⟨b1, b2⟩ := hv1 hf; simp [toBlocks12_mul₃, toBlocks21_mul, a1, a2, b1, b2]
  · exact absurd (h.1 he) hf
  · exact absurd (h.2 hf) he
  · obtain ⟨a1, a2⟩ := hu2 he; obtain ⟨b1, b2⟩ := hv2 hf; simp [toBlocks12_mul₃, toBlocks21_mul, a1, a2, b1, b2]
  · exact absurd ⟨fun _ => hf, fun _ => he⟩ h
  · obtain ⟨a1, a2⟩ := hu1 he; obtain ⟨b1, b2⟩ := hv2 hf; simp [toBlocks11_mul₅, toBlocks22_mul, a1, a2, b1, b2]
  · obtain ⟨a1, a2⟩ := hu2 he; obtain ⟨b1, b2⟩ := hv1 hf; simp [toBlocks11_mul₅, toBlocks22_mul, a1, a2, b1, b2]
  · exact absurd ⟨fun h' => absurd h' he, fun h' => absurd h' hf⟩ h

theorem blk_one {e : Prop} (he : e) : Blk e (1 : FramedDeformation.BlockMatrix₃ m A) :=
  ⟨fun _ => by simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, ← Matrix.ext_iff],
    fun h => absurd he h⟩

theorem blk_congr {e f : Prop} (h : e ↔ f) {u : FramedDeformation.BlockMatrix₃ m A} (hu : Blk e u) : Blk f u := by
  rw [← h]; exact hu

theorem orth_mul {u v : FramedDeformation.BlockMatrix₃ m A} {α β : A} (hu : u * FramedDeformation.SplitSymmetricForm m A * uᵀ = α • FramedDeformation.SplitSymmetricForm m A)
    (hv : v * FramedDeformation.SplitSymmetricForm m A * vᵀ = β • FramedDeformation.SplitSymmetricForm m A) : u * v * FramedDeformation.SplitSymmetricForm m A * (u * v)ᵀ = (α * β) • FramedDeformation.SplitSymmetricForm m A := by
  have : u * v * FramedDeformation.SplitSymmetricForm m A * (u * v)ᵀ = u * (v * FramedDeformation.SplitSymmetricForm m A * vᵀ) * uᵀ := by
    rw [Matrix.transpose_mul]; simp only [mul_assoc]
  rw [this, hv, Matrix.mul_smul, Matrix.smul_mul, hu, smul_smul, mul_comm]

theorem ideal_mul (I : Ideal A) {u u' v v' : FramedDeformation.BlockMatrix₃ m A} (hu : ∀ i j, u i j - u' i j ∈ I)
    (hv : ∀ i j, v i j - v' i j ∈ I) : ∀ i j, (u * v) i j - (u' * v') i j ∈ I := fun i j => by
  have : u * v - u' * v' = (u - u') * v + u' * (v - v') := by noncomm_ring
  rw [← Matrix.sub_apply, this, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact I.add_mem (I.sum_mem fun k _ => I.mul_mem_right _ (by rw [Matrix.sub_apply]; exact hu i k))
    (I.sum_mem fun k _ => I.mul_mem_left _ (by rw [Matrix.sub_apply]; exact hv k j))
theorem dvd_mul' (s : A) {u u' v v' : FramedDeformation.BlockMatrix₃ m A} (hu : ∀ i j, s ∣ u i j - u' i j)
    (hv : ∀ i j, s ∣ v i j - v' i j) : ∀ i j, s ∣ (u * v) i j - (u' * v') i j := fun i j =>
  Ideal.mem_span_singleton.1 (ideal_mul (Ideal.span {s}) (fun i j => Ideal.mem_span_singleton.2 (hu i j))
    (fun i j => Ideal.mem_span_singleton.2 (hv i j)) i j)
end

section
variable {m : ℕ} {O : Type} [CommRing O] {x : O} {N : ℕ}

theorem dvd_iff' {s y : FramedDeformation.LinearPaths.Lam O x N} : s ∣ y ↔ y ∈ Ideal.span {s} := Ideal.mem_span_singleton.symm

theorem pth_blk {pol e : Prop} {a : O} {r r' : FramedDeformation.BlockMatrix₃ m O} {γ : FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam O x N)}
    (h : FramedDeformation.LinearPaths.Pth x N pol e a r r' γ) : Blk e γ := ⟨h.1.1, h.1.2.1⟩

theorem pth_mul {pol e f : Prop} {a b : O} {r r' q q' : FramedDeformation.BlockMatrix₃ m O} {u v : FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam O x N)}
    (hu : FramedDeformation.LinearPaths.Pth x N pol e a r r' u) (hv : FramedDeformation.LinearPaths.Pth x N pol f b q q' v) :
    FramedDeformation.LinearPaths.Pth x N pol (e ↔ f) (a * b) (r * q) (r' * q') (u * v) := by
  have hb := blk_mul (pth_blk hu) (pth_blk hv)
  refine ⟨⟨hb.1, hb.2, fun hp => ?_⟩, fun i j => ?_, fun i j => ?_⟩
  · rw [map_mul]; exact orth_mul (hu.1.2.2 hp) (hv.1.2.2 hp)
  · have := dvd_mul' (FramedDeformation.LinearPaths.sVar x N) (u' := r.map (algebraMap O _)) (v' := q.map (algebraMap O _))
      hu.2.1 hv.2.1 i j
    rwa [← Matrix.map_mul] at this
  · have := dvd_mul' (FramedDeformation.LinearPaths.sVar x N - algebraMap O _ x ^ 2) (u' := r'.map (algebraMap O _))
      (v' := q'.map (algebraMap O _)) hu.2.2 hv.2.2 i j
    rwa [← Matrix.map_mul] at this

theorem pth_congr {pol e f : Prop} {a b : O} {r r' q q' : FramedDeformation.BlockMatrix₃ m O} {u : FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam O x N)}
    (hu : FramedDeformation.LinearPaths.Pth x N pol e a r r' u) (hef : e ↔ f) (hab : pol → algebraMap O (FramedDeformation.LinearPaths.Lam O x N) a = algebraMap O _ b)
    (hr : ∀ i j, algebraMap O (FramedDeformation.LinearPaths.Lam O x N) (r i j) = algebraMap O _ (q i j))
    (hr' : ∀ i j, algebraMap O (FramedDeformation.LinearPaths.Lam O x N) (r' i j) = algebraMap O _ (q' i j)) :
    FramedDeformation.LinearPaths.Pth x N pol f b q q' u := by
  have hb := blk_congr hef (pth_blk hu)
  refine ⟨⟨hb.1, hb.2, fun hp => by rw [← hab hp]; exact hu.1.2.2 hp⟩, fun i j => ?_, fun i j => ?_⟩
  · rw [← hr]; exact hu.2.1 i j
  · rw [← hr']; exact hu.2.2 i j

theorem pth_one {pol e : Prop} {a : O} (he : e) (ha : pol → algebraMap O (FramedDeformation.LinearPaths.Lam O x N) a = 1) :
    FramedDeformation.LinearPaths.Pth x N pol e a 1 1 (1 : FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam O x N)) := by
  have hb : Blk e (1 : FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam O x N)) := blk_one he
  have h1 : ∀ i j, (1 : FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam O x N)) i j - algebraMap O _ ((1 : FramedDeformation.BlockMatrix₃ m O) i j) = 0 := by
    intro i j; rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨⟨hb.1, hb.2, fun hp => by rw [ha hp]; simp⟩, fun i j => ?_, fun i j => ?_⟩ <;> rw [h1] <;> exact dvd_zero _
end

end FramedDeformation.BlockProductPaths
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.MultiplierBlockLemmas

section
variable {m : ℕ} {A : Type} [CommRing A]

theorem smul_splitSymmetricForm_apply_inl_inr (hm : 0 < m) (α : A) :
    (α • FramedDeformation.SplitSymmetricForm m A) (Sum.inl ⟨0, hm⟩) (Sum.inr ⟨0, hm⟩) = α := by
  simp [FramedDeformation.SplitSymmetricForm]

theorem eq_of_smul_splitSymmetricForm_eq (hm : 0 < m) {α β : A} (h : α • FramedDeformation.SplitSymmetricForm m A = β • FramedDeformation.SplitSymmetricForm m A) : α = β := by
  have := congrArg (fun M => M (Sum.inl ⟨0, hm⟩) (Sum.inr ⟨0, hm⟩)) h
  simpa [smul_splitSymmetricForm_apply_inl_inr hm] using this

theorem splitSymmetricForm_map₄ {B : Type} [CommRing B] (f : A →+* B) : (FramedDeformation.SplitSymmetricForm m A).map f = FramedDeformation.SplitSymmetricForm m B := by
  simp [FramedDeformation.SplitSymmetricForm, Matrix.fromBlocks_map]

theorem blk_unique [Nontrivial A] (hm : 0 < m) {e f : Prop} {γ : FramedDeformation.BlockMatrix₃ m A} (he : FramedDeformation.BlockProductPaths.Blk e γ)
    (hf : FramedDeformation.BlockProductPaths.Blk f γ) (hu : IsUnit γ) : (e ↔ f) := by
  have : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0, hm⟩⟩
  have key : ∀ p q : Prop, FramedDeformation.BlockProductPaths.Blk p γ → FramedDeformation.BlockProductPaths.Blk q γ → p → q := by
    intro p q hp hq h
    by_contra hn
    obtain ⟨a1, a2⟩ := hp.1 h
    obtain ⟨b1, b2⟩ := hq.2 hn
    have : γ = 0 := by
      rw [← Matrix.fromBlocks_toBlocks γ, a1, a2, b1, b2]; simp
    exact not_isUnit_zero (this ▸ hu)
  exact ⟨key e f he hf, key f e hf he⟩
end

section
variable {m : ℕ} {A : Type} [CommRing A] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {r : G → FramedDeformation.BlockMatrix₃ m A}

theorem unit (h : FramedDeformation.IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) : IsUnit (r g) :=
  ⟨⟨r g, r g⁻¹, by rw [← h.hom _ hg _ (H.inv_mem hg), mul_inv_cancel, h.one],
    by rw [← h.hom _ (H.inv_mem hg) _ hg, inv_mul_cancel, h.one]⟩, rfl⟩

theorem blk (h : FramedDeformation.IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) : FramedDeformation.BlockProductPaths.Blk (g ∈ Gal L) (r g) :=
  ⟨h.ev g hg, h.od g hg⟩

theorem shp (h : FramedDeformation.IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) : FramedDeformation.LinearPaths.HasGradingAndMultiplier pol (g ∈ Gal L) (a g) (r g) :=
  ⟨h.ev g hg, h.od g hg, fun hp => h.orth hp g hg⟩

theorem parity [Nontrivial A] (hm : 0 < m) (h : FramedDeformation.IsBlockInducedHom pol L H a r) {g k : G} (hg : g ∈ H) (hk : k ∈ H) :
    (g * k ∈ Gal L) ↔ (g ∈ Gal L ↔ k ∈ Gal L) := by
  have h1 := FramedDeformation.BlockProductPaths.blk_mul (blk h hg) (blk h hk)
  rw [← h.hom _ hg _ hk] at h1
  exact blk_unique hm (blk h (H.mul_mem hg hk)) h1 (unit h (H.mul_mem hg hk))

theorem mult (hm : 0 < m) (h : FramedDeformation.IsBlockInducedHom pol L H a r) (hp : pol) {g k : G} (hg : g ∈ H) (hk : k ∈ H) :
    a (g * k) = a g * a k := by
  have h1 := FramedDeformation.BlockProductPaths.orth_mul (h.orth hp g hg) (h.orth hp k hk)
  rw [← h.hom _ hg _ hk, h.orth hp _ (H.mul_mem hg hk)] at h1
  exact eq_of_smul_splitSymmetricForm_eq hm h1

theorem mult_one (hm : 0 < m) (h : FramedDeformation.IsBlockInducedHom pol L H a r) (hp : pol) : a 1 = 1 := by
  have h1 := h.orth hp 1 H.one_mem
  rw [h.one] at h1
  simp only [one_mul, Matrix.transpose_one, mul_one] at h1
  exact eq_of_smul_splitSymmetricForm_eq hm (by rw [one_smul]; exact h1.symm)
end

end FramedDeformation.MultiplierBlockLemmas
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.TruncatedRingNilpotence

section
variable {O : Type} [CommRing O] (x : O) (N : ℕ)

theorem x_pow_zero : (algebraMap O (FramedDeformation.LinearPaths.Lam O x N) x) ^ N = 0 := by
  rw [← map_pow]
  show Ideal.Quotient.mk _ (Polynomial.C (x ^ N)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Polynomial.C_pow]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) N

theorem s_pow_zero : (FramedDeformation.LinearPaths.sVar x N) ^ N = 0 := by
  show (Ideal.Quotient.mk _ Polynomial.X) ^ N = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) N

theorem map_eq_of_dvd {a b : O} (h : x ^ N ∣ a - b) :
    algebraMap O (FramedDeformation.LinearPaths.Lam O x N) a = algebraMap O (FramedDeformation.LinearPaths.Lam O x N) b := by
  obtain ⟨c, hc⟩ := h
  rw [← sub_eq_zero, ← map_sub, hc, map_mul, map_pow, x_pow_zero, zero_mul]

theorem nontriv (hx : ¬ IsUnit x) (hN : 0 < N) : Nontrivial (FramedDeformation.LinearPaths.Lam O x N) := by
  refine Ideal.Quotient.nontrivial_iff.2 ?_
  intro htop
  let f : Polynomial O →+* O ⧸ Ideal.span {x} :=
    (Ideal.Quotient.mk (Ideal.span {x})).comp Polynomial.constantCoeff
  have hle : Ideal.span {Polynomial.C x, Polynomial.X} ≤ RingHom.ker f := by
    rw [Ideal.span_le]
    rintro y (rfl | rfl)
    · simp [f]
    · simp [f]
  have h1 : (1 : Polynomial O) ∈ RingHom.ker f :=
    hle (Ideal.pow_le_self hN.ne' (htop ▸ Submodule.mem_top))
  rw [RingHom.mem_ker, map_one] at h1
  have h2 : (1 : O) ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [f] using h1)
  exact hx (isUnit_of_dvd_one (Ideal.mem_span_singleton.1 h2))
end

section
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem ent_mul (J : Ideal R) {a b : ℕ} {A B : Matrix ι ι R} (hA : ∀ i j, A i j ∈ J ^ a)
    (hB : ∀ i j, B i j ∈ J ^ b) : ∀ i j, (A * B) i j ∈ J ^ (a + b) := fun i j => by
  rw [Matrix.mul_apply, pow_add]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hA i k) (hB k j)

theorem pow_form (Y : Matrix ι ι R) (n : ℕ) : ∃ Z : Matrix ι ι R, (1 + Y) ^ n = 1 + n • Y + Y * Y * Z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨Z + n • 1 + Y * Z, ?_⟩
    rw [pow_succ', hZ]
    noncomm_ring
    simp only [smul_add, add_smul, one_smul]
    abel

theorem step (J : Ideal R) (p : ℕ) (hp : (p : R) ∈ J) {k : ℕ} (hk : 1 ≤ k) (Y : Matrix ι ι R)
    (hY : ∀ i j, Y i j ∈ J ^ k) : ∃ Y' : Matrix ι ι R, (1 + Y) ^ p = 1 + Y' ∧ ∀ i j, Y' i j ∈ J ^ (k + 1) := by
  obtain ⟨Z, hZ⟩ := pow_form Y p
  refine ⟨p • Y + Y * Y * Z, by rw [hZ, add_assoc], fun i j => ?_⟩
  refine Ideal.add_mem _ ?_ ?_
  · rw [Matrix.smul_apply, nsmul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul hp (hY i j)
  · have h1 := ent_mul J (ent_mul J hY hY) (b := 0) (B := Z) (fun _ _ => by simp) i j
    exact Ideal.pow_le_pow_right (by omega) h1

theorem unip (J : Ideal R) (p K : ℕ) (hp : (p : R) ∈ J) (hK : J ^ K = ⊥) (Y : Matrix ι ι R)
    (hY : ∀ i j, Y i j ∈ J) : (1 + Y) ^ p ^ K = 1 := by
  have key : ∀ k, ∃ Y' : Matrix ι ι R, (1 + Y) ^ p ^ k = 1 + Y' ∧ ∀ i j, Y' i j ∈ J ^ (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨Y, by simp, by simpa using hY⟩
    | succ k ih =>
      obtain ⟨Y', h1, h2⟩ := ih
      obtain ⟨Y'', h3, h4⟩ := step J p hp (by omega) Y' h2
      exact ⟨Y'', by rw [pow_succ, pow_mul, h1, h3], h4⟩
  obtain ⟨Y', h1, h2⟩ := key K
  have : Y' = 0 := by
    ext i j
    have := Ideal.pow_le_pow_right (Nat.le_succ K) (h2 i j)
    rw [hK] at this
    simpa using this
  rw [h1, this, add_zero]
end

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem not_unit {x : OE E} (hx : ‖(x : Ql l)‖ < 1) : ¬ IsUnit x := fun h => unit_iff.1 h hx

theorem l_pow_zero {x : OE E} (hx0 : x ≠ 0) (N : ℕ) :
    ∃ j, ((l : FramedDeformation.LinearPaths.Lam (OE E) x N)) ^ j = 0 := by
  have hx' : (x : Ql l) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hpos : 0 < ‖(x : Ql l)‖ ^ N := pow_pos (norm_pos_iff.2 hx') N
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos (norm_l (l := l))
  have hd : x ^ N ∣ (l : OE E) ^ j := dvd_of_norm (by simpa using pow_ne_zero N hx')
    (by simpa using hj.le)
  refine ⟨j, ?_⟩
  have := map_eq_of_dvd x N (a := (l : OE E) ^ j) (b := 0) (by simpa using hd)
  rw [map_pow, map_natCast, map_zero] at this
  exact this

theorem nil_ideal {x : OE E} (hx0 : x ≠ 0) (N : ℕ) :
    ∃ K, (Ideal.span {FramedDeformation.LinearPaths.sVar x N, (l : FramedDeformation.LinearPaths.Lam (OE E) x N)}) ^ K = ⊥ := by
  have hfg : (Ideal.span {FramedDeformation.LinearPaths.sVar x N, (l : FramedDeformation.LinearPaths.Lam (OE E) x N)}).FG :=
    ⟨{FramedDeformation.LinearPaths.sVar x N, (l : FramedDeformation.LinearPaths.Lam (OE E) x N)}, by simp⟩
  have hle : Ideal.span {FramedDeformation.LinearPaths.sVar x N, (l : FramedDeformation.LinearPaths.Lam (OE E) x N)} ≤ nilradical _ := by
    rw [Ideal.span_le]
    rintro y (rfl | rfl)
    · exact ⟨N, s_pow_zero x N⟩
    · exact l_pow_zero hx0 N
  exact hfg.isNilpotent_iff_le_nilradical.2 hle

theorem kernel_pow {x : OE E} (hx0 : x ≠ 0) (N m : ℕ) (u : FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N))
    (hu : ∀ i j, FramedDeformation.LinearPaths.sVar x N ∣ u i j - (1 : FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N)) i j) :
    ∃ K, u ^ l ^ K = 1 := by
  obtain ⟨K, hK⟩ := nil_ideal hx0 N
  refine ⟨K, ?_⟩
  have := unip _ l K (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hK (u - 1)
    (fun i j => by
      obtain ⟨c, hc⟩ := hu i j
      rw [Matrix.sub_apply, hc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  simpa using this
end

end FramedDeformation.TruncatedRingNilpotence
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LiftEntryTransfer

section
variable {m : ℕ} {O : Type} [CommRing O] {x : O} {N : ℕ}

theorem ent {B : Type} [CommRing B] (f : O →+* B) (M : FramedDeformation.BlockMatrix₃ m O) (i j : Fin m ⊕ Fin m) :
    f (M i j) = (M.map f) i j := rfl

theorem map_one' {M : FramedDeformation.BlockMatrix₃ m O} (h : ∀ i j, x ^ N ∣ (M - 1) i j) :
    M.map (algebraMap O (FramedDeformation.LinearPaths.Lam O x N)) = 1 := by
  ext i j
  rw [Matrix.map_apply, FramedDeformation.TruncatedRingNilpotence.map_eq_of_dvd x N (by simpa [Matrix.sub_apply] using h i j), ent,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem a_one (hm : 0 < m) {α : O} {M : FramedDeformation.BlockMatrix₃ m O} (h : ∀ i j, x ^ N ∣ (M - 1) i j)
    (ho : M * FramedDeformation.SplitSymmetricForm m O * Mᵀ = α • FramedDeformation.SplitSymmetricForm m O) : algebraMap O (FramedDeformation.LinearPaths.Lam O x N) α = 1 := by
  have := congrArg (fun X => X.map (algebraMap O (FramedDeformation.LinearPaths.Lam O x N))) ho
  have hs : (α • FramedDeformation.SplitSymmetricForm m O).map (algebraMap O (FramedDeformation.LinearPaths.Lam O x N)) =
      algebraMap O (FramedDeformation.LinearPaths.Lam O x N) α • FramedDeformation.SplitSymmetricForm m _ := by
    rw [← FramedDeformation.MultiplierBlockLemmas.splitSymmetricForm_map₄ (algebraMap O (FramedDeformation.LinearPaths.Lam O x N))]; ext i j; simp
  simp only [Matrix.map_mul, Matrix.transpose_map, map_one' h, FramedDeformation.MultiplierBlockLemmas.splitSymmetricForm_map₄, hs,
    one_mul, Matrix.transpose_one, mul_one] at this
  exact (FramedDeformation.MultiplierBlockLemmas.eq_of_smul_splitSymmetricForm_eq hm (by rw [one_smul]; exact this)).symm

variable {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → O} {r r' : G → FramedDeformation.BlockMatrix₃ m O}

theorem transfer (hm : 0 < m) (hr : FramedDeformation.IsBlockInducedHom pol L H a r) (hr' : FramedDeformation.IsBlockInducedHom pol L H a r') {g₀ g : G} (hg₀ : g₀ ∈ H)
    (hg : g ∈ H) (hk : ∀ i j, x ^ N ∣ (r (g₀⁻¹ * g) - 1) i j ∧ x ^ N ∣ (r' (g₀⁻¹ * g) - 1) i j)
    (hL : g₀ ∈ Gal L ↔ g ∈ Gal L) {γ : FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam O x N)}
    (h : FramedDeformation.LinearPaths.Pth x N pol (g₀ ∈ Gal L) (a g₀) (r g₀) (r' g₀) γ) :
    FramedDeformation.LinearPaths.Pth x N pol (g ∈ Gal L) (a g) (r g) (r' g) γ := by
  have hkH : g₀⁻¹ * g ∈ H := H.mul_mem (H.inv_mem hg₀) hg
  have hgk : g = g₀ * (g₀⁻¹ * g) := (mul_inv_cancel_left g₀ g).symm
  have e1 := map_one' (x := x) (N := N) fun i j => (hk i j).1
  have e2 := map_one' (x := x) (N := N) fun i j => (hk i j).2
  refine FramedDeformation.BlockProductPaths.pth_congr h hL (fun hp => ?_) (fun i j => ?_) (fun i j => ?_)
  · rw [hgk, FramedDeformation.MultiplierBlockLemmas.mult hm hr hp hg₀ hkH, map_mul,
      a_one hm (fun i j => (hk i j).1) (hr.orth hp _ hkH), mul_one]
  · rw [hgk, hr.hom _ hg₀ _ hkH, ent, ent, Matrix.map_mul, e1, mul_one]
  · rw [hgk, hr'.hom _ hg₀ _ hkH, ent, ent, Matrix.map_mul, e2, mul_one]
end

end FramedDeformation.LiftEntryTransfer
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.TruncatedLiftGroup

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m N : ℕ} {x : OE E} {pol : Prop} {L M₀ : Fld}
  {a : G → OE E} {r r' : G → FramedDeformation.BlockMatrix₃ m (OE E)} {Γ₀ : Type} [Group Γ₀] {σ : G → Γ₀}

def S1 (x : OE E) (N : ℕ) (pol : Prop) (L : Fld) (a : G → OE E) (r r' : G → FramedDeformation.BlockMatrix₃ m (OE E)) (σ : G → Γ₀) :
    Set (Γ₀ × (FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N))ˣ) :=
  {p | ∃ g₀ ∈ Gal (kp L), σ g₀ = p.1 ∧ FramedDeformation.LinearPaths.Pth x N pol (g₀ ∈ Gal L) (a g₀) (r g₀) (r' g₀) (p.2 : FramedDeformation.BlockMatrix₃ m _)}

theorem sig_one (hσ : IsHom (Gal (kp L)) σ) : σ 1 = 1 := by
  have := hσ 1 (Gal (kp L)).one_mem 1 (Gal (kp L)).one_mem
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem sig_inv (hσ : IsHom (Gal (kp L)) σ) {g : G} (hg : g ∈ Gal (kp L)) : σ g⁻¹ = (σ g)⁻¹ := by
  have := hσ g⁻¹ ((Gal (kp L)).inv_mem hg) g hg
  rw [inv_mul_cancel, sig_one hσ] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem any (hm : 0 < m) (hr : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r) (hr' : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r')
    (hσ : IsHom (Gal (kp L)) σ) (hker : ∀ g ∈ Gal (kp L), σ g = 1 ↔ g ∈ Gal M₀)
    (hdeep : ∀ g ∈ Gal (kp L), g ∈ Gal M₀ → ∀ i j, x ^ N ∣ (r g - 1) i j ∧ x ^ N ∣ (r' g - 1) i j)
    (hML : Gal M₀ ≤ Gal L) {p : Γ₀ × (FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N))ˣ} (hp : p ∈ S1 x N pol L a r r' σ)
    {g : G} (hg : g ∈ Gal (kp L)) (hgp : σ g = p.1) :
    FramedDeformation.LinearPaths.Pth x N pol (g ∈ Gal L) (a g) (r g) (r' g) (p.2 : FramedDeformation.BlockMatrix₃ m _) := by
  obtain ⟨g₀, hg₀, hs, hP⟩ := hp
  have hk : g₀⁻¹ * g ∈ Gal (kp L) := (Gal (kp L)).mul_mem ((Gal (kp L)).inv_mem hg₀) hg
  have hkM : g₀⁻¹ * g ∈ Gal M₀ := by
    refine (hker _ hk).1 ?_
    rw [hσ _ ((Gal (kp L)).inv_mem hg₀) _ hg, sig_inv hσ hg₀, hs, hgp, inv_mul_cancel]
  refine FramedDeformation.LiftEntryTransfer.transfer hm hr hr' hg₀ hg (hdeep _ hk hkM) ?_ hP
  have hkL := hML hkM
  rw [show g = g₀ * (g₀⁻¹ * g) by group]
  exact (Subgroup.mul_mem_cancel_right _ hkL).symm

theorem mul_mem' (hm : 0 < m) (hr : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r) (hr' : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r')
    (hσ : IsHom (Gal (kp L)) σ) {p q : Γ₀ × (FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N))ˣ}
    (hp : p ∈ S1 x N pol L a r r' σ) (hq : q ∈ S1 x N pol L a r r' σ) : p * q ∈ S1 x N pol L a r r' σ := by
  obtain ⟨g, hg, hs, hP⟩ := hp
  obtain ⟨k, hk, ht, hQ⟩ := hq
  have hgk := (Gal (kp L)).mul_mem hg hk
  refine ⟨g * k, hgk, by rw [hσ _ hg _ hk, hs, ht, Prod.fst_mul], ?_⟩
  rw [Prod.snd_mul, Units.val_mul]
  refine FramedDeformation.BlockProductPaths.pth_congr (FramedDeformation.BlockProductPaths.pth_mul hP hQ) (FramedDeformation.MultiplierBlockLemmas.parity hm hr hg hk).symm
    (fun hp => by rw [FramedDeformation.MultiplierBlockLemmas.mult hm hr hp hg hk]) (fun i j => by rw [hr.hom _ hg _ hk])
    (fun i j => by rw [hr'.hom _ hg _ hk])

theorem one_mem' (hm : 0 < m) (hr : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r) (hr' : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r')
    (hσ : IsHom (Gal (kp L)) σ) : (1 : Γ₀ × (FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N))ˣ) ∈ S1 x N pol L a r r' σ := by
  refine ⟨1, (Gal (kp L)).one_mem, sig_one hσ, ?_⟩
  rw [hr.one, hr'.one, Prod.snd_one, Units.val_one]
  exact FramedDeformation.BlockProductPaths.pth_one (Gal L).one_mem (fun hp => by rw [FramedDeformation.MultiplierBlockLemmas.mult_one hm hr hp, map_one])

theorem pow_mem' (hm : 0 < m) (hr : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r) (hr' : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r')
    (hσ : IsHom (Gal (kp L)) σ) {p : Γ₀ × (FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N))ˣ}
    (hp : p ∈ S1 x N pol L a r r' σ) (n : ℕ) : p ^ n ∈ S1 x N pol L a r r' σ := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem' hm hr hr' hσ
  | succ n ih => rw [pow_succ]; exact mul_mem' hm hr hr' hσ ih hp

def G1 [Finite Γ₀] [Finite (FramedDeformation.LinearPaths.Lam (OE E) x N)] (hm : 0 < m) (hr : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r)
    (hr' : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r') (hσ : IsHom (Gal (kp L)) σ) :
    Subgroup (Γ₀ × (FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N))ˣ) where
  carrier := S1 x N pol L a r r' σ
  mul_mem' := mul_mem' hm hr hr' hσ
  one_mem' := one_mem' hm hr hr' hσ
  inv_mem' := fun {p} hp => by
    have h0 : 0 < orderOf p := orderOf_pos p
    have : p⁻¹ = p ^ (orderOf p - 1) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, Nat.sub_add_cancel h0, pow_orderOf_eq_one]
    rw [this]
    exact pow_mem' hm hr hr' hσ hp _
end

end FramedDeformation.TruncatedLiftGroup
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.TruncatedLiftCore

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m N : ℕ} {x : OE E} {pol : Prop} {L M₀ : Fld}
  {a : G → OE E} {r r' : G → FramedDeformation.BlockMatrix₃ m (OE E)} {Γ₀ : Type} [Group Γ₀] [Finite Γ₀] {σ : G → Γ₀}

theorem hom_one {Γ : Type} [Group Γ] {H : Subgroup G} {f : G → Γ} (hf : IsHom H f) : f 1 = 1 := by
  have := hf 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem isUnit_of_path (h1 : FramedDeformation.LinearPaths.Interp) (hr : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r) (hr' : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r')
    (hx2 : ∀ g ∈ Gal (kp L), ∀ i j, x ^ 2 ∣ r g i j - r' g i j) {g : G} (hg : g ∈ Gal (kp L))
    (γ : FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N)) (hγ : FramedDeformation.LinearPaths.Pth x N pol (g ∈ Gal L) (a g) (r g) (r' g) γ) : IsUnit γ :=
  ((h1 m (OE E) x N pol (g ∈ Gal L) (a g) (r g) (r' g) (FramedDeformation.MultiplierBlockLemmas.unit hr hg) (FramedDeformation.MultiplierBlockLemmas.unit hr' hg)
    (FramedDeformation.MultiplierBlockLemmas.shp hr hg) (FramedDeformation.MultiplierBlockLemmas.shp hr' hg) (hx2 g hg)).2.2.2 γ hγ).1

theorem ex1 (h1 : FramedDeformation.LinearPaths.Interp) (hr : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r) (hr' : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r')
    (hx2 : ∀ g ∈ Gal (kp L), ∀ i j, x ^ 2 ∣ r g i j - r' g i j) {g : G} (hg : g ∈ Gal (kp L)) :
    ∃ γ : FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N), FramedDeformation.LinearPaths.Pth x N pol (g ∈ Gal L) (a g) (r g) (r' g) γ :=
  (h1 m (OE E) x N pol (g ∈ Gal L) (a g) (r g) (r' g) (FramedDeformation.MultiplierBlockLemmas.unit hr hg) (FramedDeformation.MultiplierBlockLemmas.unit hr' hg)
    (FramedDeformation.MultiplierBlockLemmas.shp hr hg) (FramedDeformation.MultiplierBlockLemmas.shp hr' hg) (hx2 g hg)).1

theorem inv1 (h1 : FramedDeformation.LinearPaths.Interp) (hr : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r) (hr' : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r')
    (hx2 : ∀ g ∈ Gal (kp L), ∀ i j, x ^ 2 ∣ r g i j - r' g i j) {c : G} (hg : c ∈ Gal (kp L)) (hL : c ∉ Gal L)
    (hcc : c * c = 1) (ha : pol → a c = 1) :
    ∃ γ : FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N), FramedDeformation.LinearPaths.Pth x N pol (c ∈ Gal L) (a c) (r c) (r' c) γ ∧ γ * γ = 1 := by
  have e1 : r c * r c = 1 := by rw [← hr.hom _ hg _ hg, hcc, hr.one]
  have e2 : r' c * r' c = 1 := by rw [← hr'.hom _ hg _ hg, hcc, hr'.one]
  exact (h1 m (OE E) x N pol (c ∈ Gal L) (a c) (r c) (r' c) (FramedDeformation.MultiplierBlockLemmas.unit hr hg) (FramedDeformation.MultiplierBlockLemmas.unit hr' hg)
    (FramedDeformation.MultiplierBlockLemmas.shp hr hg) (FramedDeformation.MultiplierBlockLemmas.shp hr' hg) (hx2 c hg)).2.2.1 hL e1 e2 ha

theorem core [Finite (FramedDeformation.LinearPaths.Lam (OE E) x N)] (h0 : FramedDeformation.T.Realise) (h1 : FramedDeformation.LinearPaths.Interp) (hm : 0 < m) (hx0 : x ≠ 0)
    (fdL : Fd L) (hr : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r) (hr' : FramedDeformation.IsBlockInducedHom pol L (Gal (kp L)) a r')
    (hpc : pol → ∀ c, GreenbergWilesCohomology.Conj c → a c = 1) (hx2 : ∀ g ∈ Gal (kp L), ∀ i j, x ^ 2 ∣ r g i j - r' g i j)
    (hfdM : FiniteDimensional ℚ M₀) (hgo : GalOver (kp L) M₀) (hLM : L ≤ M₀) (hcyc : AutomorphyLiftingStatement.cyc (4 * l) ≤ M₀)
    (hdeep : ∀ g ∈ Gal (kp L), g ∈ Gal M₀ → ∀ i j, x ^ N ∣ (r g - 1) i j ∧ x ^ N ∣ (r' g - 1) i j)
    (hσ : IsHom (Gal (kp L)) σ) (hker : ∀ g ∈ Gal (kp L), σ g = 1 ↔ g ∈ Gal M₀)
    (hon : ∀ γ, ∃ g ∈ Gal (kp L), σ g = γ) (hc : ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal (kp L) ∧ c * c = 1)
    (hmono : ∀ L', FieldTower₃ L L' → Fd L' → Gal (kp L') ≤ Gal (kp L)) :
    ∃ (L' : Fld) (rt : G → FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N)), FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') M₀ ∧
      IsHom (Gal (kp L')) rt ∧ rt 1 = 1 ∧
      (∃ N' : Fld, FiniteDimensional ℚ N' ∧ ∀ g ∈ Gal (kp L'), g ∈ Gal N' → rt g = 1) ∧
      (∀ g ∈ Gal (kp L'), FramedDeformation.LinearPaths.Pth x N pol (g ∈ Gal L) (a g) (r g) (r' g) (rt g)) ∧
      ∀ g₀ ∈ Gal (kp L), ∀ γ, FramedDeformation.LinearPaths.Pth x N pol (g₀ ∈ Gal L) (a g₀) (r g₀) (r' g₀) γ →
        ∃ g ∈ Gal (kp L'), rt g = γ ∧ g₀⁻¹ * g ∈ Gal M₀ := by
  have hML : Gal M₀ ≤ Gal L := Gal_anti hLM
  let Γ₁ := FramedDeformation.TruncatedLiftGroup.G1 (x := x) (N := N) hm hr hr' hσ
  let π : Γ₁ →* Γ₀ := (MonoidHom.fst _ _).comp Γ₁.subtype
  have mk : ∀ g₀ ∈ Gal (kp L), ∀ γ, FramedDeformation.LinearPaths.Pth x N pol (g₀ ∈ Gal L) (a g₀) (r g₀) (r' g₀) γ →
      ∃ q : Γ₁, π q = σ g₀ ∧ ((q : Γ₀ × (FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N))ˣ).2 : FramedDeformation.BlockMatrix₃ m _) = γ := by
    intro g₀ hg₀ γ hγ
    have hu : IsUnit γ := isUnit_of_path h1 hr hr' hx2 hg₀ γ hγ
    exact ⟨⟨(σ g₀, hu.unit), g₀, hg₀, rfl, hγ⟩, rfl, rfl⟩
  have hsurj : Function.Surjective π := fun γ₀ => by
    obtain ⟨g₀, hg₀, rfl⟩ := hon γ₀
    obtain ⟨γ, hγ⟩ := ex1 (N := N) h1 hr hr' hx2 hg₀
    obtain ⟨q, hq, -⟩ := mk g₀ hg₀ γ hγ
    exact ⟨q, hq⟩
  have hpg : IsPGroup l π.ker := by
    rintro ⟨⟨p, hp⟩, hk⟩
    have hp1 : p.1 = 1 := hk
    obtain ⟨g₀, hg₀, hs, hP⟩ := hp
    have hM : g₀ ∈ Gal M₀ := (hker _ hg₀).1 (hs.trans hp1)
    have e1 := FramedDeformation.LiftEntryTransfer.map_one' (x := x) (N := N) fun i j => (hdeep _ hg₀ hM i j).1
    obtain ⟨K, hK⟩ := FramedDeformation.TruncatedRingNilpotence.kernel_pow hx0 N m (p.2 : FramedDeformation.BlockMatrix₃ m _) fun i j => by
      have := hP.2.1 i j
      rwa [FramedDeformation.LiftEntryTransfer.ent, e1] at this
    refine ⟨K, Subtype.ext (Subtype.ext (Prod.ext ?_ (Units.ext ?_)))⟩
    · change p.1 ^ l ^ K = 1
      rw [hp1, one_pow]
    · change (p.2 ^ l ^ K).val = 1
      rw [Units.val_pow_eq_pow_val, hK]
  have hinv : ∀ c, GreenbergWilesCohomology.Conj c → ∃ γ, π γ = σ c ∧ γ * γ = 1 := by
    intro c hcj
    obtain ⟨hcF, hcc⟩ := hc c hcj
    obtain ⟨γ, hγ, hγγ⟩ := inv1 (N := N) h1 hr hr' hx2 hcF (FramedDeformation.ConjStableClosure.conj_not_mem fdL hcj) hcc
      (fun hp => hpc hp c hcj)
    obtain ⟨q, hq, hq2⟩ := mk c hcF γ hγ
    refine ⟨q, hq, Subtype.ext (Prod.ext ?_ (Units.ext ?_))⟩
    · change π q * π q = 1
      rw [hq, ← hσ _ hcF _ hcF, hcc, FramedDeformation.TruncatedLiftGroup.sig_one hσ]
    · change (q : Γ₀ × (FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N))ˣ).2.val * (q : Γ₀ × (FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N))ˣ).2.val = 1
      rw [hq2, hγγ]
  obtain ⟨L', ψ, htw, hfd', hdisj, hψ, hsm, hπ, hψon⟩ :=
    h0 l L M₀ Γ₁ Γ₀ π σ Fact.out fdL hfdM hgo hLM hcyc hsurj hpg hσ hker hon hinv
  have hF : Gal (kp L') ≤ Gal (kp L) := hmono L' htw hfd'
  let rt : G → FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N) := fun g =>
    if g ∈ Gal (kp L') then (ψ g : Γ₀ × (FramedDeformation.BlockMatrix₃ m (FramedDeformation.LinearPaths.Lam (OE E) x N))ˣ).2.val else 1
  refine ⟨L', rt, htw, hfd', hdisj, fun g hg k hk => ?_, ?_, ?_, fun g hg => ?_, fun g₀ hg₀ γ hγ => ?_⟩
  · simp only [rt, if_pos hg, if_pos hk, if_pos ((Gal (kp L')).mul_mem hg hk)]
    rw [hψ g hg k hk]
    rfl
  · simp only [rt, if_pos (Gal (kp L')).one_mem]
    rw [hom_one hψ]
    rfl
  · obtain ⟨N', hN', hN'1⟩ := hsm
    refine ⟨N', hN', fun g hg hgN => ?_⟩
    simp only [rt, if_pos hg]
    rw [hN'1 g hg hgN]
    rfl
  · simp only [rt, if_pos hg]
    exact FramedDeformation.TruncatedLiftGroup.any hm hr hr' hσ hker hdeep hML (ψ g).2 (hF hg) (hπ g hg).symm
  · obtain ⟨q, hq, hq2⟩ := mk g₀ hg₀ γ hγ
    obtain ⟨g, hg, hgq⟩ := hψon q
    refine ⟨g, hg, ?_, ?_⟩
    · simp only [rt, if_pos hg]
      rw [hgq]
      exact hq2
    · refine (hker _ ((Gal (kp L)).mul_mem ((Gal (kp L)).inv_mem hg₀) (hF hg))).1 ?_
      rw [hσ _ ((Gal (kp L)).inv_mem hg₀) _ (hF hg), FramedDeformation.TruncatedLiftGroup.sig_inv hσ hg₀, ← hπ g hg, hgq, hq,
        inv_mul_cancel]
end

end FramedDeformation.TruncatedLiftCore
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.TruncatedLiftMain

theorem one_blk {m : ℕ} {A : Type} [CommRing A] [Nontrivial A] (hm : 0 < m) :
    (1 : FramedDeformation.BlockMatrix₃ m A).toBlocks₁₁ ≠ 0 := fun h => by
  have := congrFun (congrFun h ⟨0, hm⟩) ⟨0, hm⟩
  simp [Matrix.toBlocks₁₁] at this

theorem fd_big (l N₁ : ℕ) [Fact l.Prime] (N₀ L Y : Fld) (h0 : FiniteDimensional ℚ N₀)
    (hL : FiniteDimensional ℚ L) (hY : FiniteDimensional ℚ Y) :
    FiniteDimensional ℚ ↥(N₀ ⊔ AutomorphyLiftingStatement.cyc (4 * l) ⊔ AutomorphyLiftingStatement.cyc (l ^ N₁) ⊔ L ⊔ Y : Fld) := by
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have := DworkFamily.M.MonodromyTraceIdentity.fd_cyc (N := 4 * l) (by omega)
  have := DworkFamily.M.MonodromyTraceIdentity.fd_cyc (N := l ^ N₁) (pow_pos hl _)
  infer_instance

end FramedDeformation.TruncatedLiftMain

theorem FramedDeformation.LinearPaths.pLift_holds (h0 : FramedDeformation.T.Realise) (h1 : FramedDeformation.LinearPaths.Interp) (h2 : FramedDeformation.LinearPaths.Tower) (h3 : FramedDeformation.LinearPaths.TruncatedAndPowerSeriesRings₂) :
    FramedDeformation.LinearPaths.PLift := by
  intro l _ E m N N₁ x pol L Y a r r' hfdE hm hx0 hxn hN fdL hfdY hgoY hr hr' hpc hN0 hx2
  obtain ⟨N₀, hfdN0, hN0⟩ := hN0
  obtain ⟨-, -, T3, T4, T5, T6⟩ := h2
  have hfin : Finite (FramedDeformation.LinearPaths.Lam (OE E) x N) := (h3 l E x x N N hfdE hx0 hxn hN).1
  have hnt : Nontrivial (FramedDeformation.LinearPaths.Lam (OE E) x N) := FramedDeformation.TruncatedRingNilpotence.nontriv x N (FramedDeformation.TruncatedRingNilpotence.not_unit hxn) hN
  obtain ⟨M₀, hfdM, hKM, hcj⟩ := FramedDeformation.ConjStableClosure.exists_closure _
    (FramedDeformation.TruncatedLiftMain.fd_big l N₁ N₀ L Y hfdN0 fdL.1.fd hfdY)
  have hN0M : N₀ ≤ M₀ := le_trans (le_trans (le_trans (le_trans le_sup_left le_sup_left) le_sup_left) le_sup_left) hKM
  have hc4M : AutomorphyLiftingStatement.cyc (4 * l) ≤ M₀ :=
    le_trans (le_trans (le_trans (le_trans le_sup_right le_sup_left) le_sup_left) le_sup_left) hKM
  have hcNM : AutomorphyLiftingStatement.cyc (l ^ N₁) ≤ M₀ := le_trans (le_trans (le_trans le_sup_right le_sup_left) le_sup_left) hKM
  have hLM : L ≤ M₀ := le_trans (le_trans le_sup_right le_sup_left) hKM
  have hYM : Y ≤ M₀ := le_trans le_sup_right hKM
  have hgo : GalOver (kp L) M₀ := ⟨le_trans inf_le_left hLM, fun g _ k hk => hcj g k hk⟩
  obtain ⟨Γ₀, _, _, σ, hσ, hker, hon⟩ := FramedDeformation.NormalSubgroupQuotient.exists_quot (kp L) M₀ hgo hfdM
  have hdeep : ∀ g ∈ Gal (kp L), g ∈ Gal M₀ → ∀ i j, x ^ N ∣ (r g - 1) i j ∧ x ^ N ∣ (r' g - 1) i j :=
    fun g hg hgM => hN0 g hg (Gal_anti hN0M hgM)
  have hmono : ∀ L', FieldTower₃ L L' → Fd L' → Gal (kp L') ≤ Gal (kp L) :=
    fun L' htw hfd' => Gal_anti (T4 L L' fdL hfd' (T3 L L' htw)).1
  obtain ⟨L', rt, htw, hfd', hdisj, hrt, hrt1, ⟨N', hfdN', hN'⟩, hpth, hsurj⟩ :=
    FramedDeformation.TruncatedLiftCore.core (N := N) h0 h1 hm hx0 fdL hr hr' hpc hx2 hfdM hgo hLM hc4M hdeep hσ hker hon
      (T5 L fdL).2 hmono
  have hGL' : Gal L' = Gal (kp L') ⊓ Gal L := (T4 L L' fdL hfd' (T3 L L' htw)).2
  have rt_inv : ∀ g ∈ Gal (kp L'), rt g = 1 → rt g⁻¹ = 1 := fun g hg h => by
    have := hrt g⁻¹ ((Gal (kp L')).inv_mem hg) g hg
    rwa [inv_mul_cancel, hrt1, h, mul_one, eq_comm] at this
  let H : Subgroup G :=
    { carrier := {g | g ∈ Gal (kp L') ∧ rt g = 1 ∧ g ∈ Gal (AutomorphyLiftingStatement.cyc (l ^ N₁))}
      mul_mem' := fun {g k} hg hk => ⟨(Gal (kp L')).mul_mem hg.1 hk.1,
        by rw [hrt g hg.1 k hk.1, hg.2.1, hk.2.1, mul_one], (Gal _).mul_mem hg.2.2 hk.2.2⟩
      one_mem' := ⟨(Gal (kp L')).one_mem, hrt1, (Gal _).one_mem⟩
      inv_mem' := fun {g} hg => ⟨(Gal (kp L')).inv_mem hg.1, rt_inv g hg.1 hg.2.1, (Gal _).inv_mem hg.2.2⟩ }
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have := DworkFamily.M.MonodromyTraceIdentity.fd_cyc (N := l ^ N₁) (pow_pos hl _)
  obtain ⟨M, hfdM', hKM', hGM⟩ := T6 (kp L') H (N' ⊔ AutomorphyLiftingStatement.cyc (l ^ N₁)) inferInstance (fun g hg => hg.1)
    (fun g hg => ⟨hg.1, hN' g hg.1 (Gal_anti le_sup_left hg.2), Gal_anti le_sup_right hg.2⟩) (T5 L' hfd').1
  have inL : ∀ g ∈ Gal (kp L'), rt g = 1 → g ∈ Gal L := fun g hg h => by
    by_contra hn
    have := ((hpth g hg).1.2.1 hn).1
    rw [h] at this
    exact FramedDeformation.TruncatedLiftMain.one_blk hm this
  have hL'L : ∀ g ∈ Gal (kp L'), (g ∈ Gal L' ↔ g ∈ Gal L) := fun g hg => by
    rw [hGL']; exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
  refine ⟨L', M, rt, htw, hfd', fun g hg => ?_, hfdM', ⟨hKM', fun g hg k hk => ?_⟩, ?_, fun g hg => ?_,
    ⟨hrt, hrt1, fun g hg hgL => ?_, fun g hg hgL => ?_, fun hp g hg => (hpth g hg).1.2.2 hp⟩, hpth, ?_⟩
  · obtain ⟨h, hh, hhM⟩ := hdisj g hg
    exact ⟨h, hh, Gal_anti hYM hhM⟩
  · rw [hGM] at hk ⊢
    refine ⟨(Gal (kp L')).mul_mem ((Gal (kp L')).mul_mem hg hk.1) ((Gal (kp L')).inv_mem hg), ?_,
      @FramedDeformation.ConjStableClosure.conj_stable _ (DworkFamily.G.BaseFieldRootsOfUnity.normal_cyc _) g k hk.2.2⟩
    rw [hrt _ ((Gal (kp L')).mul_mem hg hk.1) _ ((Gal (kp L')).inv_mem hg), hrt g hg k hk.1, hk.2.1, mul_one,
      ← hrt g hg _ ((Gal (kp L')).inv_mem hg), mul_inv_cancel, hrt1]
  · intro y hy
    refine mem_of_fixed fun g hg => ?_
    rw [hGM] at hg
    have hgL' : g ∈ Gal L' := (hL'L g hg.1).2 (inL g hg.1 hg.2.1)
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgL' y hy
  · rw [hGM]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hg, h.1, h.2⟩⟩
  · exact ((hpth g hg).1.1 ((hL'L g hg).1 hgL))
  · exact ((hpth g hg).1.2.1 fun h => hgL ((hL'L g hg).2 h))
  · intro g₀ hg₀ γ hγ
    obtain ⟨g, hg, hgγ, hgM⟩ := hsurj g₀ hg₀ γ hγ
    exact ⟨g, hg, hgγ, Gal_anti hLM hgM, Gal_anti hcNM hgM⟩

end
end
section

theorem FramedDeformation.LinearPaths.pathEx_of_scal (h : FramedDeformation.T.Scal) : FramedDeformation.T.PathEx :=
  FramedDeformation.LinearPaths.PathExistence.pathEx_of (FramedDeformation.LinearPaths.pick_holds h FramedDeformation.LinearPaths.tower_holds)
    (FramedDeformation.LinearPaths.pLift_holds FramedDeformation.realise_holds FramedDeformation.LinearPaths.interp_holds FramedDeformation.LinearPaths.tower_holds FramedDeformation.LinearPaths.truncatedAndPowerSeriesRings_holds) FramedDeformation.LinearPaths.tower_holds
    FramedDeformation.LinearPaths.interp_holds FramedDeformation.LinearPaths.spanOfLifts_holds FramedDeformation.LinearPaths.firstBlockSpansLieAlgebra_holds FramedDeformation.LinearPaths.truncatedAndPowerSeriesRings_holds FramedDeformation.LinearPaths.cyclo_holds FramedDeformation.LinearPaths.pert_holds
end
section

theorem FramedDeformation.pathEx_holds : FramedDeformation.T.PathEx := FramedDeformation.LinearPaths.pathEx_of_scal FramedDeformation.scal_holds
end
