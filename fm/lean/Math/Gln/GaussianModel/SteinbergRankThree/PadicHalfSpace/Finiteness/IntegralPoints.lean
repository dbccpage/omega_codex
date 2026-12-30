import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Integers
import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set Filter

section
variable {R A : Type*} [CommRing R] [CommRing A]

theorem eq_of_primes_contain [IsDomain A] [IsNoetherianRing A] {M Q : Ideal A} [M.IsPrime] [Q.IsPrime] {t : A} (n : t ≠ 0)
    (h : ∀ Q ≤ M, Q.IsPrime → Q ≠ ⊥ → t ∈ Q) (l : Q ≤ M) (b : Q ≠ ⊥) : Q = M := by
  have krull {x : A} {P Q : Ideal A} (m : P ∈ (Ideal.span {x}).minimalPrimes) (_ : Q.IsPrime) (l : Q ≤ P) (b : Q ≠ ⊥) : Q = P := by
    have := m.1.1
    refine l.eq_of_not_lt fun l => ?_
    have k := (Ideal.height_le_iff (n := 1)).1 (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ m) Q ‹_› l
    exact b (by simpa [Ideal.height_eq_zero_iff_eq_bot] using k)
  have below {x : A} {P : Ideal A} (_ : P.IsPrime) (m : x ∈ P) := Ideal.exists_minimalPrimes_le (P.span_singleton_le_iff_mem.2 m)
  obtain ⟨P, m, k⟩ := (Ideal.subset_union_prime_finite (f := id) (I := M) (Ideal.span {t}).finite_minimalPrimes_of_isNoetherianRing ⊥ ⊥
      fun _ m _ _ => m.1.1).1 fun x m => by
    obtain rfl | n := eq_or_ne x 0
    · exact mem_biUnion (below ‹_› (h Q l ‹_› b)).choose_spec.1 (zero_mem _)
    obtain ⟨P, p, l⟩ := below ‹_› m
    have m := P.span_singleton_le_iff_mem.1 p.1.2
    obtain ⟨S, s, k⟩ := below p.1.1 (h P l p.1.1 (by rintro rfl; exact n m))
    obtain rfl := krull p s.1.1 k (by rintro rfl; simpa [‹t ≠ 0›] using s.1.2)
    exact mem_biUnion s m
  exact l.antisymm (k.trans (krull m ‹_› (l.trans k) b).ge)

theorem zariski_of_isolated [Algebra R A] [Algebra.FiniteType R A] (M : Ideal A) [m : M.IsMaximal] [(M.under R).IsMaximal]
    (h : ∀ Q ≤ M, Q.IsPrime → M.under R ≤ Q.under R → Q = M) : Algebra.ZariskisMainProperty R M := by
  let I := (M.under R).map (algebraMap R A)
  let := Ideal.Quotient.field (M.under R)
  have l : I ≤ M := Ideal.map_comap_le
  have m : (M.map (Ideal.Quotient.mk I)).IsMaximal := .map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by simpa)
  have : Algebra.FiniteType (R ⧸ M.under R) (A ⧸ I) := .of_restrictScalars_finiteType R ..
  have := Algebra.FiniteType.isNoetherianRing (R ⧸ M.under R) (A ⧸ I)
  have : IsJacobsonRing (A ⧸ I) := isJacobsonRing_of_finiteType (A := R ⧸ M.under R)
  have := Algebra.QuasiFiniteAt.of_isOpen_singleton (R := R ⧸ M.under R) ⟨_, m.isPrime⟩ <| by
    have e := (PrimeSpectrum.isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing ⟨_, m.isPrime⟩) _ (.head _) _ (.tail _ (.tail _ (.head _)))
    refine e.2 ⟨(PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 m, PrimeSpectrum.stableUnderGeneralization_singleton.2
      ⟨⟨m.isPrime, bot_le⟩, fun Q ⟨_, _⟩ k => Ideal.map_le_of_le_comap (h _ ?_ inferInstance ?_).ge⟩⟩
    · exact (Ideal.comap_mono k).trans (Ideal.comap_map_mk l).le
    · exact Ideal.le_comap_of_map_le (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _))
  have : Algebra.WeaklyQuasiFiniteAt R M := .trans R (R ⧸ M.under R) _
  exact .of_finiteType_of_weaklyQuasiFiniteAt M

end

variable [Datum] (𝕜 : Coef) {A : Type} [CommRing A] [Algebra 𝕜.int A] [Algebra.FiniteType 𝕜.int A]

theorem Coef.mem_prime_iff {Q : Ideal (integralClosure 𝕜.int Cl)} (p : Q.IsPrime) (l : ↑ℓ ∈ Q) (x) : x ∈ Q ↔ ‖x.1‖₊ < 1 := by
  have div {x y} (m : x ∈ Q) (h : ‖y.1‖₊ ≤ ‖x.1‖₊) : y ∈ Q := Q.mem_of_dvd ⟨⟨y.1 / x.1, isIntegral_iff.2 <| by
    rw [nnnorm_div]; exact div_le_one_of_le₀ h zero_le⟩, Subtype.ext (mul_div_cancel_of_imp' fun e => by simpa [e] using h).symm⟩ m
  refine ⟨fun m => not_le.1 fun h => p.one_notMem (div m (by simpa)), fun h => ?_⟩
  obtain ⟨n, h⟩ := NNReal.exists_pow_lt_of_lt_one (inv_pos.2 ell_pos) h
  exact p.mem_of_pow_mem n (div l (by simpa using h.le))

theorem exists_embedding [IsDomain A] (M : Ideal A) [M.IsMaximal] (l : ↑ℓ ∈ M) (n : (ℓ : A) ≠ 0) (h : ∀ Q ≤ M, Q.IsPrime → ↑ℓ ∈ Q → Q = M) :
    ∃ φ : A →ₐ[𝕜.int] Cl, Injective φ ∧ ∀ a, ‖φ a‖₊ ≤ 1 ∧ (a ∈ M → ‖φ a‖₊ < 1) := by
  have u : ↑ℓ ∈ M.under 𝕜.int := by simpa
  have := Ideal.IsPrime.isMaximal (p := M.under 𝕜.int) inferInstance fun e => by simp [e, NeZero.ne] at u
  obtain ⟨r, o, i, z⟩ := Algebra.zariskisMainProperty_iff.1 <| zariski_of_isolated M fun Q a b c => h Q a b (by simpa using c u)
  have := 𝕜.faithfulSMul n
  have : Algebra.IsAlgebraic 𝕜.int A := ⟨fun x => let ⟨m, k⟩ := z x
    .of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m (by rintro rfl; simp at o))) (i.pow m).isAlgebraic k.isAlgebraic⟩
  have φ : A →ₐ[𝕜.int] Cl := IsAlgClosed.lift
  have inj : Injective φ := (injective_iff_map_eq_zero _).2 fun a e => by_contra fun n => by
    obtain ⟨c, n, d⟩ := (this.1 a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
    simpa [e, n] using map_dvd φ d
  obtain ⟨Q, e⟩ := RingHom.IsIntegral.comap_surjective (f := φ.mapIntegralClosure.toRingHom)
    (.tower_top (algebraMap 𝕜.int _) _ (by simpa using algebraMap_isIntegral_iff.2 inferInstance))
    (fun a b e => Subtype.ext (inj congr($e))) ⟨M.under _, inferInstance⟩
  have e (x) : φ.mapIntegralClosure x ∈ Q.1 ↔ x.1 ∈ M := SetLike.ext_iff.1 congr(($e).1) x
  have key {x} (i : IsIntegral 𝕜.int x) : x ∈ M ↔ ‖φ x‖₊ < 1 := (e ⟨x, i⟩).symm.trans (𝕜.mem_prime_iff Q.2 (by simpa using (e ℓ).2 l) _)
  have one : ‖φ r‖₊ = 1 := (Coef.isIntegral_iff.1 (i.map φ)).eq_of_not_lt (mt (key i).2 o)
  refine ⟨φ, inj, fun a => ?_⟩
  obtain ⟨m, k⟩ := z a
  simpa [one] using And.intro (Coef.isIntegral_iff.1 (k.map φ)) fun m => (key k).1 (M.mul_mem_left _ m)

theorem nullstellensatz (I J : Ideal A) (l : (ℓ : A) ∈ J) {h : A}
    (H : ∀ φ : A →ₐ[𝕜.int] Cl, (∀ a, ‖φ a‖₊ ≤ 1) → (∀ a ∈ J, ‖φ a‖₊ < 1) → (∀ a ∈ I, φ a = 0) → φ h = 0) :
    ∃ u ∈ J, ∃ n : ℕ, (1 - u) * (ℓ * h) ^ n ∈ I := by
  have := Algebra.FiniteType.isNoetherianRing 𝕜.int A
  by_contra! N
  let S : Submonoid A := ⟨⟨{x | ∃ u ∈ J, ∃ n : ℕ, (1 - u) * (ℓ * h) ^ n = x}, by
    rintro _ _ ⟨u, a, m, rfl⟩ ⟨v, b, n, rfl⟩; exact ⟨_, add_mem a (J.mul_mem_left (1 - u) b), m + n, by ring⟩⟩, 0, zero_mem _, 0, by simp⟩
  obtain ⟨P, p, i, d⟩ := I.exists_le_prime_disjoint S (disjoint_right.2 fun _ ⟨u, m, n, e⟩ => e ▸ N u m n)
  replace d (u m n) := disjoint_right.1 d ⟨u, m, n, rfl⟩
  obtain ⟨M, m, j⟩ := (P ⊔ J).exists_le_maximal fun e => by
    obtain ⟨x, a, u, b, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 e)
    exact d u b 0 (by simpa [← eq_sub_of_add_eq e])
  obtain ⟨P, ⟨p, i, k, n⟩, top⟩ := exists_maximal_of_wellFoundedGT (fun P : Ideal A => P.IsPrime ∧ I ≤ P ∧ P ≤ M ∧ ℓ * h ∉ P)
    ⟨P, p, i, le_sup_left.trans j, by simpa using d 0 (zero_mem _) 1⟩
  let π := Ideal.Quotient.mk P
  replace j {a} (m : a ∈ J) := Ideal.mem_map_of_mem π (j (Ideal.mem_sup_right m))
  replace n : ℓ * π h ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.1 n
  have : (M.map π).IsMaximal := .map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by simpa [π])
  obtain ⟨φ, inj, b⟩ := exists_embedding 𝕜 (M.map π) (j l) (left_ne_zero_of_mul n) fun Q a _ c => by
    refine eq_of_primes_contain n (fun Q a _ b => by_contra fun c => b ?_) a (by rintro rfl; exact left_ne_zero_of_mul n c)
    have l : P ≤ Q.comap π := Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)
    rw [← Q.map_comap_of_surjective π Ideal.Quotient.mk_surjective]
    exact Ideal.map_mk_eq_bot_of_le (top ⟨inferInstance, i.trans l, (Ideal.comap_mono a).trans (Ideal.comap_map_mk k).le, c⟩ l)
  exact right_ne_zero_of_mul n <| (map_eq_zero_iff φ inj).1 <| H (φ.comp (Ideal.Quotient.mkₐ _ P)) (fun _ => (b _).1)
    (fun _ m => (b _).2 (j m)) fun a m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 (i m)]

end SteinbergRankThree.Half
