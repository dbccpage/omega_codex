import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.EssentialFiniteness

noncomputable section
namespace SteinbergRankThree.Half.Nagata
open Function Polynomial

variable {O R A K : Type} [CommRing O] [CommRing R] [CommRing A] [Field K]

def Saturated (B : Subring A) : Prop :=
  ∀ (x : A) (G : B[X]), G.eval₂ B.subtype x = 0 → (∀ (k : Type) [Field k] (φ : B →+* k), G.map φ ≠ 0) → x ∈ B

theorem exists_weight {n : ℕ} (s : Finset (Fin (n + 1) →₀ ℕ)) :
    ∃ e : Fin (n + 1) → ℕ, e 0 = 1 ∧ (∀ i, e i ≠ 0) ∧ Set.InjOn (fun α : Fin (n + 1) →₀ ℕ => ∑ i, α i * e i) s := by
  obtain ⟨N, h⟩ : ∃ N, ∀ α ∈ s, ∀ i, α i < N + 1 := ⟨s.sup fun α => Finset.univ.sup α, fun α m i =>
    Nat.lt_succ_of_le (Finset.le_sup_of_le m (Finset.le_sup (Finset.mem_univ i)))⟩
  refine ⟨fun i => (N + 1) ^ i.1, by simp, by simp, fun α a β b e => Finsupp.ext fun i => ?_⟩
  have e : finFunctionFinEquiv (fun i => ⟨_, h α a i⟩) = finFunctionFinEquiv fun i => ⟨_, h β b i⟩ := Fin.ext e
  exact congrArg Fin.val (congrFun (finFunctionFinEquiv.injective e) i)

theorem aeval_ne_zero {σ : Type} [Fintype σ] {F : MvPolynomial σ K} (n : F ≠ 0) {p : σ → K[X]} (h : ∀ i, p i ≠ 0)
    (j : Set.InjOn (fun α : σ →₀ ℕ => ∑ i, α i * (p i).natDegree) F.support) : F.eval₂ C p ≠ 0 := by
  have d (α) (m : α ∈ F.support) : (C (F.coeff α) * ∏ i, p i ^ α i).degree = (∑ i, α i * (p i).natDegree : ℕ) := by
    have k (i) (_ : i ∈ Finset.univ) := pow_ne_zero (α i) (h i)
    rw [degree_C_mul (MvPolynomial.mem_support_iff.1 m), degree_eq_natDegree (Finset.prod_ne_zero_iff.2 k), natDegree_prod _ _ k]
    simp only [natDegree_pow]
  obtain ⟨α, m⟩ := MvPolynomial.support_nonempty.2 n
  rw [MvPolynomial.eval₂_eq', Ne, ← degree_eq_bot, degree_sum_eq_of_disjoint, Finset.sup_eq_bot_iff]
  · exact fun e => WithBot.coe_ne_bot ((d α m).symm.trans (e α m))
  · exact fun α a β b n e => n (j a.1 b.1 (Nat.cast_injective ((d α a.1).symm.trans (e.trans (d β b.1)))))

theorem exists_independent [IsDomain O] [IsPrincipalIdealRing O] [IsDomain A] [Algebra O A] [FaithfulSMul O A] {n : ℕ} (x : Fin n → A) :
    ∃ (m : ℕ) (y : Fin m → A), AlgebraicIndependent O y ∧
      ∀ B, Saturated B → (∀ c, algebraMap O A c ∈ B) → (∀ i, y i ∈ B) → ∀ i, x i ∈ B := by
  induction n with
  | zero => exact ⟨0, x, algebraicIndependent_empty_type_iff.2 (FaithfulSMul.algebraMap_injective ..), fun _ _ _ => id⟩
  | succ n ih =>
  by_cases h : AlgebraicIndependent O x
  · exact ⟨_, x, h, fun _ _ _ => id⟩
  obtain ⟨F, z : MvPolynomial.aeval x F = 0, p⟩ :=
    (RingHom.ker_isPrime _).exists_mem_prime_of_ne_bot (mt algebraicIndependent_iff_ker_eq_bot.2 h)
  obtain ⟨e, e₀, e₁, j⟩ := exists_weight F.support
  obtain ⟨m, y, a, H⟩ := ih fun i => x i.succ - x 0 ^ e i.succ
  refine ⟨m, y, a, fun B s o b => ?_⟩
  have b : ∀ i, x i - x 0 ^ e i ∈ B := Fin.cases (by simp [e₀]) (H B s o b)
  suffices k : x 0 ∈ B from fun i => by simpa using add_mem (b i) (pow_mem k (e i))
  let ι : O →+* B := (algebraMap O A).codRestrict B o
  refine s _ (F.eval₂ (C.comp ι) fun i => X ^ e i + C ⟨_, b i⟩) ?_ fun k _ φ => ?_
  · rw [← coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, ← z, MvPolynomial.aeval_def]
    congr 1 <;> ext <;> simp [ι]
  have n : F.map (φ.comp ι) ≠ 0 := fun n => by
    obtain ⟨c, q⟩ := IsPrincipalIdealRing.principal (RingHom.ker (φ.comp ι))
    have q (r) : φ.comp ι r = 0 ↔ c ∣ r := (SetLike.ext_iff.1 q r).trans Ideal.mem_span_singleton
    obtain u | u := p.irreducible.dvd_iff.1 ((MvPolynomial.C_dvd_iff_map_hom_eq_zero _ c q F).2 n)
    · simpa only [MvPolynomial.map_C, (q c).2 dvd_rfl, map_zero, not_isUnit_zero] using u.map (MvPolynomial.map (φ.comp ι))
    · obtain rfl : c = 0 := by simpa [z] using map_dvd (MvPolynomial.aeval x) u.dvd
      exact p.ne_zero (by simpa using u)
  have := aeval_ne_zero n (p := fun i => X ^ e i + C (φ ⟨_, b i⟩)) (fun i => (monic_X_pow_add_C _ (e₁ i)).ne_zero)
    (by simpa only [natDegree_X_pow_add_C] using j.mono (Finset.coe_subset.2 (MvPolynomial.support_map_subset _ F)))
  rw [MvPolynomial.eval₂_map] at this
  rw [← coe_mapRingHom, MvPolynomial.eval₂_comp_left]
  refine fun q => this (.trans ?_ q)
  congr 1 <;> ext1 <;> simp

theorem isUnit_iff {C : LocalSubring K} {V : ValuationSubring K} (l : C ≤ V.toLocalSubring) (c : C.1) : IsUnit c ↔ V.valuation c = 1 :=
  have := l.2; (isUnit_map_iff (Subring.inclusion l.1) c).symm.trans (V.valuation_eq_one_iff ⟨c, l.1 c.2⟩)

theorem not_isUnit_iff {C : LocalSubring K} {V : ValuationSubring K} (l : C ≤ V.toLocalSubring) (c : C.1) : ¬IsUnit c ↔ V.valuation c < 1 :=
  (isUnit_iff l c).not.trans (V.valuation_le_one ⟨c, l.1 c.2⟩).lt_iff_ne.symm

open IsLocalRing in
theorem root_mem {S : LocalSubring K} [IsIntegrallyClosedIn S.1 K] {V : ValuationSubring K} (l : S ≤ V.toLocalSubring) {x : K} (v : x ∈ V)
    (G : S.1[X]) (z : aeval x G = 0) (p : G.map (residue S.1) ≠ 0) : x ∈ S.1 := by
  obtain ⟨n, d⟩ : ∃ n, G.natDegree ≤ n := ⟨_, le_rfl⟩
  induction n generalizing G with
  | zero =>
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 d)
    obtain rfl : c = 0 := by simpa using z
    simp at p
  | succ n ih =>
    obtain d | d := Nat.le_succ_iff.1 d
    · exact ih G z p d
    obtain ⟨c, e : (c : K) = G.leadingCoeff * x⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := S.1)).1 (isIntegral_leadingCoeff_smul G x z)
    by_cases u : IsUnit G.leadingCoeff
    · obtain ⟨b, rfl⟩ := u.dvd (a := c)
      exact mul_left_cancel₀ (ZeroMemClass.coe_eq_zero.not.2 u.ne_zero) e ▸ b.2
    have w : ¬IsUnit c := (not_isUnit_iff l c).2 (by
      rw [e, map_mul]; exact mul_lt_of_lt_of_le_one ((not_isUnit_iff l _).1 u) (V.valuation_le_one ⟨x, v⟩))
    have q := G.eraseLead_add_C_mul_X_pow
    rw [d] at q; rw [← q] at z p
    refine ih (G.eraseLead + C c * X ^ n) ?_ ?_ (natDegree_add_le_of_degree_le (G.eraseLead_natDegree_le.trans (by omega)) (natDegree_C_mul_X_pow_le ..))
    · simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Nat.succ_eq_add_one] at z ⊢
      have e : algebraMap S.1 K c = algebraMap S.1 K G.leadingCoeff * x := e
      linear_combination z + x ^ n * e
    · simpa only [Polynomial.map_add, Polynomial.map_mul, map_C, (residue_eq_zero_iff _).2 u, (residue_eq_zero_iff _).2 w, map_zero, zero_mul] using p

theorem saturated {S : LocalSubring K} [IsIntegrallyClosedIn S.1 K] {V : ValuationSubring K} (l : S ≤ V.toLocalSubring) {f : A →+* K}
    (v : ∀ a, f a ∈ V) : Saturated (S.1.comap f) := fun x G z p =>
  root_mem l (v x) (G.map (f.restrict (S.1.comap f) S.1 fun _ => id))
    (by rw [aeval_def, eval₂_map, ← map_zero f, ← z, hom_eval₂]; rfl) (by rw [map_map]; apply p)

theorem exists_local (S : Subring K) [IsIntegrallyClosedIn S K] {V : ValuationSubring K} (l : S ≤ V.toSubring) :
    ∃ C : LocalSubring K, S ≤ C.1 ∧ C ≤ V.toLocalSubring ∧ IsIntegrallyClosedIn C.1 K ∧ ∀ x ∈ C.1, ∃ s ∈ S, V.valuation s = 1 ∧ s * x ∈ S := by
  let j : S →+* V := S.subtype.codRestrict V fun x => l x.2
  let P := (IsLocalRing.maximalIdeal V).comap j
  have p (s : S) : s ∈ P.primeCompl ↔ V.valuation s = 1 := not_not.trans (V.valuation_eq_one_iff (j s))
  let C := LocalSubring.ofPrime S P
  have a (x) : x ∈ C.1 ↔ ∃ s ∈ S, V.valuation s = 1 ∧ s * x ∈ S := by
    refine ⟨fun m => ?_, fun ⟨s, m, v, k⟩ => ?_⟩
    · obtain ⟨⟨y, s⟩, e⟩ := IsLocalization.surj P.primeCompl (S := (LocalSubring.ofPrime S P).1) ⟨x, m⟩
      have e : x * s.1.1 = y := congrArg Subtype.val e
      exact ⟨s, s.1.2, (p _).1 s.2, by rw [mul_comm, e]; exact y.2⟩
    · obtain ⟨y, e⟩ := (IsLocalization.map_units (LocalSubring.ofPrime S P).1 (M := P.primeCompl) ⟨⟨s, m⟩, (p _).2 v⟩).exists_left_inv
      have e : y * s = 1 := congrArg Subtype.val e
      simpa only [← mul_assoc, e, one_mul] using mul_mem y.2 (LocalSubring.le_ofPrime S P k)
  refine ⟨C, LocalSubring.le_ofPrime S P, ⟨fun x m => ?_, ⟨fun x u => ?_⟩⟩, Subring.isIntegrallyClosedIn_iff.2 fun x i => ?_, fun x => (a x).1⟩
  · obtain ⟨s, -, v, k⟩ := (a x).1 m
    exact V.mem_of_valuation_le_one x (by simpa [v] using V.valuation_le_one ⟨_, l k⟩)
  · obtain ⟨s, m, v, k⟩ := (a x).1 x.2
    have u : V.valuation x = 1 := (V.valuation_eq_one_iff _).1 u
    have n : x.1 ≠ 0 := fun e => by simp [e] at u
    exact .of_mul_eq_one ⟨x.1⁻¹, (a _).2 ⟨_, k, by simp [u, v], by rwa [mul_inv_cancel_right₀ n]⟩⟩ (Subtype.ext (mul_inv_cancel₀ n))
  · obtain ⟨s, i⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := (LocalSubring.ofPrime S P).1) P.primeCompl x i
    exact (a x).2 ⟨s, s.1.2, (p _).1 s.2, Subring.isIntegrallyClosedIn_iff.1 ‹_› i⟩

variable [IsDomain A] [Algebra A K] [IsFractionRing A K]

def IsConductor (K : Type) [Field K] [Algebra A K] (d : A) : Prop := d ≠ 0 ∧ ∀ (l : A) (f : K),
  (∀ V : ValuationSubring K, (∀ a, algebraMap A K a ∈ V) → V.valuation (algebraMap A K l) < 1 → f ∈ V) →
    ∃ u c : A, algebraMap A K c = d • (1 - l * u) • f

theorem exists_isConductor_of [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [CharZero R] [Algebra R A] [FaithfulSMul R A]
    [Algebra.FiniteType R A] [Algebra R K] [IsScalarTower R A K] (H : ∀ B, Saturated B → (∀ r, algebraMap R A r ∈ B) → ∀ a, a ∈ B) :
    ∃ d : A, IsConductor K d := by
  have key (V : ValuationSubring K) (v : ∀ a, algebraMap A K a ∈ V) : ∃ C : LocalSubring K, (∀ a, algebraMap A K a ∈ C.1) ∧
      C ≤ V.toLocalSubring ∧ IsIntegrallyClosedIn C.1 K ∧ ∀ x ∈ C.1, ∃ s, IsIntegral R s ∧ V.valuation s = 1 ∧ IsIntegral R (s * x) := by
    have : IsIntegrallyClosedIn (integralClosure R K).toSubring K := inferInstanceAs (IsIntegrallyClosedIn (integralClosure R K) K)
    have : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
    obtain ⟨C, a, b, c, d⟩ := exists_local (integralClosure R K).toSubring (V := V)
      (Subring.integralClosure_le_iff.2 fun r => IsScalarTower.algebraMap_apply R A K r ▸ v _)
    exact ⟨C, H _ (saturated b v) fun r => a (IsScalarTower.algebraMap_apply R A K r ▸ isIntegral_algebraMap), b, c, d⟩
  have : FaithfulSMul R K := .trans R A K
  have : Algebra.IsAlgebraic R A := ⟨fun x => by
    obtain ⟨C, a, -, -, d⟩ := key ⊤ fun _ => trivial
    obtain ⟨s, i, v, j⟩ := d _ (a x)
    exact (isAlgebraic_algebraMap_iff (IsFractionRing.injective A K)).1
      (.of_mul (mem_nonZeroDivisors_of_ne_zero (by rintro rfl; simp at v)) i.isAlgebraic j.isAlgebraic)⟩
  have : Module.Finite R (integralClosure R K) := by
    let := FractionRing.liftAlgebra R K
    have := IsLocalization.isAlgebraic K (nonZeroDivisors A)
    have := Algebra.IsAlgebraic.trans R A K
    have : Algebra.IsAlgebraic (FractionRing R) K := .extendScalars (IsFractionRing.injective R _)
    have := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
    have := Algebra.EssFiniteType.comp R A K
    have := Algebra.EssFiniteType.of_comp R (FractionRing R) K
    have : Module.Finite (FractionRing R) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
    exact IsIntegralClosure.finite R (FractionRing R) K _
  obtain ⟨B, g, b⟩ : ∃ B : Subalgebra A K, B.toSubmodule.FG ∧ ∀ x, IsIntegral R x → x ∈ B := by
    obtain ⟨s, e⟩ : (integralClosure R K).toSubmodule.FG := Module.Finite.iff_fg.1 this
    exact ⟨Algebra.adjoin A s, fg_adjoin_of_finite s.finite_toSet fun x m => IsIntegral.tower_top (R := R) (e.le (Submodule.subset_span m)),
      fun x i => (Submodule.span_le (p := (Algebra.adjoin A (s : Set K)).toSubmodule.restrictScalars R)).2 Algebra.subset_adjoin (e.ge i)⟩
  have : Module.Finite A B := Module.Finite.iff_fg.2 g
  obtain ⟨d, n, D⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors A) g
  refine ⟨d, nonZeroDivisors.ne_zero n, fun l f h => ?_⟩
  let J : Ideal B := ⟨⟨⟨{s | s * f ∈ B}, fun {x y} a b => by simpa [add_mul] using add_mem (s := B) a b⟩, by simp⟩,
    fun c x m => by simpa [mul_assoc] using mul_mem c.2 m⟩
  suffices e : Ideal.span {l} ⊔ J.under A = ⊤ by
    obtain ⟨u, s, m, e⟩ := Ideal.mem_span_singleton_sup.1 (e.ge (Submodule.mem_top (x := 1)))
    exact ⟨u, D _ (by rw [show 1 - l * u = s by linear_combination -e, Algebra.smul_def]; exact m)⟩
  by_contra n
  obtain ⟨M, _, m⟩ := Ideal.exists_le_maximal _ n
  obtain ⟨Q, j, q, rfl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral M J (le_sup_right.trans m)
  obtain ⟨V, v, w⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B.toSubring) Q q.ne_top
  obtain ⟨C, a, c, _, k⟩ := key V fun a => v (B.algebraMap_mem a)
  obtain ⟨s, i, e, t⟩ := k f <| by_contra fun n => by
    obtain ⟨W, c', n⟩ := LocalSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn n
    exact n (h W (fun x => c'.1 (a x)) ((not_isUnit_iff c' ⟨_, a l⟩).1 ((not_isUnit_iff c _).2
      (w ⟨algebraMap A B l, m (Ideal.mem_sup_left (Ideal.mem_span_singleton_self l)), rfl⟩))))
  exact (w ⟨⟨s, b s i⟩, j (b _ t), rfl⟩ : V.valuation s < 1).ne e

variable (O A K) in
theorem exists_isConductor [IsDomain O] [IsPrincipalIdealRing O] [CharZero O] [Algebra O A] [FaithfulSMul O A] [Algebra.FiniteType O A] :
    ∃ d : A, IsConductor K d := by
  obtain ⟨n, φ, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType O A›
  obtain ⟨m, y, i, h⟩ := exists_independent (O := O) fun i => φ (.X i)
  let : Algebra (MvPolynomial (Fin m) O) A := (MvPolynomial.aeval y).toRingHom.toAlgebra
  let : Algebra (MvPolynomial (Fin m) O) K := ((algebraMap A K).comp (algebraMap _ A)).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin m) O) A K := .of_algebraMap_eq' rfl
  have : IsScalarTower O (MvPolynomial (Fin m) O) A := .of_algebraMap_eq fun c => ((MvPolynomial.aeval y).commutes c).symm
  have : FaithfulSMul (MvPolynomial (Fin m) O) A := (faithfulSMul_iff_algebraMap_injective ..).2 i
  have := Algebra.FiniteType.of_restrictScalars_finiteType O (MvPolynomial (Fin m) O) A
  refine exists_isConductor_of (R := MvPolynomial (Fin m) O) fun B b (r : ∀ r : MvPolynomial _ O, MvPolynomial.aeval y r ∈ B) => s.forall.2 fun F => ?_
  have o (c) : algebraMap O A c ∈ B := by simpa using r (.C c)
  rw [MvPolynomial.aeval_unique φ]
  exact MvPolynomial.eval₂_mem (fun _ _ => o _) (h B b o fun i => by simpa using r (.X i))

end SteinbergRankThree.Half.Nagata
