import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Pencil
import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.JetPresentation

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Filter Submodule MvPolynomial
open Algebra (adjoin)
open scoped NNReal

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {ι V 𝒜 W : Type} [Fintype ι] [Fintype V] [CommRing 𝒜] [Algebra 𝕜.int 𝒜] [CommRing W]

theorem exists_dvd_pow [Algebra 𝕜.int W] [Algebra.FiniteType 𝕜.int W] (r : IsLeftRegular (ℓ : W)) {u : W}
    (h : ∀ φ : W →ₐ[𝕜.int] Cl, (∀ a, ‖φ a‖₊ ≤ 1) → ‖φ u‖₊ < 1) : ∃ n, (ℓ : W) ∣ u ^ n := by
  let A := Localization.Away u
  obtain ⟨_, m, n, e⟩ := nullstellensatz 𝕜 (A := A) ⊥ _ (mem_span_singleton_self _) (h := 1) fun φ a _ _ => by
    have := mul_lt_one_of_lt_of_le (h (φ.comp (IsScalarTower.toAlgHom ..)) fun _ => a _) (a (IsLocalization.Away.invSelf u))
    simp [← nnnorm_mul, ← map_mul] at this
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.1 m
  obtain ⟨k, a, E⟩ := IsLocalization.Away.surj u v
  obtain ⟨j, H⟩ := IsLocalization.Away.exists_of_eq (S := A) u (a := ℓ ^ n * u ^ k) (b := ℓ ^ n * (ℓ * a)) <| by
    simp only [map_mul, map_pow, map_natCast, ← E]; linear_combination algebraMap W A u ^ k * Ideal.mem_bot.1 e
  exact ⟨j + k, u ^ j * a, r.pow n (by linear_combination H)⟩

theorem aeval_X_series (p : MvPolynomial ι 𝕜.int) : aeval (MvPowerSeries.X : ι → MvPowerSeries ι Cl) p = ↑(p.map 𝕜.int.subtype) := by
  induction p using MvPolynomial.induction_on <;> simp [*, MvPowerSeries.algebraMap_apply]; rfl

namespace Pencil

variable (L : Pencil 𝕜 ι V) (ζ : V → 𝒜)

structure Solves (χ : 𝒜 →+* W) (u : L.κ → W) (T : ι → W) : Prop where
  regular : IsLeftRegular (ℓ : W)
  rel (q : MvPolynomial L.κ 𝕜.int) : aeval L.u q = 0 → q.eval₂ (χ.comp (algebraMap ..)) u = 0
  eqn (b : ι) : ℓ ^ L.C * T b = u (L.y b none) + ∑ v, χ (ζ v) * u (L.y b v)

structure Family where
  E : Type
  [ring : CommRing E]
  [algebra : Algebra 𝒜 E]
  [algebra' : Algebra 𝕜.int E]
  [tower : IsScalarTower 𝕜.int 𝒜 E]
  u : L.κ → E
  T : ι → E
  solves : L.Solves ζ (algebraMap ..) u T
  gen : adjoin 𝒜 (.range T ∪ .range u) = ⊤
  lift {W : Type} [CommRing W] {χ : 𝒜 →+* W} {u' T'} : L.Solves ζ χ u' T' →
    ∃ φ : E →+* W, (∀ a, φ (algebraMap 𝒜 E a) = χ a) ∧ (∀ j, φ (u j) = u' j) ∧ ∀ b, φ (T b) = T' b

attribute [instance] Family.ring Family.algebra Family.algebra' Family.tower

theorem nonempty_family : Nonempty (L.Family ζ) := by
  let Q := MvPolynomial (ι ⊕ L.κ) 𝒜
  obtain ⟨I, e⟩ : ∃ I : Ideal Q, ∀ q, q ∈ I ↔ ∀ (W : Type) (_ : CommRing W) (χ : 𝒜 →+* W) (u T), L.Solves ζ χ u T → eval₂Hom χ (Sum.elim T u) q = 0 :=
    ⟨⨅ (W : Type) (_ : CommRing W) (χ : 𝒜 →+* W) (u) (T) (_ : L.Solves ζ χ u T), RingHom.ker (eval₂Hom χ (Sum.elim T u)), by simp [-coe_eval₂Hom]⟩
  have z (q) := (Ideal.Quotient.eq_zero_iff_mem (I := I)).trans (e q)
  refine ⟨Q ⧸ I, fun j => Ideal.Quotient.mk I (X (.inr j)), fun b => Ideal.Quotient.mk I (X (.inl b)), ⟨?_, fun q h => ?_, fun b => sub_eq_zero.1 ?_⟩, ?_,
    fun {W _ χ u T} s => ⟨Ideal.Quotient.lift I _ fun q m => (e q).1 m _ _ _ _ _ s, fun _ => eval₂_C .., fun _ => eval₂_X .., fun _ => eval₂_X ..⟩⟩
  · refine isLeftRegular_of_non_zero_divisor _ (Ideal.Quotient.mk_surjective.forall.2 fun q h => (z q).2 fun W _ χ u T s => s.regular ?_)
    simpa only [map_mul, map_natCast, mul_zero] using (z (ℓ * q)).1 h W _ χ u T s
  · refine Eq.trans ?_ ((z (q.eval₂ (algebraMap ..) (X ∘ .inr))).2 fun W _ χ u T s => ?_) <;> rw [eval₂_comp_left]
    · rfl
    · convert s.rel q h <;> ext; exacts [eval₂_C .., eval₂_X ..]
  · refine Eq.trans ?_ ((z ((ℓ : Q) ^ L.C * X (.inl b) - (X (.inr (L.y b none)) + ∑ v, MvPolynomial.C (ζ v) * X (.inr (L.y b v))))).2 fun W _ χ u T s => ?_)
    · simp only [map_sub, map_mul, map_pow, map_natCast, map_add, map_sum]; rfl
    · simp [-coe_eval₂Hom, s.eqn]
  · have := congrArg (Subalgebra.map (Ideal.Quotient.mkₐ 𝒜 I)) (adjoin_range_X (σ := ι ⊕ L.κ) (R := 𝒜))
    rwa [AlgHom.map_adjoin, ← Set.range_comp, Sum.range_eq, Algebra.map_top, (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective 𝒜 I)] at this

namespace Family

variable {L ζ} (F : L.Family ζ)

instance : Algebra.FiniteType 𝒜 F.E := ⟨Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union (Set.finite_range _), F.gen⟩⟩

theorem mem {S : Subring F.E} (c : ∀ a, algebraMap 𝒜 F.E a ∈ S) (u : ∀ j, F.u j ∈ S) (T : ∀ b, F.T b ∈ S) (g) : g ∈ S :=
  F.gen.ge.trans (Algebra.adjoin_le (S := ⟨S.toSubsemiring, c⟩) (Set.union_subset (Set.range_subset_iff.2 T) (Set.range_subset_iff.2 u))) trivial

theorem exists_num (j) : ∃ (n : ℕ) (p : MvPolynomial ι 𝕜.int), aeval MvPowerSeries.X p = (ℓ : 𝕜.int) ^ n • L.u j ∧ aeval (F.u ∘ L.x) p = ℓ ^ n * F.u j := by
  obtain ⟨δ, q⟩ := L.poly j
  obtain ⟨n, k⟩ := (mem_frac.1 (polys_le_frac (E := adjoin 𝕜.int (.range MvPowerSeries.X)) (fun i => Algebra.subset_adjoin ⟨i, rfl⟩) q)).exists
  obtain ⟨p, e : aeval _ _ = _⟩ := (Algebra.adjoin_range_eq_range_aeval 𝕜.int _).le k
  have := F.solves.rel (rename L.x p - (ℓ : 𝕜.int) ^ n • X j) (by simp [aeval_rename, Function.comp_def, L.u_x, e])
  rw [← IsScalarTower.algebraMap_eq, ← aeval_def, map_sub, aeval_rename, map_smul, aeval_X, ell_smul, sub_eq_zero] at this
  exact ⟨n, p, e, this⟩

variable [Algebra.FiniteType 𝕜.int 𝒜] (h : ∀ φ : 𝒜 →ₐ[𝕜.int] Cl, (∀ a, ‖φ a‖₊ ≤ 1) → L.Good (φ ∘ ζ))

include h

theorem nilpotent (j) : ∃ n, (ℓ : F.E) ∣ F.u j ^ n := by
  have : Algebra.FiniteType 𝕜.int F.E := .trans (S := 𝒜) ‹_› inferInstance
  refine exists_dvd_pow (𝕜 := 𝕜) F.solves.regular fun φ a => ?_
  obtain ⟨c, l, g⟩ := h (φ.comp (IsScalarTower.toAlgHom ..)) fun _ => a _
  let x (i) := φ (F.u (L.x i))
  have u (j) : ev (L.u j) x = φ (F.u j) := by
    obtain ⟨n, p, a, b⟩ := F.exists_num j
    refine mul_left_cancel₀ (pow_ne_zero n ell_ne) (Eq.trans (b := aeval x p) ?_ ?_)
    · simpa [aeval_X_series, int_smul] using! congr(ev $a.symm x)
    · simpa [comp_aeval_apply] using congrArg φ b
  have b (j) := u j ▸ a (F.u j)
  refine u j ▸ (g x (L.mem_points.2 ⟨fun i => ?_, b⟩) j).trans_lt l
  convert a (F.T i)
  rw [L.ev_T (L.lt_one b), inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ ell_ne)]
  simpa [u] using congrArg φ (F.solves.eqn i).symm

theorem exists_finset : ∃ b : Finset F.E, ∀ N : AddSubmonoid F.E, (∀ p : MvPolynomial ι 𝒜, ∀ e ∈ b, aeval F.T p * e ∈ N) → (∀ g : F.E, ℓ * g ∈ N) → ∀ g, g ∈ N := by
  classical
  choose n d using F.nilpotent h
  refine ⟨(box L.κ (Finset.univ.sup n)).image (mon F.u), fun N a b g => ?_⟩
  have m : g ∈ (adjoin 𝒜 (.range F.T ∪ .range F.u)).toSubmodule := F.gen.ge trivial
  rw [Algebra.adjoin_union_coe_submodule, adjoin_eq_span_mon, adjoin_eq_span_mon, span_mul_span] at m
  obtain ⟨k, c, v, rfl⟩ := mem_span_set'.1 m
  refine sum_mem fun i _ => ?_
  obtain ⟨_, _, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩ := v i
  by_cases m : q ∈ box L.κ (Finset.univ.sup n)
  · simpa [aeval_monomial, mon, Algebra.smul_def, mul_assoc] using a (monomial p (c i)) _ (Finset.mem_image_of_mem _ m)
  obtain ⟨j, l⟩ := not_forall.1 (mt mem_box.2 m)
  obtain ⟨g, e⟩ : ↑ℓ ∣ mon F.u q := ((d j).trans (pow_dvd_pow _ ((Finset.le_sup (by simp)).trans (not_lt.1 l)))).trans (Finset.dvd_prod_of_mem (fun j => F.u j ^ q j) (by simp))
  simpa [e, mul_left_comm] using b (c i • (mon F.T p * g))

end Family

end Pencil

end SteinbergForms.Deform.Tube
