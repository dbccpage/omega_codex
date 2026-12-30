import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.LocalNorms
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.PadicCompletion

noncomputable section
namespace SteinbergForms.Hasse
open NumberField IsDedekindDomain Ideal
open GaussianFoundations.Ideles hiding ord
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {p n : ℕ} [prime : Fact p.Prime] {σ : Gal(K/F)} {v : Place F}

def IsFrobenius (p : ℕ) (σ : K → K) : Prop := ∀ x, IsIntegral ℤ x → IsIntegral ℤ ((σ x - x ^ p) / p)

theorem isIntegral_div_iff {x : 𝓞 K} : IsIntegral ℤ ((x : K) / p) ↔ (p : 𝓞 K) ∣ x := by
  have z : (p : K) ≠ 0 := Nat.cast_ne_zero.2 prime.1.ne_zero
  exact ⟨fun h => ⟨⟨_, h⟩, RingOfIntegers.ext (mul_div_cancel₀ _ z).symm⟩, fun ⟨y, e⟩ => by simpa [e, z] using y.isIntegral_coe⟩

theorem isFrobenius_iff : IsFrobenius p σ ↔ ∀ x : 𝓞 K, (p : 𝓞 K) ∣ σ • x - x ^ p :=
  ⟨fun h x => isIntegral_div_iff.1 (h x x.2), fun h x i => isIntegral_div_iff.2 (h ⟨x, i⟩)⟩

theorem absNorm_sub_dvd {P : Ideal (𝓞 K)} [P.IsMaximal] {q : ℕ} (z : q ≠ 0) (h : ∀ x, x - x ^ q ∈ P) : P.absNorm - 1 ∣ q - 1 := by
  let := Ideal.Quotient.field P
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  rw [show P.absNorm = Fintype.card (𝓞 K ⧸ P) from Nat.card_eq_fintype_card (α := 𝓞 K ⧸ P), ← FiniteField.forall_pow_eq_one_iff]
  intro x
  obtain ⟨y, e⟩ := Ideal.Quotient.mk_surjective x.1
  rw [← mul_eq_right (b := x), pow_sub_one_mul z, Units.ext_iff, Units.val_pow_eq_pow_val, ← e]
  exact (Ideal.Quotient.eq.2 (h y)).symm

theorem absNorm_eq_pow {P : Ideal (𝓞 K)} (m : (p : 𝓞 K) ∈ P) : ∃ f, P.absNorm = p ^ f := by
  have := absNorm_dvd_absNorm_of_le (P.span_singleton_le_iff_mem.2 m)
  rw [absNorm_span_natCast, Nat.dvd_prime_pow prime.1] at this
  exact this.imp fun _ => And.right

namespace IsFrobenius

theorem comap {L : Type} [Field L] {τ : L → L} {σ : K → K} (h : IsFrobenius p τ) (f : K →+* L) (e : ∀ x, τ (f x) = f (σ x)) : IsFrobenius p σ :=
  fun x i => (isIntegral_algHom_iff f.toIntAlgHom f.injective).1 (by simpa [e] using h _ (i.map f.toIntAlgHom))

variable (h : IsFrobenius p σ)
include h

theorem base : IsFrobenius p (1 : Gal(F/F)) := h.comap (algebraMap F K) σ.commutes

theorem mem {P : Ideal (𝓞 K)} (m : (p : 𝓞 K) ∈ P) (x) : σ • x - x ^ p ∈ P := P.mem_of_dvd (isFrobenius_iff.1 h x) m

theorem pow_mem {P : Ideal (𝓞 K)} (m : (p : 𝓞 K) ∈ P) (k : ℕ) (x) : σ ^ k • x - x ^ p ^ k ∈ P := by
  rw [← Ideal.Quotient.eq]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (h.mem m _), map_pow, ih, ← map_pow, ← pow_mul, pow_succ]

theorem notMem_sq (P : Ideal (𝓞 K)) [m : P.IsMaximal] : (p : 𝓞 K) ∉ P ^ 2 := fun k => by
  have r : (span {(p : 𝓞 K)}).IsRadical := (Ideal.isRadical_iff_pow_one_lt p prime.1.one_lt).2 fun x k => by
    have := mem_span_singleton.1 ((Submodule.sub_mem_iff_left _ k).1 (h.mem (mem_span_singleton_self _) x))
    simpa only [mem_span_singleton, map_natCast, MulSemiringAction.toRingHom_apply _ _ _ (σ • x), inv_smul_smul] using map_dvd (MulSemiringAction.toRingHom _ _ σ⁻¹) this
  have s : Squarefree (span {(p : 𝓞 K)}) := IsRadical.squarefree (by simp [prime.1.ne_zero]) fun k I d =>
    dvd_iff_le.2 fun x m => r ⟨k, le_of_dvd d (pow_mem_pow m k)⟩
  exact m.ne_top (isUnit_iff.1 (s P (sq P ▸ dvd_span_singleton.2 k)))

variable (m : (p : 𝓞 F) ∈ v.asIdeal)
include m

theorem pnorm_eq : pnorm v = p := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt prime.1.one_lt) (absNorm_sub_dvd (P := v.asIdeal) prime.1.ne_zero (h.base.mem m))
  obtain ⟨f, e⟩ := absNorm_eq_pow m
  have l := one_lt_pnorm v
  have := Nat.le_self_pow (n := f) (by rintro rfl; exact l.ne' e) p
  unfold pnorm at *; omega

theorem norm_eq : ‖(p : v.adicCompletion F)‖ = (p : ℝ)⁻¹ := by
  have k := norm_le_pow_iff v p
  obtain ⟨n, e⟩ := exists_norm_eq_zpow (Nat.cast_ne_zero (R := v.adicCompletion F).2 prime.1.ne_zero)
  simp only [map_natCast, e, ← zpow_natCast, inv_zpow', zpow_le_zpow_iff_right₀ (one_lt_pnorm' v)] at k
  have a := (k 1).2 (by simpa)
  have b := mt (k 2).1 (h.base.notMem_sq _)
  rw [e, show n = -1 by omega, zpow_neg_one, h.pnorm_eq m]

theorem ord_eq : ord v p = 1 := (norm_eq_iff (Nat.cast_ne_zero.2 prime.1.ne_zero) (-1)).1 (by rw [map_natCast, h.norm_eq m, h.pnorm_eq m, zpow_neg_one])

theorem norm_eq_iff {a : F} : (‖algebraMap F (v.adicCompletion F) a‖ = p ↔ ord v a = -1) ∧ (‖algebraMap F (v.adicCompletion F) a‖ = (p : ℝ)⁻¹ ↔ ord v a = 1) := by
  obtain rfl | z := eq_or_ne a 0
  · simp only [map_zero, norm_zero]; simp [eq_comm, prime.1.ne_zero]
  simpa only [h.pnorm_eq m, zpow_one, zpow_neg_one, neg_neg] using And.intro (Hasse.norm_eq_iff (v := v) z 1) (Hasse.norm_eq_iff (v := v) z (-1))

theorem exists_equiv : ∃ φ : ℚ_[p] ≃+* v.adicCompletion F, ∀ x, ‖φ x‖ = ‖x‖ := SteinbergRankThree.Places.exists_padicEquiv (h.pnorm_eq m) (h.norm_eq m)

theorem unramified [IsGalois F K] : Unramified K v := fun P _ o g k => by
  have e : P.ramificationIdx (𝓞 F) = 1 := by
    rw [← ramificationIdx'_eq_ramificationIdx v.asIdeal P v.ne_bot]
    exact ramificationIdx'_spec (by simpa using map_le_of_le_comap o.1.le) fun l => h.notMem_sq P (l (by simpa using mem_map_of_mem (algebraMap _ (𝓞 K)) m))
  have := card_inertia_eq_ramificationIdxIn (G := Gal(K/F)) v.asIdeal P
  rw [ramificationIdxIn_eq_ramificationIdx v.asIdeal P Gal(K/F), e, Subgroup.card_eq_one] at this
  exact this.le k

theorem deg_eq (g : Generates σ n) : deg K v = n := by
  have := g.isGalois
  obtain ⟨P, x, o⟩ := v.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
  refine Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ?_) (g.2 ▸ orderOf_dvd_of_pow_eq_one (h.unramified m P x o _ fun x => ?_))
  · simpa [g.1] using (IsNorm.pow_finrank (K := K) (R := v.adicCompletion F) (uniformiser v : F)).dvd
  let := Ideal.Quotient.field P
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  have c : p ^ deg K v = Fintype.card (𝓞 K ⧸ P) := by
    rw [← h.pnorm_eq m, Hasse.deg_eq P, absNorm_pow_inertiaDeg]; exact Nat.card_eq_fintype_card (α := 𝓞 K ⧸ P)
  rw [← Ideal.Quotient.eq, Ideal.Quotient.eq.2 (h.pow_mem (by simpa using (mem_of_liesOver P _ _).1 m) _ x), map_pow, c, FiniteField.pow_card]

theorem isNormAt_iff (g : Generates σ n) {b : F} : IsNormAt K v b ↔ (n : ℤ) ∣ ord v b :=
  have := g.isGalois
  h.deg_eq m g ▸ ⟨IsNorm.dvd, (h.unramified m).isNorm⟩

end IsFrobenius
end SteinbergForms.Hasse
