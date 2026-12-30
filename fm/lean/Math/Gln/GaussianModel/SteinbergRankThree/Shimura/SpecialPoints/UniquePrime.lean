import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.FixedPoints
import Gln.GaussianModel.SteinbergRankThree.Shimura.Ideles.Defs

noncomputable section
namespace SteinbergRankThree.Special
open Half GaussianFoundations.Ideles Polynomial NumberField

variable [Datum] (x : Special)

theorem padicPlace_embL : padicPlace embL = lam := (padicPlace_eq_iff _).2 fun a => by rw [norm_embL, norm_int_lt_iff]

theorem inert_incl {a} (n : x.incl a ∉ (⊥ : Subalgebra E D)) : Inert (x.incl a) :=
  have ⟨_, m, i⟩ := x.exists_inert
  ⟨n, fun b c => i.2 b ((x.mem_field_iff m i.1).1 ((x.mem_field_iff (x.incl_mem a) n).2 c))⟩

theorem norm_eig_pow (a) : ‖x.eig a‖ ^ 3 = ‖embL (divisionReducedNorm (x.incl a))‖ := by
  by_cases n : x.incl a ∈ (⊥ : Subalgebra E D)
  · obtain ⟨b, e⟩ := Algebra.mem_bot.1 n
    obtain rfl := x.incl_injective ((x.incl.commutes b).trans e)
    simp
  · have := minpoly.eq_of_irreducible_of_monic (x := x.eig a) (x.inert_incl n).irreducible (by
      rw [aeval_def, eval₂_map, ← qbar.map_zero, ← x.eval₂_poly a, hom_eval₂]
      exact eval₂_congr (RingHom.ext (by simp [embE])) (by simp) rfl) ((monic_poly _).map _)
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, ← this, natDegree_map, natDegree_poly, one_div,
      Real.rpow_inv_natCast_pow (norm_nonneg _) three_ne_zero]
    simp [poly]

theorem norm_reducedNorm_incl_eq_prod {a} (n : a ≠ 0) :
    ‖embL (divisionReducedNorm (x.incl a))‖ = ∏ w ∈ (finite_primeUnder (algebraMap E x.F) lam).toFinset, ‖algebraMap x.F (w.adicCompletion x.F) a‖ := by
  simpa only [diag_val, Units.val_mk0, adeleNorm_algebraMap, ev_algebraMap, reducedNorm_incl_eq_norm, norm_embL]
    using norm_ev_adeleNorm (algebraMap E x.F) lam (diag (.mk0 a n))

theorem le_pnorm {w : Place x.F} (h : primeUnder (algebraMap E x.F) w = lam) : (ℓ : ℝ) ^ 3 ≤ pnorm w := by
  obtain ⟨a, -, k⟩ := exists_near (finite_primeUnder (algebraMap E x.F) lam).toFinset (primeIdele w) (inv_pos.2 (pnorm_pos w))
  have e (v) (m : v ∈ (finite_primeUnder (algebraMap E x.F) lam).toFinset) : ‖algebraMap x.F (v.adicCompletion x.F) a‖ = ‖ev v (primeIdele w).1‖ := by
    refine (norm_neg _).symm.trans (IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_left ?_)).symm
    rw [← sub_eq_add_neg, ← dist_eq_norm]; refine (k v m).trans_le ?_
    obtain rfl | n := eq_or_ne v w
    · simp
    · rw [ev_primeIdele_ne n, norm_one]; exact inv_le_one_of_one_le₀ (one_lt_pnorm' w).le
  have n : a ≠ 0 := by rintro rfl; exact (norm_ev_pos w (primeIdele w)).ne (by rw [← e w (by simpa), map_zero, norm_zero])
  obtain ⟨j, d⟩ : 3 ∣ (embL (divisionReducedNorm (x.incl a))).valuation := have ⟨b, i⟩ := x.exists_generator; i.2 _ ((Commute.all a b).map _)
  have p := x.norm_reducedNorm_incl_eq_prod n
  rw [Finset.prod_congr rfl e, Finset.prod_eq_single_of_mem w (by simpa) fun v _ n => by rw [ev_primeIdele_ne n, norm_one],
    Padic.norm_eq_zpow_neg_valuation (by simpa), d, norm_ev_primeIdele, zpow_neg, inv_inj] at p
  have l : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt
  have := (one_lt_zpow_iff_right₀ l).1 (p ▸ one_lt_pnorm' w)
  exact (zpow_le_zpow_right₀ l.le (m := 3) (by omega)).trans_eq p

theorem exists_inert_prime : ∃ v : Place x.F, (∀ w, primeUnder (algebraMap E x.F) w = lam ↔ w = v) ∧ pnorm v = ℓ ^ 3 := by
  obtain ⟨v, h⟩ := primeUnder_surjective (algebraMap E x.F) lam
  have l : (1 : ℝ) < ℓ ^ 3 := one_lt_pow₀ (Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt) three_ne_zero
  have p := x.norm_reducedNorm_incl_eq_prod (a := algebraMap E _ ℓ) (by simp [NeZero.ne])
  rw [AlgHom.commutes, divisionReducedNorm_algebraMap, map_pow, norm_pow, map_natCast, Padic.norm_p, inv_pow] at p
  have p := p.trans_le (Finset.prod_le_prod₀ (g := fun w => (pnorm w : ℝ)⁻¹) (fun _ _ => norm_nonneg _) fun w m => norm_lt_one_iff.1 (by
    have : (ℓ : 𝓞 E) ∈ (primeUnder (algebraMap E x.F) w).asIdeal := by
      rw [show primeUnder _ w = lam by simpa using m, ← padicPlace_embL, mem_padicPlace]; simpa using Padic.norm_p_lt_one (p := ℓ)
    simpa only [RingOfIntegers.val, map_natCast] using (norm_int_lt_iff w _).2 ((mem_primeUnder _).1 this)))
  have e : (finite_primeUnder (algebraMap E x.F) lam).toFinset = {v} := by
    refine (Finset.eq_of_subset_of_card_le (by simpa) ((pow_le_pow_iff_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ l)).1 ?_)).symm
    rw [Finset.card_singleton, pow_one, ← Finset.prod_const (_⁻¹)]
    exact p.trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w m => inv_anti₀ (by positivity) (x.le_pnorm (by simpa using m)))
  rw [e, Finset.prod_singleton, inv_le_inv₀ (by positivity) (pnorm_pos v)] at p
  exact ⟨v, by simpa using Finset.ext_iff.1 e, mod_cast p.antisymm (x.le_pnorm h)⟩

def prime : Place x.F := x.exists_inert_prime.choose

theorem primeUnder_eq_iff {w : Place x.F} : primeUnder (algebraMap E x.F) w = lam ↔ w = x.prime := x.exists_inert_prime.choose_spec.1 w
@[simp] theorem primeUnder_prime : primeUnder (algebraMap E x.F) x.prime = lam := x.primeUnder_eq_iff.2 rfl
@[simp] theorem pnorm_prime : pnorm x.prime = ℓ ^ 3 := x.exists_inert_prime.choose_spec.2

theorem norm_ev_lam (t : Idele x.F) : ‖ev lam (adeleNorm (algebraMap E x.F) t)‖ = ‖ev x.prime t.1‖ := by
  rw [norm_ev_adeleNorm]; exact Finset.prod_eq_single_of_mem _ (by simp) fun w m n => (n (by simpa [primeUnder_eq_iff] using m)).elim

theorem norm_eig {a r} (h : x.prime.valuation x.F a = WithZero.exp r) : ‖x.eig a‖ = (ℓ : ℝ) ^ r := by
  have := x.norm_ev_lam (diag (.mk0 a (by rintro rfl; simpa using h.symm)))
  rw [diag_val, Units.val_mk0, adeleNorm_algebraMap, ev_algebraMap, ev_algebraMap, ← norm_embL, ← reducedNorm_incl_eq_norm, ← norm_eig_pow,
    norm_eq_zpow ((valued_algebraMap _ a).trans h), pnorm_prime, Nat.cast_pow] at this
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) three_ne_zero).1 (this.trans (zpow_comm (ℓ : ℝ) 3 r))

theorem exists_prime : ∃ v : Place x.F, ∀ a r, v.valuation x.F a = WithZero.exp r → ‖x.eig a‖ = (ℓ : ℝ) ^ r := ⟨_, fun _ _ => x.norm_eig⟩

end SteinbergRankThree.Special
