import Gln.Results.AllFields.WeilFormLifts.ArtinMapTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.Gr.Adic
open Move
open RamanujanSelberg (Pl)
open GaussianFoundations.Ideles (Adele ev arch atInf inf_self inf_ne continuous_ev hasBasis_small norm_int_lt_iff)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both dense_both exists_additive)
open ComplexEmbedding (conjugate)

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_adic (t : K →+* PadicAlgCl ℓ) : ∃ A : Adele K →+* PadicAlgCl ℓ, Continuous A ∧ ∀ a b, A (both K (a, b)) = t b := by
  choose Φ c e using fun i => exists_additive ((integralBasis K).coord i) fun a h =>
    (congrArg (IsIntegral ℤ) (integralBasis_repr_apply K ⟨a, h⟩ i)).mpr isIntegral_algebraMap
  let p := (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨ℓ, Fact.out⟩).symm
  let f := (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp p.toRingEquiv.toRingHom
  have cf : Continuous f := (continuous_algebraMap _ _).comp p.continuous
  let A (x) := ∑ i, f (ev _ (Φ i x)) * t (integralBasis K i)
  have c : Continuous A := continuous_finsetSum _ fun i _ => (cf.comp ((continuous_ev _).comp (c i))).mul continuous_const
  have e (a) : A (both K a) = t.comp (.snd K K) a := by
    refine .trans (Finset.sum_congr rfl fun i _ => ?_) ((map_sum t _ _).symm.trans (congrArg t ((integralBasis K).sum_repr a.2)))
    rw [e, map_rat_smul, Rat.smul_def]
    exact congrArg (· * _) (eq_ratCast (f.comp (algebraMap ℚ _)) _)
  exact ⟨.mk' ⟨⟨A, by simpa only [map_one] using e 1⟩, dense_both.induction_on₂ (isClosed_eq (c.comp continuous_mul) (c.fst'.mul c.snd'))
    fun a b => show A _ = A _ * A _ by rw [← map_mul, e, e, e, map_mul]⟩ (dense_both.induction_on₂ (isClosed_eq (c.comp continuous_add) (c.fst'.add c.snd'))
    fun a b => show A _ = A _ + A _ by rw [← map_add, e, e, e, map_add]), c, fun a b => e (a, b)⟩

theorem adic_place {A : Adele K →+* PadicAlgCl ℓ} (c : Continuous A) {u : Pl K} (n : (ℓ : 𝓞 K) ∉ u.asIdeal) (x) : A (AdeleRing.ofAdicCompletion (𝓞 K) K u x) = 1 := by
  have := u.isMaximal
  obtain ⟨b, a, m, e⟩ := (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := ℤ) u.asIdeal).exists_inv (x := ℓ) fun m => n (by simpa using Ideal.mem_comap.1 m)
  have lt : ‖(a : u.adicCompletion K)‖ < 1 := by simpa using (norm_int_lt_iff u _).2 (Ideal.mem_comap.1 m)
  have ge : 1 ≤ ‖(a : PadicAlgCl ℓ)‖ := by
    have l : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[ℓ] _), norm_algebraMap']
      exact Padic.norm_p_lt_one
    have h := IsUltrametricDist.norm_add_le_max (b * ℓ : PadicAlgCl ℓ) a
    rw [show (b * ℓ + a : PadicAlgCl ℓ) = 1 from mod_cast e, norm_one, norm_mul] at h
    exact (le_max_iff.1 h).resolve_left ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ b)).trans_lt l).not_ge
  have t : Tendsto (fun j : ℕ => (a : Adele K) ^ j * (AdeleRing.ofAdicCompletion (𝓞 K) K u x - 1)) atTop (𝓝 0) := hasBasis_small.tendsto_right_iff.2 fun N o => by
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).mul_const ‖x - 1‖).eventually_le_const (show _ < ‖(N : u.adicCompletion K)‖ by simpa using o)] with j h
    refine ⟨GaussianFoundations.Ideles.norm_le_iff_normAtPlace.2 fun _ => by rw [map_mul arch, map_sub, arch_place, map_one, sub_self, mul_zero, map_zero]; positivity, fun v => ?_⟩
    rw [map_mul, map_sub, map_one]
    obtain rfl | d := eq_or_ne v u
    · rwa [ev_same, map_pow, map_intCast, norm_mul, norm_pow]
    · rw [ev_ne d, sub_self, mul_zero, norm_zero]
      exact norm_nonneg _
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_zero_iff_norm_tendsto_zero.1 ((c.tendsto' 0 0 (map_zero A)).comp t)) fun j => ?_))
  simp only [Function.comp, map_mul, map_pow, map_intCast, map_sub, map_one, norm_mul, norm_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ge)

theorem exists_complex (τ : K →+* ℂ) : ∃ B : Adele K →+* ℂ, Continuous B ∧ (∀ a b, B (both K (a, b)) = τ a) ∧ ∀ x : Adele K, x.1 (.mk τ) = 1 → B x = 1 :=
  let ⟨t, c, e⟩ := exists_extension τ
  ⟨t.comp ((Pi.evalRingHom _ _).comp (.fst _ _)), c.comp (continuous_infinite _), fun a b => (congrArg t (both_infinite a b _)).trans (e a), fun _ h => (congrArg t h).trans (map_one t)⟩

theorem prod_complex [IsTotallyComplex K] {B : (K →+* ℂ) → Adele K →+* ℂ} (c : ∀ τ, Continuous (B τ)) (e : ∀ τ a b, B τ (both K (a, b)) = τ a)
    (o : ∀ τ (x : Adele K), x.1 (.mk τ) = 1 → B τ x = 1) (p : (K →+* ℂ) → ℤ) {τ : K →+* ℂ} {t : (InfinitePlace.mk τ).Completion →+* ℂ} (c' : Continuous t)
    (e' : ∀ a : K, t (algebraMap K _ a) = τ a) (y) : ∏ θ, B θ (atInf (.mk τ) y).val ^ p θ = t y.val ^ p τ * conj (t y.val) ^ p (conjugate τ) := by
  have one : ∀ x, B τ x = t (x.1 _) := ext_both (fun a b => by rw [e, both_infinite, e']) (c τ) (c'.comp (continuous_infinite _))
  have two : ∀ x, B (conjugate τ) x = conj (B τ x) := ext_both (fun a b => by rw [e, e]; rfl) (c _) (Complex.continuous_conj.comp (c τ))
  rw [Fintype.prod_eq_mul τ (conjugate τ) (fun h => IsTotallyComplex.complexEmbedding_not_isReal τ h.symm) fun θ h => by
    rw [o θ _ (congrArg Units.val (inf_ne (fun q => (InfinitePlace.mk_eq_iff.1 q.symm).elim h.1.symm h.2.symm) y)), one_zpow], two, one,
    show (atInf (.mk τ) y).val.1 _ = y.val from congrArg Units.val (inf_self y)]

theorem eq_one {z : ℂ} (h : ∀ n : ℕ, ‖z ^ n - 1‖ ≤ 1 / 2) : z = 1 := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)) fun k => ?_))
  induction k generalizing z with
  | zero => exact (pow_one z ▸ h 1).trans (by norm_num)
  | succ k ih =>
    have a := ih (z := z ^ 2) fun n => pow_mul z 2 n ▸ h _
    have b := norm_sub_le (z + 1) (z - 1)
    have c := pow_one z ▸ h 1
    rw [show z ^ 2 - 1 = (z + 1) * (z - 1) by ring, norm_mul] at a
    rw [show z + 1 - (z - 1) = 2 by ring, Complex.norm_two] at b
    rw [pow_succ]
    nlinarith [norm_nonneg (z - 1)]

end SectionsAndComplements.Close.Gr.Adic
