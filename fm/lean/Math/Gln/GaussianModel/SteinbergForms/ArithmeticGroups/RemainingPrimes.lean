import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalComparison
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.CyclicAlgebras
import Mathlib.NumberTheory.Padics.Complex

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise
open Inert Cyclic
open scoped Hasse

section

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {v : Place F}

theorem absReducedNorm_gen_eq : absReducedNorm v (gen : B) = abv v (param B) :=
  (pow_left_inj₀ (absReducedNorm_nonneg _) ((abv v).nonneg _) n_ne_zero).1 (by rw [← map_pow, gen_pow, absReducedNorm_algebraMap])

theorem exists_place_of_emb (τ : F →+* PadicAlgCl ℓ) : ∃ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal ∧ (∀ a, ‖τ a‖ = abv v a) ∧
    ∀ i, lam i = v → τ = (algebraMap ℚ_[ℓ] _).comp (embL i) := by
  obtain ⟨g, e⟩ : ∃ g : Gal(F/ℚ), ∀ a, algebraMap ℚ_[ℓ] _ (embL 0 (g a)) = τ a := by
    let := ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp (embL 0)).toAlgebra
    exact ⟨τ.toRatAlgHom.restrictNormal' F, τ.toRatAlgHom.restrictNormal_commutes F⟩
  have m : (ℓ : 𝓞 F) ∈ (g⁻¹ • lam 0).asIdeal := Hasse.nat_mem_smul.2 (Hasse.ell_mem_lam 0)
  have k (a) : ‖embL 0 (g a)‖ = abv (g⁻¹ • lam 0) a := by rw [norm_embL, ← Hasse.norm_smul g⁻¹, show g⁻¹ (g a) = a from g.symm_apply_apply a]; rfl
  refine ⟨_, m, fun a => by rw [← e, norm_algebraMap', k], fun i h => RingHom.ext fun a => (e a).symm.trans (congrArg _ ?_)⟩
  have := (Padic.denseRange_ratCast ℓ).equalizer (g := (‖embL 0 (g a) - ·‖)) (h := (‖embL i a - ·‖)) (by fun_prop) (by fun_prop) <| funext fun q => by
    have := k (a - q)
    rw [← h, abv_apply, ← norm_embL] at this; simpa using this
  simpa [sub_eq_zero] using congrFun this (embL i a)

namespace Ramified

variable (h : Ramified B v)
include h

theorem norm_matM_le_one {K : Type} [NormedField K] [IsUltrametricDist K] (τ : M →+* K) (e : ∀ a, ‖τ (algebraMap F M a)‖ = abv v a) {x : B}
    (l : absReducedNorm v x ≤ 1) (j k) : ‖τ (matM x j k)‖ ≤ 1 := by
  have int (d : 𝓞 M) : ‖τ d‖ ≤ 1 := (Valuation.integer.integers (NormedField.valuation (K := K))).isIntegral_iff_v_le_one.1 (d.2.map τ.toIntAlgHom).tower_top
  have q (i : Fin n) (k : Fin n) : ‖τ ((matM (gen : B) ^ i.1) j k)‖ ≤ if k < i then max 1 (abv v (Cyclic.param B)) else 1 := by
    induction i using Fin.induction generalizing k with
    | zero => simp only [Fin.val_zero, pow_zero, Matrix.one_apply]; split <;> simp
    | succ i ih =>
      obtain ⟨k, rfl⟩ := add_right_surjective 1 k
      rw [Fin.val_succ, pow_succ, Matrix.mul_apply]
      cases k using Fin.lastCases with
      | last =>
        have := (ih (.last _)).trans_eq (ite_eq_right (Fin.le_last _).not_gt)
        simp only [matM_gen, add_left_inj, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp only [Fin.last_add_one, ite_true, map_mul, norm_mul, e]
        exact le_max_of_le_right (mul_le_of_le_one_left (by positivity) this)
      | cast k =>
        simp only [matM_gen, add_left_inj, mul_ite, mul_zero, Finset.sum_ite_eq]
        simpa using ih k.castSucc
  refine AddSubgroup.closure_induction ?_ (by simp) (fun _ _ _ _ a b => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)) (by simp) (h.mem_sums l)
  rintro _ ⟨⟨c, i, rfl⟩, l⟩
  obtain rfl | z := eq_or_ne c 0
  · simp
  obtain ⟨a, d, u, rfl⟩ := h.exists_smul z
  rw [map_smul, Algebra.smul_def, map_mul, map_mul, h.int_eq u, mul_one, absReducedNorm_algebraMap, map_pow, absReducedNorm_gen_eq] at l
  rw [map_smul, smul_mul_assoc, map_smul, map_mul, matM_ofM, map_pow, Matrix.smul_apply, Matrix.diagonal_mul, Algebra.smul_def]
  grw [map_mul, map_mul, norm_mul, norm_mul, e, show ‖τ ((frob ^ j.1) d)‖ ≤ 1 from int (frob ^ j.1 • d), q, one_mul]
  have o : (1 : ℝ) < ℓ := h.pnorm ▸ one_lt_pnorm' v
  have gap {a} (l : abv v a < 1) : abv v a * ℓ ≤ 1 := by rwa [← le_div_iff₀ (by positivity), one_div, ← h.pnorm, abv_apply, ← norm_lt_one_iff]
  obtain p | p := h.param <;> rw [p] at l ⊢
  · split
    · rw [max_eq_right o.le]
      exact gap (not_le.1 fun b => l.not_gt (one_lt_mul_of_le_of_lt (one_le_pow₀ b) (one_lt_pow₀ o (by omega))))
    · rw [mul_one]; exact not_lt.1 fun b => l.not_gt (one_lt_mul_of_lt_of_le (one_lt_pow₀ b n_ne_zero) (one_le_pow₀ o.le))
  · rw [max_eq_left (inv_le_one_of_one_le₀ o.le), ite_self, mul_one]
    refine not_lt.1 fun b => l.not_gt ?_
    have := gap (a := a⁻¹) (by simpa using inv_lt_one_of_one_lt₀ b)
    rw [map_inv₀, inv_mul_le_one₀ (by positivity)] at this
    rw [inv_pow, lt_mul_inv_iff₀ (by positivity), one_mul]
    exact (pow_lt_pow_right₀ o i.2).trans_le (by gcongr)

theorem norm_ne_one {x : Alg B (v.adicCompletion F)} (e : ∀ c, x * Alg.of _ (ofM c) = Alg.of _ (ofM (frob (frob c))) * x) : ‖reducedNorm₂ x‖ ≠ 1 := fun o => by
  obtain ⟨ζ, u⟩ : ∃ ζ : 𝓞 M, absReducedNorm v (ofM (ζ - frob (frob ζ)) : B) = 1 := by
    obtain ⟨ζ, u⟩ := Inert.exists_sum h.pnorm (Pi.single 0 1 - Pi.single 2 1) (by
      rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne' two_ne_zero, sub_zero]; exact (isMaximal h.pnorm).isPrime.one_notMem)
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
      show 2 < n from three_le_n, Nat.succ_pos, ite_true, pow_zero, one_smul] at u
    exact ⟨ζ, by rw [← h.int_eq u, show ((ζ - frob ^ 2 • ζ : 𝓞 M) : M) = ζ - frob (frob ζ) from rfl]⟩
  obtain ⟨y, a, b⟩ := Alg.denseRange_local.mem_nhds (x := x) <| inter_mem
    (((IsUltrametricDist.isOpen_sphere 0 one_ne_zero).preimage continuous_reducedNorm₃).mem_nhds (mem_sphere_zero_iff_norm.2 o))
    ((Continuous.tendsto' (f := fun y => ‖reducedNorm₂ (y * Alg.of _ (ofM (ζ : M)) - Alg.of _ (ofM (frob (frob ζ))) * y)‖) (by fun_prop) x 0 (by simp [e])).eventually_lt_const one_pos)
  replace a : absReducedNorm v y = 1 := (absReducedNorm_eq y).trans (mem_sphere_zero_iff_norm.1 a)
  replace b : absReducedNorm v (y * ofM (ζ : M) - ofM (frob (frob ζ)) * y) < 1 := by rwa [absReducedNorm_eq, map_sub, map_mul, map_mul]
  obtain ⟨c, i, k⟩ := h.exists_term (x := y) (by rintro rfl; simp at a)
  have q := h.eq_of_lt k
  obtain rfl : 0 = i := h.eq_of_terms (d := c) one_ne_zero (by rw [q, a]; simp)
  simp only [Fin.val_zero, pow_zero, mul_one, a] at k q
  refine (h.add_lt b (h.add_lt (x := -((y - ofM c) * ofM (ζ : M))) (y := ofM (frob (frob ζ)) * (y - ofM c)) ?_ ?_)).ne ?_
  · rw [absReducedNorm_neg, map_mul]; exact (mul_le_of_le_one_right (absReducedNorm_nonneg _) (absReducedNorm_int ζ)).trans_lt k
  · rw [map_mul, show frob (frob ζ) = (frob • frob • ζ : 𝓞 M) from rfl]; exact (mul_le_of_le_one_left (absReducedNorm_nonneg _) (absReducedNorm_int _)).trans_lt k
  · rw [← u, ← mul_one (absReducedNorm v (ofM _)), ← q, ← map_mul, map_sub, sub_mul (ofM _), (Commute.all (ζ : M) c).map (ofM (B := B))]
    congr 1; noncomm_ring

end Ramified

end

variable [Datum] {v : Place F}

theorem abv_param_rest (k : v ∉ lams) (h : (ℓ : 𝓞 F) ∈ v.asIdeal) : abv v (param D') = abv v (param D) := by
  have := (ramified_D' k h).norm_ne_one (x := Addr.fin v k (otherAlgebraAddr gen * addr gen)) fun c => by
    rw [← Addr.fin_addr k, ← Addr.fin_addr k, ← map_mul, ← map_mul, mul_assoc, ← map_mul addr, gen_mul, map_mul addr, ← mul_assoc, ← otherAlgebraAddr_ofM,
      ← map_mul otherAlgebraAddr, gen_mul, map_mul otherAlgebraAddr, otherAlgebraAddr_ofM, mul_assoc]
  simp only [Addr.reducedNorm_finiteComponent, map_mul, reducedNorm_eq_algebraMap_reducedNorm, reducedNorm_of₂, Away.fin_algebraMap, norm_mul, ← abv_apply, ← absReducedNorm_apply, absReducedNorm_gen_eq] at this
  obtain a | a := (ramified_D' k h).param <;> obtain b | b := (ramified_D h).param <;> simp [a, b, NeZero.ne] at this ⊢

variable {τ : M →+* PadicAlgCl ℓ} (h : ∀ i, τ.comp (algebraMap F M) ≠ (algebraMap ℚ_[ℓ] _).comp (embL i))
include h

theorem exists_place_rest : ∃ v ∉ lams, (ℓ : 𝓞 F) ∈ v.asIdeal ∧ ∀ a, ‖τ (algebraMap F M a)‖ = abv v a :=
  (exists_place_of_emb (τ.comp (algebraMap F M))).imp fun _ k => ⟨fun m => (mem_places_iff_exists_index.1 m).elim fun i e => h i (k.2.2 i e), k.1, k.2.1⟩

theorem norm_param_rest : ‖τ (algebraMap F M (param D'))‖ = ‖τ (algebraMap F M (param D))‖ := by
  obtain ⟨v, k, m, e⟩ := exists_place_rest h
  rw [e, e, abv_param_rest k m]

theorem norm_matM_lattice_le_one (γ : Γ) (j k) : ‖τ (matM γ.1.1 j k)‖ ≤ 1 :=
  have ⟨_, o, m, e⟩ := exists_place_rest h
  (ramified_D' o m).norm_matM_le_one τ e (by simp [absReducedNorm_apply]) j k

end SteinbergForms
