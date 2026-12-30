import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.StandardVertex
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.GaussSeminorm
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates.Cube
open Function Half Module Filter Topology IsUltrametricDist
open scoped Matrix

section
variable {k V : Type} [NontriviallyNormedField k] [ProperSpace k] [NormedAddCommGroup V] [NormedSpace k V] [IsUltrametricDist V]

theorem exists_orthonormal {W : Submodule k V} (h : ∀ y ∈ W, ∃ c : k, ‖c‖ = ‖y‖) :
    ∀ n ≤ finrank k W, ∃ b : Fin n → V, (∀ i, b i ∈ W) ∧ ∀ c : Fin n → k, ‖∑ i, c i • b i‖ = ‖c‖
  | 0, _ => ⟨0, by simp, fun c => by rw [norm_of_subsingleton c]; simp⟩
  | n + 1, l => by
    obtain ⟨b, m, e⟩ := exists_orthonormal h n (by omega)
    let U := Submodule.span k (.range b)
    have : FiniteDimensional k U := .span_of_finite _ (Set.finite_range _)
    have := FiniteDimensional.proper k U
    obtain ⟨y, w, o⟩ := SetLike.not_le_iff_exists.1 fun s : W ≤ U => by
      have := (Submodule.finrank_mono s).trans (finrank_range_le_card b); simp at this; omega
    obtain ⟨u, min⟩ := (show Continuous fun u : U => ‖u - y‖ by fun_prop).exists_forall_le
      (tendsto_atTop_mono (fun u => norm_sub_norm_le u.1 y) (tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop (E := U))))
    have w : u - y ∈ W := sub_mem (Submodule.span_le.2 (Set.range_subset_iff.2 m) u.2) w
    obtain ⟨t, ht⟩ := h _ w
    have z : ‖u - y‖ ≠ 0 := norm_ne_zero_iff.2 fun e => o (sub_eq_zero.1 e ▸ u.2)
    have key (c : k) {p} (m : p ∈ U) : ‖c • (u - y) + p‖ = max ‖c • (u - y)‖ ‖p‖ := by
      obtain rfl | n := eq_or_ne c 0
      · simp
      obtain e | e := eq_or_ne ‖c • (u - y)‖ ‖p‖
      · refine (norm_add_le_max ..).antisymm ?_
        grw [← e, max_self, norm_smul, min (u + c⁻¹ • ⟨p, m⟩), ← norm_smul]
        simp [add_sub_right_comm, n]
      · exact norm_add_eq_max_of_norm_ne_norm e
    refine ⟨Fin.cons (t⁻¹ • (u - y)) b, Fin.cases (W.smul_mem _ w) m, fun c => eq_of_forall_ge_iff fun r => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_smul]
    rw [key _ (sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)), e, norm_smul, norm_mul, norm_inv, ht, inv_mul_cancel_right₀ z,
      pi_norm_le_iff_of_nonempty, Fin.forall_fin_succ, max_le_iff]
    exact and_congr_right fun l => pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans l)

omit [ProperSpace k] in
theorem orthonormal_of_near {b b' : Fin 3 → V} (l : ‖b' - b‖ < 1) {c : Fin 3 → k} (e : ‖∑ i, c i • b i‖ = ‖c‖) : ‖∑ i, c i • b' i‖ = ‖c‖ := by
  obtain rfl | n := eq_or_ne c 0
  · simp
  have : ‖∑ i, c i • (b' - b) i‖ ≤ ‖c‖ * ‖b' - b‖ := norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => by
    grw [norm_smul, norm_le_pi_norm c, norm_le_pi_norm (b' - b)]
  have k := (this.trans_lt (mul_lt_of_lt_one_right (norm_pos_iff.2 n) l)).trans_eq e.symm
  simpa [smul_sub, e] using (norm_add_eq_max_of_norm_ne_norm k.ne).trans (max_eq_right k.le)

end

variable [Datum] (x : Special) {𝕜 : Coef} {Q : Line.Embedding x.prime 𝕜.field} {z : Fin 3 → 𝕜.field}

theorem form_two (a) : x.pt.form (matL (x.incl a) 2) = x.eig a := (x.eigen a).eq

theorem form_mem_span (y) : x.pt.form y ∈ Submodule.span ℚ_[ℓ] (.range x.eig) := by
  obtain ⟨a, h⟩ := x.exists_generator
  have i := h.independent_pow (α := x.eig a) (by
    have := congrArg qbar (x.eval₂_poly a)
    rwa [Polynomial.hom_eval₂, x.qbar_emb, map_zero, show qbar.comp embE = (algebraMap ℚ_[ℓ] Cl).comp embL from RingHom.ext (qbar_toQbar _),
      ← Polynomial.eval₂_map] at this)
  have : Submodule.span ℚ_[ℓ] (.range fun i : Fin 3 => x.eig a ^ i.1) = x.pt.form.range := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ⟨_, (form_two x _).trans (map_pow ..)⟩))
    (by simpa [finrank_span_eq_card i] using x.pt.form.finrank_range_le)
  exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨a ^ i.1, map_pow ..⟩) (this.ge ⟨y, rfl⟩)

variable {x} (eig : ∀ a, Q.pos a = x.eig a)
include eig

theorem vec_mem (j) : x.pt.vec j ∈ 𝕜.field := x.pt.form_one j ▸
  (Submodule.span_le (p := 𝕜.field.toSubalgebra.toSubmodule)).2 (Set.range_subset_iff.2 fun a => eig a ▸ (Q.pos a).2) (form_mem_span x _)

theorem base_eq : Q.base = ℓ := by
  have := x.norm_eig (Line.valuation_uniformiser (v := x.prime))
  rw [← eig] at this; simpa using Q.norm_prime.symm.trans this

variable (vec : ∀ j, z j = x.pt.vec j)
include vec

omit eig in
theorem coe_dot (y) : dot z y = x.pt.form y := by simp [dot_apply, Hs.form_apply, vec]

omit eig in
theorem dot_injective : Injective (dot z) := fun _ _ e => x.pt.form_injective (by rw [← coe_dot vec, e, coe_dot vec])

theorem site_mul_incl (δ a) : site z (matL (δ * x.incl a)) = Q.pos a • site z (matL δ) := by
  ext j; simpa [-map_mul, site_apply, coe_dot vec, eig] using x.form_mul_incl δ a j

theorem range_dot : Set.range (dot z) = closure (.range Q.pos) := by
  refine (Set.range_subset_iff.2 fun y => ?_).antisymm (closure_minimal (Set.range_subset_iff.2 fun a =>
    ⟨matL (x.incl a) 2, Subtype.ext (by rw [coe_dot vec, eig, form_two])⟩) (dot z).range.closed_of_finiteDimensional)
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp, Set.mem_preimage, coe_dot vec, comp_def]
  simp only [eig]
  let A : Subalgebra ℚ_[ℓ] Cl := ⟨x.eig.rangeS.topologicalClosure, fun c => (Padic.denseRange_ratCast ℓ).induction_on c
    (isClosed_closure.preimage (continuous_algebraMap ..)) fun q => subset_closure ⟨q, by simp⟩⟩
  exact (Submodule.span_le (p := A.toSubmodule)).2 subset_closure (form_mem_span x y)

theorem exists_standard : ∃ δ : Dˣ, Standard Q (site z (matL δ)) := by
  obtain ⟨b, m, e⟩ := exists_orthonormal (W := (dot z).range) (fun y m => by
    obtain rfl | n := eq_or_ne y 0
    · exact ⟨0, by simp⟩
    obtain ⟨a, l⟩ := Metric.mem_closure_range_iff.1 ((range_dot eig vec).subset m) _ (norm_pos_iff.2 n)
    have e : ‖y‖ = ‖Q.pos a‖ := by
      simpa using norm_eq_of_add_norm_lt_max (x := y) (y := -Q.pos a) (lt_max_of_lt_left (by rwa [← sub_eq_add_neg, ← dist_eq_norm]))
    obtain ⟨r, h⟩ := Q.exists_norm_pos (a := a) (by rintro rfl; simp at l)
    exact ⟨ℓ ^ (-r), by rw [e, h, base_eq eig]; simp⟩) 3 (by simp [LinearMap.finrank_range_of_inj (dot_injective vec)])
  obtain ⟨δ, l⟩ := Metric.mem_closure_range_iff.1 ((Set.ext_iff.1 (closure_sites.trans (range_site (z := z))) b).2 fun j _ => m j) 1 one_pos
  have n (y) : ‖dot (site z (matL δ)) y‖ = ‖y‖ := orthonormal_of_near (by rwa [← dist_eq_norm']) (e y)
  obtain ⟨δ, rfl⟩ : IsUnit δ := Ne.isUnit (by rintro rfl; simpa [dot_apply] using n 1)
  refine ⟨δ, base_eq eig, x.pnorm_prime, n, ?_⟩
  rw [← range_dot eig vec, ← (Matrix.vecMul_surjective_iff_isUnit.2 (δ.isUnit.map matL)).range_comp (dot z)]
  exact congrArg _ (funext (dot_site _ _))

theorem exists_aligned (δ : Dˣ) {θ : ℝ} (p : 0 < θ) (l : θ < 1) : ∃ e g Ψ, Aligned Q (site z (matL δ)) e g Ψ ∧ (∀ i j, ‖(g - 1) i j‖ ≤ θ) ∧
    ∀ (t : Away x.prime) u, Ψ (t • u) * addr δ = Ψ u * addr δ * x.away t := by
  choose b h using fun j => Metric.mem_closure_range_iff.1 ((Set.ext_iff.1 (closure_sites.trans (range_site (z := z))) (Pi.single j 1)).2 fun i _ => by
    rw [range_dot eig vec]; exact subset_closure ⟨if i = j then 1 else 0, by simp [Pi.single_apply]⟩) θ p
  let g : Matrix (Fin 3) (Fin 3) 𝕜.field := .of fun i j => site z (matL (b j)) i
  have near (i j) : ‖(g - 1) i j‖ ≤ θ := by
    grw [← h j, ← dist_le_pi_dist _ _ i, dist_eq_norm', Pi.single_apply]; rfl
  let e : (Fin 3 → x.F) →ₗ[E] D := ⟨⟨fun c => ∑ i, b i * x.incl (c i), by simp [mul_add, Finset.sum_add_distrib]⟩, 
    fun c y => by simp only [Finset.smul_sum, ← mul_smul_comm]; exact Finset.sum_congr rfl fun i _ => congrArg _ (x.incl.toLinearMap.map_smul c (y i))⟩
  have s (c) : site z (matL (e c)) = g *ᵥ fun j => Q.pos (c j) := by
    funext i; simp [-map_mul, e, g, site_mul_incl eig vec, Matrix.mulVec, dotProduct, mul_comm]
  have n := norm_mulVec_of_near near l
  have inj : Injective e := (injective_iff_map_eq_zero e).2 fun c o => funext fun j => Q.pos_eq_zero.1 <|
    congrFun (norm_eq_zero (a := fun j => Q.pos (c j)).1 (by rw [← n, ← s, o]; simp)) j
  have sur := (e.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_pi_fintype, finrank_D])).1 inj
  refine ⟨fun c => e c * δ⁻¹.1, g, (x.isHomeomorph_sum ⟨inj, sur⟩).homeomorph.trans ⟨(unitAddr δ⁻¹).mulRight, continuous_mul_const _, continuous_mul_const _⟩,
    ⟨δ⁻¹.mulRight.surjective.comp sur, n, fun c => ?_, fun c => ?_⟩, near, fun t u => ?_⟩
  · rw [← s]; nth_rw 2 [← δ.inv_mul_cancel_right (e c)]; rw [map_mul matL _ δ.1]; exact funext fun j => dot_site ..
  · change _ = (∑ i, addr (b i) * x.away (algebraMap _ _ (c i))) * addr δ⁻¹.1; simp [e]
  · have k (y : Addr) : y * unitAddr δ⁻¹ * addr δ = y := by rw [map_inv]; exact (unitAddr δ).inv_mul_cancel_right y
    refine (k _).trans (.trans ?_ (congrArg (· * _) (k _).symm))
    simp [Finset.sum_mul, mul_comm t, mul_assoc]

end SteinbergRankThree.Coordinates.Cube
