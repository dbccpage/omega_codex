import Gln.GaussianModel.QuaternionForms.Zeros.Lattice.CommonZeros

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Resultant
open scoped ENNReal NNReal

variable {E B R ι : Type} [VField E] [NRing B] [NRing R] [Fintype ι] {Z : Variety B R ι} {y : Pt B} {i : ι} {a : ι → R} {n : ι → ℝ≥0} {b : R}

theorem Resultant.iInf_len_le {J : Type} [Fintype J] {x : J → 𝒪 E} (s : ∀ (g : 𝔖) j, g • x j = x j) (e : ∑ j, x j = 0) (j) :
    ⨅ l ≠ j, len (x l : E) ≤ len (x j : E) := by
  classical
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, ← ell_eq_len (x j).v_nonneg]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_zero_iff_eq_neg] at e
  refine le_trans ?_ (v_le_ell _)
  rw [e, 𝒪.coe_neg, v_neg]
  refine le_v_coe_sum fun l m => (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf_le_of_le l (iInf_le _ (Finset.ne_of_mem_erase m)))).trans ?_
  obtain o | o := eq_or_ne (x l : E) 0
  · simp [o]
  obtain ⟨r, w⟩ := exists_within_of_divides o fun g => by rw [← 𝒪.coe_smul, s]
  exact (EReal.coe_ennreal_le_coe_ennreal_iff.2 w.len_le).trans (by rcases max_choice r 0 with e | e <;> simp [e, w.le])

namespace Variety
variable [y.IsAnchored]

theorem ae_le_len_common (h : ∀ i, Z.Monic {y} i (n i) (a i)) {ξ c : R} {ϖ : B} {s : ℝ} (e : a i = ξ + Z.alg ϖ * c) (l : s ≤ v (y ϖ))
    (d : Z.Divides y ξ b) : ∀ᵐ x ∂Z.common y a, .ofReal s ≤ x.len b := by
  obtain ⟨g, p, q⟩ := exists_copies (fun l => (a l, ξ, ϖ)) Z.act
  simp only [Prod.smul_mk, prod_apart, apart_prod] at p q
  obtain ⟨N, θ, σ, z, r, f, m⟩ := exists_lattice (fun i => monic_smul (h i) (g i)) (p.mono (by tauto)) fun i => (q i).1
  obtain ⟨j, t⟩ := exists_apart_copy b (g i • ξ, Z.act, z, σ)
  simp only [apart_prod] at t
  obtain ⟨k, u⟩ := r.small s
  obtain ⟨w, k⟩ := (d.smul (g i) j).nearly t.1.symm (q i).2.1 t.2.1 y.pt_hom k
  have : s ≤ v (σ (j • b)).val := by
    have o := r.zero i w
    simp only [e, smul_add, map_add, add_mul, add_eq_zero_iff_eq_neg, Act.comp_apply, NHom.coe_toAct] at o
    have := le_v_sub (u _ k) (r.le_v (s := s) (f := y.hom.series (Z.act (g i • (Z.alg ϖ * c))) * w) fun d => by
      rw [smul_mul', ← map_smul, map_mul Z.act, Z.act_alg (q i).2.2, map_mul y.hom.series, NHom.series_C, mul_assoc, MvPowerSeries.coeff_C_mul]
      exact le_trans (by simpa) (v_le_mul_right (𝒪.v_nonneg _) (y (g i • ϖ))))
    rwa [← 𝒪.coe_sub, map_sub, o, sub_neg_eq_add, add_sub_cancel_right, ← show σ (j • b) = θ (y.hom.series (Z.act (j • b))) from f _ t.2.2.1] at this
  rw [← common_copies g, common_eq m]
  refine Measure.ae_smul_measure (mem_of_superset Measure.support_mem_ae_of_regular fun x m => ?_) _
  simpa using le_len (this.trans (Act.v_le_of_support m t.2.2.2))

theorem ae_mem_space_common (h : ∀ i, Z.Monic {y} i (n i) (a i)) : ∀ᵐ x ∂Z.common y a, x ∈ Z.space y := by
  refine (isCommon_common h).comap.and (ae_all_iff.2 fun i => ?_)
  obtain ⟨ξ, ϖ, c, p, ⟨ε, o, l⟩, e⟩ := h i
  obtain ⟨g, j, q, r, s⟩ := exists_pair ξ ξ Z.act
  obtain ⟨f, u, t⟩ := (p.smul g).exists_isVar r
  obtain ⟨f', u', t'⟩ := (p.smul j).exists_isVar s
  obtain ⟨m, d⟩ := u.dvd
  obtain ⟨k, w, d'⟩ := u'.nilpotent
  have : Z.Divides y (g • ξ) ((j • ξ) ^ (k * m)) := .of_dvd (by apart) r (by apart) <| by
    rw [← Z.act.coe_toRingHom, map_pow, Z.act.coe_toRingHom, t, t', ← map_pow, pow_mul, d', (PowerSeries.commute_X w).symm.mul_pow]
    exact map_dvd _ (d.mul_right _)
  filter_upwards [ae_le_len_common h e (l y rfl) (by simpa only [inv_smul_smul, one_smul] using this.smul g⁻¹ 1)] with x l
  rw [← x.len_hom] at l; beta_reduce at l
  rw [map_pow, 𝒪.coe_pow, len_pow (𝒪.v_nonneg _), x.len_hom, (p.smul j).len_eq] at l
  exact pos_iff_ne_zero.2 fun z => o.not_ge (by simpa [z] using l)

theorem ae_walls_common (h : ∀ i, Z.Monic {y} i (n i) (a i)) {J : Type} [Fintype J] {β lo hi : J → R} (e : a i = ∑ j, β j)
    (c : ∀ j l, Commute (β j) (β l)) (p : ∀ j, Z.Divides y (lo j) (β j)) (q : ∀ j, Z.Divides y (β j) (hi j)) (j : J) :
    ∀ᵐ x ∂Z.common y a, ⨅ l ≠ j, x.len (lo l) ≤ x.len (hi j) := by
  obtain ⟨g, s, t⟩ := exists_copies (fun l => (a l, β)) Z.act
  simp only [Prod.smul_mk, prod_apart] at s t
  obtain ⟨N, θ, σ, z, r, f, m⟩ := exists_lattice (fun i => monic_smul (h i) (g i)) (s.mono fun _ _ h => (apart_prod.1 h.1).1) fun i => (t i).1
  set ρ := actAt Z y.hom
  replace c (j l) : Commute (g i • β j) (g i • β l) := (c j l).map (MulSemiringAction.toRingHom 𝔖 R (g i))
  have k (j l) : Commute (ρ (g i • β j)) (ρ (g l • a l)) := by
    refine .map ?_ ρ
    obtain rfl | o := eq_or_ne i l
    · rw [e, Finset.smul_sum]; exact .sum_right _ _ _ fun _ _ => c _ _
    · exact ((apart_prod.1 (s o).2).1.apply j).comm
  have k' {b : R} (p : b ⫫ fun l => g l • a l) (l) : Commute (ρ b) (ρ (g l • a l)) := (p.symm.apply l).symm.comm.map ρ
  let x (j) := θ (ρ (g i • β j))
  obtain ⟨τ, -, -, A, X⟩ := ScalarPolynomialRing.exists_act σ x (fun j => by simp [x, f 1, ← r.mul]) (fun j l => by
      simp only [x, Commute, SemiconjBy, ← r.mul (k _), ((c j l).map ρ).eq])
    (fun b j p q => (apart_prod.2 ⟨p, q⟩).wlog (P := fun b => Commute (σ b) (x j)) (z, g i • β j, fun l => g l • a l)
      (fun g e h => by
        simp only [Prod.smul_mk, Prod.mk.injEq, Act.smul_eq_iff, funext_iff, Pi.smul_apply] at e
        exact MulAction.injective g (by simpa [e] using h.eq))
      fun b _ p => by
        simp only [apart_prod] at p
        simp only [x, Commute, SemiconjBy, f b p.1, ← r.mul (k _), ← r.mul (k' p.2.2), (p.2.1.comm.map ρ).eq]) apart_unit apart_unit
  obtain ⟨u, w⟩ := exists_apart_copy (lo, hi) (z, σ, τ, Z.act, g i • β, fun l => g l • a l)
  have L (l) := (prod_apart.1 w).1.apply l
  have H := (prod_apart.1 w).2.apply j
  simp only [apart_prod, Pi.smul_apply] at L H
  have low (l) : ∀ᵐ x ∂τ.measure, x.len (ScalarPolynomialRing.C (u • lo l)) ≤ x.len (ScalarPolynomialRing.X l) := by
    obtain ⟨a, b, c, d, e, o⟩ := L l
    refine Act.ae_len_le (by apart) (by apart) ?_
    rw [X, A.apply_hom c b, f _ a]
    exact r.dvd (k' o) (((p l).smul u (g i)).nearly (e.symm.apply l).symm d ((t i).2.apply l) y.pt_hom)
  have high : ∀ᵐ x ∂τ.measure, x.len (ScalarPolynomialRing.X j) ≤ x.len (ScalarPolynomialRing.C (u • hi j)) := by
    obtain ⟨a, b, c, d, e, o⟩ := H
    refine Act.ae_len_le (by apart) (by apart) ?_
    rw [X, A.apply_hom c b, f _ a]
    exact r.dvd (k j) (((q j).smul (g i) u).nearly (e.symm.apply j) ((t i).2.apply j) d y.pt_hom)
  rw [← common_copies g, common_eq m, Act.measure_eq_map (z := (τ, σ)) (ρ := τ) (φ := ScalarPolynomialRing.C) fun b p => (A.apply_hom (apart_prod.1 p).1 (apart_prod.1 p).2).symm]
  refine Measure.ae_smul_measure ((ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))).2 ?_) _
  filter_upwards [ae_all_iff.2 low, high, Measure.support_mem_ae_of_regular] with x low high m
  simp only [map_smul, Pt.len_smul] at low high
  have := iInf_len_le (x := fun l => x.hom (ScalarPolynomialRing.X l)) (fun g j => by rw [← map_smul, ScalarPolynomialRing.smul_X]) (by
    simpa using Act.eq_of_support (a := ∑ l, ScalarPolynomialRing.X l) (b := 0) m (by apart) (by apart) <| by
      simpa only [e, Finset.smul_sum, mul_one, map_sum, map_zero, X] using r.zero i 1) j
  simp only [Pt.len_hom] at this
  exact ((iInf₂_mono fun l _ => low l).trans this).trans high

end Variety
end QuaternionForms
