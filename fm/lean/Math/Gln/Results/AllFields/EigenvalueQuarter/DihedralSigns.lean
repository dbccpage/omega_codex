import Gln.Results.AllFields.RankTwo.DihedralRepresentation

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Congruence
open SectionsAndComplements.Close.Two (simple exists_sign near exists_element exists_neg)

variable {F : Type} [Field F] [NumberField F]

namespace Dihedral

theorem dihedral {P Q : HeightOneSpectrum (𝓞 F)} {t : 𝓞 F} {n : ℕ} (tP : t ∈ P.asIdeal ∧ t ∉ P.asIdeal ^ 2) (tQ : n ^ 2 - t ∈ Q.asIdeal ∧ n ^ 2 - t ∉ Q.asIdeal ^ 2)
    (tR : t * (n ^ 2 - t) ∈ P.asIdeal ∧ t * (n ^ 2 - t) ∉ P.asIdeal ^ 2) : ∃ (r : Gal(AlgebraicClosure F/F) →ₜ* GL (Fin 2) ℂ) (δ : AlgebraicClosure F),
    δ ^ 2 = algebraMap F _ (algebraMap _ F (t * (n ^ 2 - t))) ∧ (∀ V : Submodule ℂ (Fin 2 → ℂ), (∀ g, ∀ x ∈ V, (r g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤) ∧
      ∀ g, ∃ e : ℤ, g δ = e * δ ∧ (r g).val.det = e := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) (algebraMap _ F t)) two_pos
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (n + u) two_pos
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (n - u) two_pos
  obtain ⟨u0, su, σ, hσ⟩ := exists_neg tP hu
  have sq' : (v * w) ^ 2 = algebraMap F _ (algebraMap _ F (n ^ 2 - t)) := by
    rw [map_sub, map_sub, map_pow, map_pow, map_natCast, map_natCast, ← hu, mul_pow, hv, hw]
    ring
  have sq : (u * (v * w)) ^ 2 = algebraMap F _ (algebraMap _ F (t * (n ^ 2 - t))) := by rw [map_mul, map_mul, ← hu, ← sq', mul_pow]
  obtain ⟨d0, -, σ₁, h₁⟩ := exists_neg tQ sq'
  obtain ⟨-, -, σ₂, h₂⟩ := exists_neg tR sq
  obtain ⟨τ, τu, τd⟩ : ∃ τ : Gal(AlgebraicClosure F/F), τ u = u ∧ τ (v * w) = -(v * w) := by
    rw [map_mul] at h₂
    rcases su σ₁ with a | a
    · exact ⟨σ₁, a, h₁⟩
    rcases su σ₂ with b | b
    · exact ⟨σ₂, b, mul_left_cancel₀ u0 (by rw [mul_neg, ← h₂, b])⟩
    have c : σ₂ (v * w) = v * w := mul_left_cancel₀ u0 (neg_injective (by rw [← h₂, b, neg_mul]))
    exact ⟨σ₁ * σ₂, by rw [AlgEquiv.mul_apply, b, map_neg, a, neg_neg], by rw [AlgEquiv.mul_apply, c, h₁]⟩
  have fixes (g : Gal(AlgebraicClosure F/F)) (h : g u = u) : g v ^ 2 = v ^ 2 ∧ g w ^ 2 = w ^ 2 :=
    ⟨by rw [← map_pow, hv, map_add, map_natCast, h], by rw [← map_pow, hw, map_sub, map_natCast, h]⟩
  have swaps (g : Gal(AlgebraicClosure F/F)) (h : g u = -u) : g v ^ 2 = w ^ 2 ∧ g w ^ 2 = v ^ 2 :=
    ⟨by rw [← map_pow, hv, hw, map_add, map_natCast, h, sub_eq_add_neg], by rw [← map_pow, hv, hw, map_sub, map_natCast, h, sub_neg_eq_add]⟩
  have v0 := left_ne_zero_of_mul d0
  have w0 := right_ne_zero_of_mul d0
  obtain ⟨e, ee, τv⟩ := exists_sign (fixes τ τu).1
  have ee' : (e : AlgebraicClosure F) * e = 1 := by exact_mod_cast ee
  have τw : τ w = -e * w := mul_left_cancel₀ v0 (by
    rw [map_mul, τv] at τd
    linear_combination (e : AlgebraicClosure F) * τd - v * τ w * ee')
  have ind (a b : ℤ) (h : a * v + b * w = 0) : a = 0 ∧ b = 0 := by
    have h' := congrArg τ h
    rw [map_add, map_mul, map_mul, map_intCast, map_intCast, τv, τw, map_zero] at h'
    have p : (a : AlgebraicClosure F) * v = 0 := by linear_combination h / 2 + (e : AlgebraicClosure F) / 2 * h' - (a * v - b * w) / 2 * ee'
    rw [p, zero_add] at h
    exact ⟨Int.cast_eq_zero.1 ((mul_eq_zero.1 p).resolve_right v0), Int.cast_eq_zero.1 ((mul_eq_zero.1 h).resolve_right w0)⟩
  have ex (g : Gal(AlgebraicClosure F/F)) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, g v = M 0 0 * v + M 1 0 * w ∧ g w = M 0 1 * v + M 1 1 * w ∧
      g (u * (v * w)) = M.det * (u * (v * w)) := by
    rcases su g with h | h
    · obtain ⟨a, -, x⟩ := exists_sign (fixes g h).1
      obtain ⟨b, -, y⟩ := exists_sign (fixes g h).2
      refine ⟨!![a, 0; 0, b], x.trans (by simp), y.trans (by simp), ?_⟩
      rw [map_mul, map_mul, h, x, y, det_fin_two_of]
      push_cast
      ring
    · obtain ⟨a, -, x⟩ := exists_sign (swaps g h).1
      obtain ⟨b, -, y⟩ := exists_sign (swaps g h).2
      refine ⟨!![0, b; a, 0], x.trans (by simp), y.trans (by simp), ?_⟩
      rw [map_mul, map_mul, h, x, y, det_fin_two_of]
      push_cast
      ring
  choose M m m' dt using ex
  have uniq (g) (N : Matrix (Fin 2) (Fin 2) ℤ) (n : g v = N 0 0 * v + N 1 0 * w) (n' : g w = N 0 1 * v + N 1 1 * w) : M g = N := by
    obtain ⟨a, b⟩ := ind (M g 0 0 - N 0 0) (M g 1 0 - N 1 0) (by
      push_cast
      linear_combination n - m g)
    obtain ⟨c, d⟩ := ind (M g 0 1 - N 0 1) (M g 1 1 - N 1 1) (by
      push_cast
      linear_combination n' - m' g)
    exact Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨sub_eq_zero.1 a, sub_eq_zero.1 c⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 b, sub_eq_zero.1 d⟩⟩)
  have mul (g h) : M (g * h) = M g * M h := by
    refine uniq _ _ ?_ ?_ <;> rw [AlgEquiv.mul_apply] <;> simp only [m, m', map_add, map_mul, map_intCast, mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring
  have one (g) (a : g v = v) (b : g w = w) : M g = 1 := uniq g 1 (a.trans (by simp)) (b.trans (by simp))
  let r := ((Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp ⟨⟨M, one 1 rfl rfl⟩, mul⟩).toHomUnits
  have fix (x) : ∀ᶠ g : Gal(AlgebraicClosure F/F) in nhds 1, g x = x := (stabilizer_isOpen_of_isIntegral (K := F) x).mem_nhds rfl
  refine ⟨⟨r, continuous_of_continuousAt_one r ((continuousAt_const (y := 1)).congr ?_)⟩, _, sq, fun V h => ?_, fun g => ⟨_, dt g, ((Int.castRingHom ℂ).map_det (M g)).symm⟩⟩
  · filter_upwards [fix v, fix w] with g a b
    refine Units.ext ?_
    show 1 = (Int.castRingHom ℂ).mapMatrix (M g)
    rw [one g a b, map_one]
  have H (g) (x) (j : x ∈ V) : ![M g 0 0 * x 0 + M g 0 1 * x 1, M g 1 0 * x 0 + M g 1 1 * x 1] ∈ V := by
    have : (r g).1.mulVec x = ![M g 0 0 * x 0 + M g 0 1 * x 1, M g 1 0 * x 0 + M g 1 1 * x 1] :=
      funext (Fin.forall_fin_two.2 ⟨Fin.sum_univ_two fun i => (M g 0 i : ℂ) * x i, Fin.sum_univ_two fun i => (M g 1 i : ℂ) * x i⟩)
    rw [← this]
    exact h g x j
  obtain ⟨a, aa, σv⟩ := exists_sign (swaps σ hσ).1
  obtain ⟨b, bb, σw⟩ := exists_sign (swaps σ hσ).2
  have n0 {c : ℤ} (y : c * c = 1) : (c : ℂ) ≠ 0 := Int.cast_ne_zero.2 (left_ne_zero_of_mul_eq_one y)
  refine simple V (n0 ee) (n0 aa) (n0 bb) (fun x j => ?_) fun x j => ?_
  · simpa [uniq τ !![e, 0; 0, -e] (τv.trans (by simp)) (τw.trans (by simp))] using H τ x j
  · simpa [uniq σ !![0, b; a, 0] (σv.trans (by simp)) (σw.trans (by simp))] using H σ x j

theorem signs (S : Set {w : InfinitePlace F // w.IsReal}) (𝔫 : Ideal (𝓞 F)) (ne : 𝔫 ≠ ⊥) : ∃ t : 𝓞 F, t ≠ 0 ∧ t - 1 ∈ 𝔫 ∧ ∀ w, 0 < (mixedEmbedding F t).1 w ↔ w ∈ S := by
  rcases isEmpty_or_nonempty ({w : InfinitePlace F // w.IsReal}) with _ | ⟨⟨w₀⟩⟩
  · exact ⟨1, one_ne_zero, by simp, isEmptyElim⟩
  let z : InfinitePlace F → ℤ := fun v => if v ∈ Subtype.val '' S then 3 else -3
  obtain ⟨a, ha⟩ := (InfinitePlace.denseRange_algebraMap_pi F).exists_dist_lt (fun v => WithAbs.toAbs v.1 (z v : F)) one_pos
  obtain ⟨j, x, j0, hx⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic a)).exists_nsmul_eq (𝓞 F)
  have near (w : {w : InfinitePlace F // w.IsReal}) : |z w.1 - (mixedEmbedding F a).1 w| < 1 := by
    have d := (dist_le_pi_dist _ _ w.1).trans_lt ha
    rw [dist_eq_norm] at d
    have : w.1 (z w.1 - a) < 1 := d
    rw [← mixedEmbedding.normAtPlace_apply, mixedEmbedding.normAtPlace_apply_of_isReal w.2] at this
    simpa using this
  have J : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 j0
  have mul (w) : (mixedEmbedding F x).1 w = j * (mixedEmbedding F a).1 w := by
    rw [show (x : F) = j • a from hx.symm]
    simp
  have N : (1 : ℝ) ≤ Ideal.absNorm 𝔫 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 ne)
  have val (w) : (mixedEmbedding F ((1 + Ideal.absNorm 𝔫 * x : 𝓞 F) : F)).1 w = 1 + Ideal.absNorm 𝔫 * (mixedEmbedding F x).1 w := by simp
  have pos (w) (m : w ∈ S) : 0 < 1 + Ideal.absNorm 𝔫 * (mixedEmbedding F x).1 w := by
    have := (abs_lt.1 (near w)).2
    rw [show z w.1 = 3 from ite_eq_left ⟨w, m, rfl⟩] at this
    have : 0 < (mixedEmbedding F a).1 w := by
      push_cast at this
      linarith
    rw [mul]
    positivity
  have neg (w) (m : w ∉ S) : 1 + Ideal.absNorm 𝔫 * (mixedEmbedding F x).1 w < 0 := by
    have := (abs_lt.1 (near w)).1
    rw [show z w.1 = -3 from ite_eq_right (mt Subtype.val_injective.mem_set_image.1 m)] at this
    push_cast at this
    rw [mul, ← mul_assoc]
    nlinarith [one_le_mul_of_one_le_of_one_le N J]
  refine ⟨1 + Ideal.absNorm 𝔫 * x, fun e => ?_, ?_, fun w => val w ▸ ⟨fun h => by_contra fun m => lt_asymm h (neg w m), pos w⟩⟩
  · have := val w₀
    rw [e] at this
    by_cases m : w₀ ∈ S
    · exact (pos w₀ m).ne (by simpa using this)
    · exact (neg w₀ m).ne' (by simpa using this)
  · rw [add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem 𝔫)

theorem conjugation (w : {w : InfinitePlace F // w.IsReal}) : ∃ (c : Gal(AlgebraicClosure F/F)) (ι : AlgebraicClosure F →+* ℂ), ι.comp (algebraMap F _) = w.1.embedding ∧ ∀ x, ι (c x) = conj (ι x) := by
  let _ := w.1.embedding.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have e : ι.toRingHom.comp (algebraMap F _) = w.1.embedding := RingHom.ext ι.commutes
  obtain ⟨c, h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := F) ι.toRingHom (ComplexEmbedding.conjugate ι.toRingHom) (by
    rw [ComplexEmbedding.conjugate_comp, e]
    exact (InfinitePlace.isReal_iff.1 w.2).symm)
  exact ⟨c.symm, ι.toRingHom, e, DFunLike.congr_fun h⟩

theorem pick (a b : Prop) : a ∧ (a ↔ b) ∨ ¬a ∧ ¬(a ↔ b) ↔ b := by tauto

theorem continuous_det : Continuous (GeneralLinearGroup.det : GL (Fin 2) ℂ → ℂˣ) := GeneralLinearGroup.continuous_det

theorem signed {P Q : HeightOneSpectrum (𝓞 F)} (ne : P ≠ Q) (k : {w : InfinitePlace F // w.IsReal} → ℤ) : ∃ r : Gal(AlgebraicClosure F/F) →ₜ* GL (Fin 2) ℂ,
    (∀ V : Submodule ℂ (Fin 2 → ℂ), (∀ g, ∀ x ∈ V, (r g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤) ∧ ∀ (w : {w : InfinitePlace F // w.IsReal}) (c : Gal(AlgebraicClosure F/F)),
      (∃ ι : AlgebraicClosure F →+* ℂ, ι.comp (algebraMap F _) = w.1.embedding ∧ ∀ x, ι (c x) = conj (ι x)) → (r c).val.det = (-1) ^ k w := by
  obtain ⟨s, sP, sQ⟩ := exists_element ne
  have I0 : P.asIdeal ^ 2 * Q.asIdeal ^ 2 ≠ ⊥ := mul_ne_zero (pow_ne_zero _ P.ne_bot) (pow_ne_zero _ Q.ne_bot)
  obtain ⟨y, y0, y1, hy⟩ := signs {w | 0 < (mixedEmbedding F s).1 w ↔ Even (k w)} _ I0
  have nz {x : 𝓞 F} (h : x ≠ 0) (w : {w : InfinitePlace F // w.IsReal}) : (mixedEmbedding F x).1 w ≠ 0 := by simpa using h
  have s0 : s ≠ 0 := fun e => sP.2 (e ▸ zero_mem _)
  obtain ⟨m, hm⟩ := exists_nat_gt ‖(mixedEmbedding F (s * y : 𝓞 F)).1‖
  set N := Ideal.absNorm (P.asIdeal ^ 2 * Q.asIdeal ^ 2) with hN
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 I0)
  have Nm : (N : 𝓞 F) ∈ P.asIdeal ^ 2 * Q.asIdeal ^ 2 := Ideal.absNorm_mem _
  have tP := near (s := s * y) sP (by
    rw [← mul_sub_one]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_le_inf y1).1)
  obtain ⟨r, δ, sq, i, d⟩ := dihedral (n := 1 + N * m) tP (near sQ (by
      rw [show ((1 + N * m : ℕ) : 𝓞 F) ^ 2 - s * y - (1 - s) = N * (2 * m + N * m ^ 2) - s * (y - 1) by push_cast; ring]
      exact (Ideal.mul_le_inf (sub_mem (Ideal.mul_mem_right _ _ Nm) (Ideal.mul_mem_left _ _ y1))).2)) (near tP (by
      rw [show s * y * (((1 + N * m : ℕ) : 𝓞 F) ^ 2 - s * y) - s * y = N * (s * y * (2 * m + N * m ^ 2)) - (s * y) ^ 2 by push_cast; ring]
      exact sub_mem (Ideal.mul_le_inf (Ideal.mul_mem_right _ _ Nm)).1 (Ideal.pow_mem_pow tP.1 2)))
  refine ⟨r, i, fun w c ⟨ι, e, h⟩ => ?_⟩
  obtain ⟨ε, a, b⟩ := d c
  set x := (mixedEmbedding F (s * y : 𝓞 F)).1 w with hx
  have big : 0 < (1 + N * m : ℝ) ^ 2 - x := by
    have := (le_abs_self x).trans (norm_le_pi_norm (mixedEmbedding F (s * y : 𝓞 F)).1 w)
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_right N1 m0, sq_nonneg (N * m : ℝ)]
  have z : ι δ ^ 2 = (x * ((1 + N * m : ℝ) ^ 2 - x) : ℝ) := by
    rw [← map_pow, sq, ← RingHom.comp_apply, e, hx]
    simp
  have cj : conj (ι δ) = ε * ι δ := by rw [← h, a, map_mul, map_intCast]
  have nm : (Complex.normSq (ι δ) : ℝ) = ε * (x * ((1 + N * m : ℝ) ^ 2 - x)) := Complex.ofReal_injective (by
    rw [← Complex.mul_conj, cj, Complex.ofReal_mul, ← z]
    push_cast
    ring)
  have x0 : x ≠ 0 := nz (mul_ne_zero s0 y0) w
  have δ0 : ι δ ≠ 0 := fun o => mul_ne_zero x0 big.ne' (Complex.ofReal_eq_zero.1 (by rw [← z, o, zero_pow two_ne_zero]))
  have one : ε = 1 ∨ ε = -1 := (abs_eq zero_le_one).1 (by
    have := congrArg norm cj
    rw [Complex.norm_conj, norm_mul, Complex.norm_intCast, eq_comm, mul_eq_right₀ (norm_ne_zero_iff.2 δ0)] at this
    exact_mod_cast this)
  have sg : 0 < x ↔ Even (k w) := by
    have : x = (mixedEmbedding F s).1 w * (mixedEmbedding F y).1 w := by simp [hx]
    have hy := hy w
    rw [this, mul_pos_iff, ← not_le (a := 0), ← not_le (a := 0), (nz s0 w).symm.le_iff_lt, (nz y0 w).symm.le_iff_lt, hy]
    exact pick _ _
  have p := Complex.normSq_pos.2 δ0
  rw [nm] at p
  rw [b]
  rcases one with rfl | rfl
  · rw [(sg.1 ((mul_pos_iff_of_pos_right big).1 (by simpa only [Int.cast_one, one_mul] using p))).neg_one_zpow, Int.cast_one]
  · rw [(Int.not_even_iff_odd.1 fun o => by nlinarith [mul_pos (sg.2 o) big, show (((-1 : ℤ) : ℝ)) = -1 by norm_num]).neg_one_zpow, Int.cast_neg, Int.cast_one]

end Dihedral
end MainClauses.ArithmeticGeometry.Congruence
