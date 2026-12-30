import Gln.GaussianModel.SteinbergForms.AbelianVarieties.IntegralModels

noncomputable section
namespace SteinbergForms.Abelian
open IsLocalRing NumberField
open scoped NNReal IntermediateField

namespace Reduction

scoped instance isAlgebraic : Algebra.IsAlgebraic ℚ Qbar := by convert AlgebraicClosure.isAlgebraic ℚ <;> exact Subsingleton.elim ..

theorem exists_denom (x : Qbar) : ∃ N : ℕ, 0 < N ∧ IsIntegral ℤ (N * x) := by
  obtain ⟨n, z, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (isAlgebraic.1 x)).exists_integral_multiple
  refine ⟨n.natAbs, by simpa, ?_⟩
  rw [← nsmul_eq_mul, ← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]; exact i.zsmul _

theorem finite_conj (x : Qbar) : (Set.range fun σ : Qbar →+* Qbar => σ x).Finite :=
  ((minpoly ℚ x).rootSet_finite Qbar).subset <| Set.range_subset_iff.2 fun σ =>
    Polynomial.rootSet_mapsTo σ.toRatAlgHom (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (isAlgebraic.1 x).isIntegral, minpoly.aeval ..⟩)

theorem surjective (σ : Qbar →+* Qbar) : Function.Surjective σ := (isAlgebraic.algHom_bijective σ.toRatAlgHom).2

open MvPolynomial in
theorem exists_comp {k : Type} [Field k] (E : Type) [Field E] [CharZero E] [Algebra E Qbar] (χ χ' : 𝓞 Qbar →+* k)
    (h : ∀ (y : 𝓞 Qbar) x, algebraMap E Qbar x = y → χ y = χ' y) : ∃ σ : Qbar ≃ₐ[E] Qbar, ∀ y, χ (RingOfIntegers.mapRingHom σ y) = χ' y := by
  classical
  have : Algebra.IsAlgebraic E Qbar := .tower_top (K := ℚ) E
  have : IsAlgClosure E Qbar := ⟨inferInstance, this⟩
  let : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  have : ContinuousSMul (Qbar ≃ₐ[E] Qbar) Qbar := continuousSMul_iff_stabilizer_isOpen.2 stabilizer_isOpen_of_isIntegral
  let m (σ : Qbar ≃ₐ[E] Qbar) : 𝓞 Qbar →+* 𝓞 Qbar := RingOfIntegers.mapRingHom σ
  refine (CompactSpace.iInter_nonempty (t := fun y => {σ | χ (m σ y) = χ' y}) (fun y => ?_) fun t => ?_).imp fun _ => Set.mem_iInter.1
  · convert (isClosed_discrete {x : Qbar | ∃ z : 𝓞 Qbar, z = x ∧ χ z = χ' y}).preimage (by fun_prop : Continuous fun σ : Qbar ≃ₐ[E] Qbar => σ • (y : Qbar))
    exact Set.ext fun σ => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨z, e, h⟩ => (congrArg χ (RingOfIntegers.ext e.symm)).trans h⟩
  let S := Set.range fun σ (y : t) => m σ y
  have : Fintype S := Set.Finite.fintype <| (Set.Finite.pi fun y : t => (finite_conj y.1).preimage RingOfIntegers.coe_injective.injOn).subset
    (by rintro _ ⟨σ, rfl⟩ y _; exact ⟨σ, rfl⟩)
  let P : MvPolynomial (t ⊕ t) (𝓞 Qbar) := ∏ w : S, ∑ i, (X (.inl i) - C (w.1 i)) * X (.inr i)
  have inv (σ) : P.map (m σ) = P := by
    rw [map_prod]
    refine Fintype.prod_bijective (fun w : S => (⟨m σ ∘ w, let ⟨τ, e⟩ := w.2; ⟨σ * τ, e ▸ rfl⟩⟩ : S))
      (Finite.injective_iff_bijective.1 fun a b e => Subtype.ext (funext fun i => RingOfIntegers.ext (σ.injective congr((($e).1 i : Qbar))))) _ _ (by simp)
  have eq : P.map χ = P.map χ' := MvPolynomial.ext _ _ fun d => by
    obtain ⟨x, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) ((P.coeff d : 𝓞 Qbar) : Qbar)).2 fun σ => by nth_rw 2 [← inv σ]; rw [coeff_map]; rfl
    rw [coeff_map, coeff_map, h _ x e]
  have := congrArg (aeval (R := k) (Sum.elim (fun i : t => C (χ' i)) (X (R := k)))) eq
  simp only [P, map_prod, map_sum, map_mul, map_sub, map_X, map_C, aeval_X, aeval_C, Sum.elim_inl, Sum.elim_inr, algebraMap_eq] at this
  obtain ⟨⟨_, σ, rfl⟩, -, z⟩ := Finset.prod_eq_zero_iff.1 (this.trans (Finset.prod_eq_zero (i := ⟨(↑), 1, rfl⟩) (Finset.mem_univ _) (by simp)))
  exact ⟨σ, Set.mem_iInter₂.2 fun y i => Eq.symm (by simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single ⟨y, i⟩ 1)) z)⟩

end Reduction

namespace QPlace
open Reduction
variable (P : QPlace) {x y : Qbar}

theorem v_le_of_isIntegral (h : IsIntegral ℤ x) : P.v x ≤ 1 := (Valuation.integer.integers P.v).mem_of_integral h.tower_top

theorem v_nat_le (k : ℕ) : P.v k ≤ 1 := natCast_mem P.v.integer k

theorem v_natCast_lt {k : ℕ} : P.v k < 1 ↔ P.p ∣ k := by
  refine ⟨fun l => by_contra fun n => ?_, by rintro ⟨j, rfl⟩; simpa using (mul_le_of_le_one_right' (P.v_nat_le j)).trans_lt P.v_lt⟩
  obtain ⟨a, b, e⟩ := (P.prime.coprime_iff_not_dvd.2 n).isCoprime
  have s {x} (a : ℤ) (l : P.v x < 1) : P.v (a * x) < 1 := by simpa using (mul_le_of_le_one_left' (intCast_mem P.v.integer a)).trans_lt l
  simpa [show (a * P.p + b * k : Qbar) = 1 from mod_cast e] using P.v.map_add_lt (s a P.v_lt) (s b l)

theorem v_natCast_eq {k : ℕ} : P.v k = 1 ↔ k.Coprime P.p := by
  rw [Nat.coprime_comm, P.prime.coprime_iff_not_dvd, ← v_natCast_lt, (P.v_nat_le k).not_lt_iff_eq]

theorem v_pos : 0 < P.v P.p := by simp [zero_lt_iff, P.prime.ne_zero]

def chi : 𝓞 Qbar →+* ResidueField P.v.valuationSubring := (residue _).comp ((algebraMap _ Qbar).codRestrict _ fun y => P.v_le_of_isIntegral y.2)

theorem residue_eq_zero {x : P.v.valuationSubring} : residue _ x = 0 ↔ P.v x < 1 := (residue_eq_zero_iff x).trans (P.v.mem_maximalIdeal_iff _)

theorem chi_eq {x y} : P.chi x = P.chi y ↔ P.v (x - y) < 1 := by rw [← sub_eq_zero, ← map_sub]; exact P.residue_eq_zero

section
variable {E : Type} [Field E] [NumberField E] (j τ : E →+* Qbar)

theorem exists_integers {x : E} (l : P.v (j x) ≤ 1) : ∃ a b : 𝓞 E, P.v (j b) = 1 ∧ x * b = a := by
  let I := RingHom.ker (P.chi.comp (RingOfIntegers.mapRingHom j))
  have mem (a) : a ∈ I ↔ P.v (j a) < 1 := P.residue_eq_zero
  have le (a : 𝓞 E) : P.v (j a) ≤ 1 := P.v_le_of_isIntegral (map_isIntegral_int j a.2)
  obtain ⟨a, ⟨b, n⟩, e⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq
    ⟨I, RingHom.ker_isPrime _, I.ne_bot_iff.2 ⟨P.p, by simpa [mem] using P.v_lt, by simp [P.prime.ne_zero]⟩⟩ x
  have one := (le b).eq_of_not_lt ((mem b).not.1 n)
  exact e.elim (fun e => ⟨a, b, one, e⟩) fun e => ⟨b, a, (le a).antisymm (one.ge.trans (by rw [show (b : E) = x * a from e.symm]; simpa using mul_le_of_le_one_left' l)), e⟩

omit [NumberField E] in
theorem le_of_integer (h : ∀ x, P.v (j x) ≤ 1 → P.v (τ x) ≤ 1) (x) : P.v (τ x) ≤ P.v (j x) := by
  by_contra! l
  have z : 0 < P.v (j x) := by simpa [zero_lt_iff] using l.ne_bot
  obtain ⟨m, small⟩ := NNReal.exists_pow_lt_of_lt_one P.v_pos ((div_lt_one (z.trans l)).2 l)
  obtain ⟨n, a, b⟩ := NNReal.exists_mem_Ioc_zpow (pow_pos z m).ne' ((one_lt_inv₀ P.v_pos).2 P.v_lt)
  have p := P.v_pos
  have c := h (x ^ m * (P.p : E) ^ (n + 1)) (by simpa [← le_div_iff₀ (zpow_pos p _), inv_zpow, -inv_zpow'] using b)
  rw [div_pow, div_lt_iff₀ (pow_pos (z.trans l) m)] at small
  rw [inv_zpow] at a
  refine c.not_gt ?_
  simpa [zpow_add_one₀ p.ne', mul_comm, mul_left_comm, mul_assoc] using (inv_lt_iff_one_lt_mul₀' (zpow_pos p n)).1 (a.trans small)

theorem exists_largest : ∃ π, P.v (j π) < 1 ∧ ∀ x, P.v (j x) < 1 → P.v (j x) ≤ P.v (j π) := by
  classical
  let I := RingHom.ker (P.chi.comp (RingOfIntegers.mapRingHom j))
  have mem (a) : a ∈ I ↔ P.v (j a) < 1 := P.residue_eq_zero
  obtain ⟨s, e⟩ := IsNoetherian.noetherian I
  rw [← Submodule.span_insert_zero, ← Finset.coe_insert] at e
  obtain ⟨π, m, max⟩ := (insert 0 s).exists_max_image (fun a : 𝓞 E => P.v (j a)) (by simp)
  refine ⟨π, (mem π).1 (e.le (Submodule.subset_span m)), fun x l => ?_⟩
  obtain ⟨a, b, one, k⟩ := P.exists_integers j l.le
  rw [show P.v (j x) = P.v (j a) by simp [← k, one]] at l ⊢
  refine Submodule.span_induction (p := fun (a : 𝓞 E) _ => P.v (j a) ≤ P.v (j π)) max (by simp) (fun _ _ _ _ a b => by simpa using P.v.map_add_le a b)
    (fun c _ _ a => by simpa using (mul_le_of_le_one_left' (P.v_le_of_isIntegral (map_isIntegral_int j c.isIntegral_coe))).trans a) (e.ge ((mem a).2 l))

end

theorem near_of_integers {σ : Qbar →+* Qbar} {n : ℕ} (h : ∀ y, P.chi (RingOfIntegers.mapRingHom σ y) = P.chi y ^ n) (l : P.v x ≤ 1) : P.v (σ x - x ^ n) < 1 := by
  have : NumberField ℚ⟮x⟯ := { to_finiteDimensional := by convert IntermediateField.adjoin.finiteDimensional (isAlgebraic.1 x).isIntegral }
  obtain ⟨a, b, one, e⟩ := P.exists_integers (algebraMap ℚ⟮x⟯ Qbar) (x := IntermediateField.AdjoinSimple.gen ℚ x) l
  have k (a : 𝓞 ℚ⟮x⟯) : P.v (σ (a : ℚ⟮x⟯) - (a : ℚ⟮x⟯) ^ n) < 1 := P.chi_eq.1 ((h (RingOfIntegers.mapRingHom (algebraMap ℚ⟮x⟯ Qbar) a)).trans (map_pow ..).symm)
  have u := (P.v.map_eq_of_sub_lt ((k b).trans_eq (by rw [map_pow]; exact (one_pow n).symm.trans (one ▸ rfl)))).trans (map_pow ..)
  have := P.v.map_sub_lt (k a) ((map_mul P.v (x ^ n) _).trans_lt ((mul_le_of_le_one_left' (by simpa using pow_le_one' l n)).trans_lt (k b)))
  rw [← e] at this
  replace one : P.v (b : ℚ⟮x⟯) = 1 := one
  rw [← mul_one (P.v _), show (1 : ℝ≥0) = P.v (σ (b : ℚ⟮x⟯)) by rw [u, one, one_pow], ← map_mul, u, one, one_pow]
  convert this using 2; simp; ring

theorem exists_v_algebraMap (F : Type) [Field F] [NumberField F] [Algebra F Qbar]
    (h : ∀ σ : Qbar →ₐ[F] Qbar, (∀ y, P.v y ≤ 1 → P.v (σ y - y) < 1) → σ x = x) : ∃ k, P.v (algebraMap F Qbar k) = P.v x := by
  classical
  obtain rfl | x0 := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  have : Algebra.IsAlgebraic F Qbar := .tower_top (K := ℚ) F
  have : IsAlgClosure F Qbar := ⟨inferInstance, this⟩
  obtain ⟨E, _, _, _, _, j, ξ, rfl, gen⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (_ : FiniteDimensional F E) (j : E →ₐ[F] Qbar) (ξ : E),
      j ξ = x ∧ ∀ τ : E →ₐ[F] Qbar, τ ξ = x → τ = j :=
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) x)
    ⟨F⟮x⟯, _, .of_module_finite F _, _, this, F⟮x⟯.val, IntermediateField.AdjoinSimple.gen F x, rfl, fun τ e => IntermediateField.adjoin_algHom_ext F (by rintro _ rfl; exact e)⟩
  have le (τ : E →ₐ[F] Qbar) (a : 𝓞 E) : P.v (τ a) ≤ 1 := P.v_le_of_isIntegral (map_isIntegral_int τ a.2)
  have pos : 0 < P.v (j ξ) := zero_lt_iff.2 (P.v.ne_zero_iff.2 x0)
  have ex (τ : E →ₐ[F] Qbar) : ∃ z : 𝓞 E, P.v (j z) = 1 ∧ P.v (τ ξ) * P.v (τ z) ≤ P.v (j ξ) := by
    by_cases! c : ∃ z : 𝓞 E, P.v (j z) = 1 ∧ P.v (τ z) < 1
    · obtain ⟨z, one, l⟩ := c
      obtain ⟨n, h⟩ := (((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one l).const_mul (P.v (τ ξ))).eventually (ge_mem_nhds ((mul_zero _).trans_lt pos))).exists
      exact ⟨z ^ n, by simp [one], by simpa using h⟩
    refine ⟨1, by simp, by simpa using P.le_of_integer j.toRingHom τ.toRingHom (fun y l => by
      obtain ⟨a, b, one, e⟩ := P.exists_integers j.toRingHom l
      exact (le_mul_of_one_le_right' (c b one)).trans (by simpa [← e] using le τ a)) ξ⟩
  choose z one small using ex
  obtain ⟨η, eq, bound⟩ : ∃ η, P.v (j η) = P.v (j ξ) ∧ ∀ τ : E →ₐ[F] Qbar, P.v (τ η / j ξ) ≤ 1 := ⟨ξ * ∏ τ, (z τ : E), by simp [one], fun τ => by
    simp only [map_div₀, div_le_one pos, map_mul, map_prod]
    exact (mul_le_mul' le_rfl (by rw [Fintype.prod_eq_mul_prod_compl τ]; exact mul_le_of_le_one_right' (Finset.prod_le_one fun _ _ => le τ _))).trans (small τ)⟩
  let χ (τ : E →ₐ[F] Qbar) := (P.chi.comp (RingOfIntegers.mapRingHom τ.toRingHom)).toMonoidHom
  have inj {τ} (e : χ τ = χ j) : τ = j := gen τ <| by
    algebraize [j.toRingHom]
    have : Algebra.IsAlgebraic E Qbar := .tower_top (K := F) E
    obtain ⟨ρ, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := Qbar) τ
    obtain ⟨σ, k⟩ := exists_comp E (P.chi.comp (RingOfIntegers.mapRingHom ρ.toRingHom)) P.chi fun y a q => by
      obtain ⟨y, i⟩ := y
      obtain rfl : j a = y := q
      exact congr($e ⟨a, (isIntegral_algHom_iff j.toRingHom.toIntAlgHom j.injective).1 i⟩)
    exact (congrArg ρ (σ.commutes ξ).symm).trans (h (ρ.comp (σ.restrictScalars F).toAlgHom) fun y l => by
      simpa using P.near_of_integers (σ := (ρ.comp (σ.restrictScalars F).toAlgHom).toRingHom) (n := 1) (fun y => (k y).trans (pow_one _).symm) l)
  let c (τ) := residue P.v.valuationSubring ⟨_, bound τ⟩
  obtain ⟨y, n⟩ := Function.ne_iff.1 (show ∑ τ, c τ • ⇑(χ τ) ≠ 0 from fun e => by
    refine (linearIndependent_monoidHom (𝓞 E) _).notMem_span_image (s := {χ j}ᶜ) (x := χ j) (by simp) ?_
    rw [Fintype.sum_eq_add_sum_compl j, add_eq_zero_iff_eq_neg] at e
    rw [← Submodule.smul_mem_iff _ (show c j ≠ 0 from P.residue_eq_zero.not.2 (by simp [eq, div_self pos.ne'])), e]
    exact neg_mem (sum_mem fun τ m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, mt inj (by simpa using m), rfl⟩)))
  let s : P.v.valuationSubring := ∑ τ, ⟨_, bound τ⟩ * ⟨_, le τ y⟩
  have unit : P.v s = 1 := LE.le.eq_of_not_lt s.2 (P.residue_eq_zero.not.1 (by simpa only [s, map_sum, map_mul, Finset.sum_apply] using! n))
  refine ⟨Algebra.trace F E (η * y), eq_of_div_eq_one ?_⟩
  rw [trace_eq_sum_embeddings, ← map_div₀, ← unit]
  simp [s, Finset.sum_div, mul_div_right_comm]

end QPlace
end SteinbergForms.Abelian
