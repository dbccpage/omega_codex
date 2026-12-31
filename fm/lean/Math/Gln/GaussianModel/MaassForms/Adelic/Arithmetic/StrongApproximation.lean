import Gln.GaussianModel.MaassForms.Adelic.Unipotent

noncomputable section
namespace Maass.Adelic
open Filter Topology Matrix Set
open scoped MatrixGroups Pointwise
attribute [-simp] Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem norm_other_prime {p q : ℕ} [Fact q.Prime] (h : p.Prime) (n : p ≠ q) : ‖(p : ℚ_[q])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out h).2 n.symm)

theorem exists_polar_part (x : ℚ_[ℓ]) : ∃ q : ℚ, ‖x - q‖ ≤ 1 ∧ ∀ (p : ℕ) [Fact p.Prime], ℓ ≠ p → ‖(q : ℚ_[p])‖ ≤ 1 := by
  obtain ⟨k, h⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).mul_const x).norm.eventually_le_const
    (u := 1) (by simp)).exists
  let y : ℤ_[ℓ] := ⟨_, h⟩
  obtain ⟨z, e⟩ := Ideal.mem_span_singleton.1 (y.appr_spec k)
  have e : ℓ ^ k * x - y.appr k = ℓ ^ k * z := congrArg Subtype.val e
  refine ⟨y.appr k / ℓ ^ k, le_of_eq_of_le (congrArg _ ?_) z.2, fun p _ n => ?_⟩
  · have := NeZero.ne (ℓ : ℚ_[ℓ])
    push_cast; field_simp; linear_combination e
  · simpa [norm_other_prime Fact.out n] using IsUltrametricDist.norm_natCast_le_one _ _

theorem exists_rat_sub_mem_Zhat (x : Af ℓ) : ∃ q : ℚ, ‖(q : ℚ_[ℓ])‖ ≤ 1 ∧ x - algebraMap ℚ _ q ∈ Zhat ℓ := by
  choose q a b using fun p => exists_polar_part (ev p x)
  have f := eventually_cofinite.1 x.eventually
  have k (s : Finset (Away ℓ)) (p : ℕ) [Fact p.Prime] (h : ∀ r ∈ s, r.1 ≠ p) : ‖((∑ r ∈ s, q r : ℚ) : ℚ_[p])‖ ≤ 1 := by
    push_cast; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun r m => b r p (h r m)
  refine ⟨∑ p ∈ f.toFinset, q p, k _ _ fun r _ => r.2.2, mem_box_one.2 fun p => ?_⟩
  rw [map_sub, ev_algebraMap]
  by_cases m : p ∈ f.toFinset
  · rw [← Finset.add_sum_erase _ _ m, Rat.cast_add, ← sub_sub]
    exact (PadicInt.subring p).sub_mem (a p) (k _ _ fun r h => Subtype.coe_ne_coe.2 (Finset.ne_of_mem_erase h))
  · exact (PadicInt.subring p).sub_mem (by simpa using m) (k _ _ fun r h e => m (Subtype.ext e ▸ h))

theorem exists_rat_sub_mem_box {M : ℚ} (h : M ≠ 0) (x : Af ℓ) : ∃ q : ℚ, ‖(q : ℚ_[ℓ])‖ ≤ ‖(M : ℚ_[ℓ])‖ ∧ algebraMap ℚ _ q - x ∈ box ℓ M := by
  obtain ⟨q, a, b⟩ := exists_rat_sub_mem_Zhat (M⁻¹ • x)
  refine ⟨M * q, by simpa using mul_le_of_le_one_right (norm_nonneg _) a, (mem_box_iff h).2 ?_⟩
  convert neg_mem b using 1; ext; simp [mul_sub, h]

theorem Af.exists_box_nhds {x : Af ℓ} {s} (h : s ∈ 𝓝 x) : ∃ n : ℕ, n ≠ 0 ∧ ∀ y, y - x ∈ box ℓ n → y ∈ s := by
  obtain ⟨n, a, b⟩ := exists_box_subset ((continuous_add_const x).tendsto' 0 x (zero_add x) h)
  exact ⟨n, by rintro rfl; simp at a, fun y m => by simpa using b m⟩

theorem box_mul_zpow (M : ℚ) (k : ℤ) : box ℓ (M * ℓ ^ k) = box ℓ M := by
  ext; exact forall_congr' fun p => by simp [norm_other_prime Fact.out p.2.2.symm]

theorem denseRange_rat : DenseRange (algebraMap ℚ (𝔸 ℓ)) := fun (t, x) => mem_closure_iff_nhds.2 fun s h => by
  obtain ⟨u, a, v, b, l⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨n, z, b⟩ := Af.exists_box_nhds b
  obtain ⟨ε, e, a⟩ := Metric.mem_nhds_iff.1 a
  obtain ⟨q, -, m⟩ := exists_rat_sub_mem_box (Nat.cast_ne_zero.2 z) x
  have L : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain ⟨k, d⟩ := (((tendsto_pow_atTop_atTop_of_one_lt L).const_div_atTop (n : ℝ)).eventually_lt_const e).exists
  obtain ⟨j, c, -⟩ := existsUnique_zsmul_near_of_pos' (show (0 : ℝ) < n / ℓ ^ k by positivity) (t - q)
  refine ⟨_, l ⟨a ?_, b _ ?_⟩, q + j * (n / ℓ ^ k), rfl⟩
  · simp only [zsmul_eq_mul] at c
    simp [Real.dist_eq, abs_lt]; constructor <;> linarith
  · have w := box_mul_zpow (ℓ := ℓ) n (-k) ▸ self_mem_box (M := n * ℓ ^ (-k : ℤ))
    convert add_mem m (zsmul_mem w j) using 1
    ext; simp only [Prod.algebraMap_apply, map_sub, (ev _).map_add, map_zsmul, ev_algebraMap]; simp; ring

theorem denseRange_rat_finite : DenseRange (algebraMap ℚ (Af ℓ × ℚ_[ℓ])) := fun (x, t) => mem_closure_iff.2 fun s o h => by
  obtain ⟨v, u, a, b, c, d, l⟩ := isOpen_prod_iff.1 o _ _ h
  obtain ⟨n, z, a⟩ := Af.exists_box_nhds (a.mem_nhds c)
  obtain ⟨r, m⟩ := (Padic.denseRange_ratCast ℓ).exists_mem_open b ⟨t, d⟩
  obtain ⟨ε, e, b⟩ := Metric.isOpen_iff.1 b _ m
  obtain ⟨k, h⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).const_mul (n : ℚ_[ℓ])).norm.eventually_lt_const
    (u := ε) (by simpa)).exists
  obtain ⟨q, c, d⟩ := exists_rat_sub_mem_box (M := n * ℓ ^ (k : ℤ)) (by simp [z, NeZero.ne]) (x - algebraMap ℚ _ r)
  rw [box_mul_zpow] at d
  refine ⟨_, l ⟨a _ ?_, b ?_⟩, q + r, rfl⟩
  · convert d using 1; simp; ring
  · simpa using c.trans_lt (c := ε) (by simpa using h)

theorem denseRange_SL_of {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {f : ℚ →+* R} (d : DenseRange f)
    (h : ∀ {a b c d : R}, a * d - b * c = 1 → ∃ x, IsUnit (c + x * a)) : DenseRange fun γ : SL(2, ℚ) => γ.map f := fun g => by
  let S := (SpecialLinearGroup.map (n := Fin 2) f).range.topologicalClosure
  have u x : upper x ∈ S := map_mem_closure continuous_upper (d x) (forall_mem_range.2 fun q => ⟨upper q, map_upper ..⟩)
  have l x : lower x ∈ S := map_mem_closure continuous_lower (d x) (forall_mem_range.2 fun q => ⟨lower q, map_lower ..⟩)
  obtain ⟨x, k⟩ := h (det_entries g)
  obtain ⟨a, b, c, e⟩ := exists_unipotents g k
  exact e ▸ S.mul_mem (mul_mem (mul_mem (l _) (u a)) (l b)) (u c)

theorem denseRange_SL : DenseRange fun γ : SL(2, ℚ) => γ.map (algebraMap ℚ (𝔸 ℓ)) := denseRange_SL_of denseRange_rat fun e =>
  have ⟨x, h⟩ := exists_isUnit_field (congrArg Prod.fst e)
  have ⟨y, k⟩ := Af.exists_isUnit (congrArg Prod.snd e)
  ⟨(x, y), Prod.isUnit_iff.2 ⟨h, k⟩⟩

theorem denseRange_SL_finite : DenseRange fun γ : SL(2, ℚ) => (γ.map (algebraMap ℚ (Af ℓ)), γ.map (algebraMap ℚ ℚ_[ℓ])) := by
  have d := denseRange_SL_of (denseRange_rat_finite (ℓ := ℓ)) fun e =>
    have ⟨x, h⟩ := Af.exists_isUnit (congrArg Prod.fst e)
    have ⟨y, k⟩ := exists_isUnit_field (congrArg Prod.snd e)
    ⟨(x, y), Prod.isUnit_iff.2 ⟨h, k⟩⟩
  have s : Function.Surjective fun g : SL(2, Af ℓ × ℚ_[ℓ]) => (g.map (RingHom.fst _ _), g.map (RingHom.snd _ _)) := fun g => ⟨pairSL g, rfl⟩
  exact s.denseRange.comp d (.prodMk (.specialLinearGroup_map continuous_fst) (.specialLinearGroup_map continuous_snd))

theorem exists_mul_unit (x : (Af ℓ)ˣ) : ∃ q : ℚ, 0 < q ∧ ‖(q : ℚ_[ℓ])‖ = 1 ∧ ∀ p : Away ℓ, ‖ev p x.1‖ = ‖(q : ℚ_[p])‖ := by
  have f : ∀ᶠ p in cofinite, ‖ev p x.1‖ = 1 := by
    filter_upwards [x.1.eventually, x⁻¹.1.eventually] with p a b
    refine a.antisymm (le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) b))
    rw [← norm_mul, ← map_mul, x.mul_inv, map_one, norm_one]
  rw [eventually_cofinite] at f
  refine ⟨∏ p ∈ f.toFinset, p.1 ^ (ev p x.1).valuation, Finset.prod_pos fun p _ => zpow_pos (mod_cast p.2.1.pos) _, ?_, fun p => ?_⟩ <;>
    rw [Rat.cast_prod, norm_prod]
  · exact Finset.prod_eq_one fun p _ => by simp [norm_other_prime p.2.1 p.2.2]
  have e : ‖((p.1 ^ (ev p x.1).valuation : ℚ) : ℚ_[p])‖ = ‖ev p x.1‖ := by simp [Padic.norm_eq_zpow_neg_valuation (x.isUnit.map (ev p)).ne_zero]
  rw [Finset.prod_eq_single p (fun q _ h => by simp [norm_other_prime q.2.1 (Subtype.coe_ne_coe.2 h)]) (by rw [e]; simp), e]

theorem exists_jacobi_of_dvd {d : ℤ} (h : d.natAbs ∣ ℓ) (o : d ≠ 1) : ∃ n, ¬ℓ ∣ n ∧ jacobiSym d n = -1 := by
  have P : ℓ.Prime := Fact.out
  obtain h | h := (Nat.dvd_prime P).1 h
  · obtain rfl : d = -1 := by omega
    by_cases e : ℓ = 3
    exacts [⟨7, by subst e; norm_num⟩, ⟨3, by rwa [Nat.prime_dvd_prime_iff_eq P Nat.prime_three], by norm_num⟩]
  obtain rfl | t := eq_or_ne ℓ 2
  · exact ⟨5, by obtain rfl | rfl := Int.natAbs_eq_iff.1 h <;> norm_num⟩
  obtain ⟨x, s⟩ := FiniteField.exists_nonsquare (F := ZMod ℓ) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨n, a : n % 4 = 1, b⟩ := Nat.chineseRemainder (((Nat.coprime_primes Nat.prime_two P).2 t.symm).pow_left 2) 1 x.val
  obtain rfl : (n : ZMod ℓ) = x := by simpa using (ZMod.natCast_eq_natCast_iff ..).2 b
  have e : jacobiSym ℓ n = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (P.odd_of_ne_two t) a, ZMod.nonsquare_iff_jacobiSym_eq_neg_one]; simpa
  refine ⟨n, fun d => s (by simp [(ZMod.natCast_eq_zero_iff ..).2 d]), ?_⟩
  obtain rfl | rfl := Int.natAbs_eq_iff.1 h
  · exact e
  · rw [jacobiSym.neg _ (by grind), e, ZMod.χ₄_nat_one_mod_four a, one_mul]

theorem isSquare_of_finite {q : ℚ} (h : IsSquare (algebraMap ℚ (Af ℓ) q)) : IsSquare q := by
  obtain ⟨c, d, rfl, f⟩ : ∃ (c : ℚ) (d : ℤ), q = c ^ 2 * d ∧ Squarefree d := by
    obtain ⟨c, d, e, f⟩ := exists_sq_mul_squarefree (q.num * q.den)
    refine ⟨c / q.den, d, ?_, f⟩
    qify at e; field_simp; linear_combination q.den * q.mul_den_eq_num - e
  obtain rfl | z := eq_or_ne c 0
  · simp
  have s (p : ℕ) [P : Fact p.Prime] (n : p ≠ ℓ) : IsSquare (d : ℤ_[p]) := by
    have := (h.map (ev ⟨p, P.1, n⟩)).div (.sq (c : ℚ_[p]))
    rw [ev_algebraMap] at this
    obtain ⟨y, e⟩ : IsSquare (d : ℚ_[p]) := by simpa [z] using this
    have := Padic.norm_int_le_one (p := p) d
    exact ⟨⟨y, by rw [e, norm_mul] at this; nlinarith⟩, Subtype.ext e⟩
  have e := Nat.eq_prime_pow_of_unique_prime_dvd (n := d.natAbs) (p := ℓ) (by simpa using f.ne_zero) fun {p} P k => by
    by_contra n
    have := Fact.mk P
    obtain ⟨y, e⟩ := s p n
    have a := (PadicInt.pow_p_dvd_int_iff (p := p) 1 d).2 (by simpa using Int.natCast_dvd.2 k)
    rw [pow_one, e, PadicInt.prime_p.dvd_mul, or_self] at a
    exact (Nat.prime_iff_prime_int.1 P).not_isUnit (f p (sq (p : ℤ) ▸ (PadicInt.pow_p_dvd_int_iff 2 d).1 (by rw [sq, e]; exact mul_dvd_mul a a)))
  obtain rfl | o := eq_or_ne d 1
  · simpa using IsSquare.sq c
  obtain ⟨n, a, b⟩ := exists_jacobi_of_dvd ((Int.squarefree_natAbs.2 f).isRadical _ _ e.dvd) o
  obtain ⟨p, P, k, j⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one b
  have := Fact.mk P
  exact (ZMod.nonsquare_of_jacobiSym_eq_neg_one j (by simpa using (s p fun e => a (e ▸ k)).map PadicInt.toZMod)).elim

end Maass.Adelic
