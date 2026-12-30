import Gln.GaussianModel.RankTwo.Lattices.Mertens

noncomputable section
namespace RankTwoForms.Integers.Orbits.Apart
open Filter Topology Angle

theorem norm_two_smul {z : Angle} (h : ‖z‖ < 1 / 4) : ‖2 • z‖ = 2 * ‖z‖ := by
  obtain ⟨x, rfl, e⟩ := exists_norm_eq z
  obtain ⟨y, rfl⟩ : ∃ y, Adele.inf y = x := ⟨x.1, Prod.ext rfl (Adele.snd_eq_zero (by linarith)).symm⟩
  have : ‖((2 : ℕ) * Adele.inf y : Adele)‖ = 2 * ‖Adele.inf y‖ := by
    rw [← nsmul_eq_mul, ← map_nsmul, Adele.norm_inf, Adele.norm_inf, RCLike.norm_nsmul ℝ, nsmul_eq_mul]; rfl
  rw [← coe_natCast_mul, norm_coe (by rw [this, e]; linear_combination 2 * h), this, e]

theorem exists_torsion {θ : Angle} (n : θ ≠ 0) : ∃ x, frac x ≠ 0 ∧ frac x ∈ closure (.range fun n : ℤ => n • θ) := by
  let H := (AddSubgroup.zmultiples θ).topologicalClosure
  have mem : θ ∈ H := subset_closure (AddSubgroup.mem_zmultiples θ)
  by_contra! no
  have free {z} (m : z ∈ H) (n : z ≠ 0) {k : ℤ} (o : k ≠ 0) : 0 < ‖k • z‖ := norm_pos_iff.2 fun e => by
    obtain ⟨b, -, rfl⟩ := (smul_eq_zero_iff (a := k) (z := z) (mod_cast o)).1 (by rwa [Int.cast_smul_eq_zsmul])
    exact no _ n m
  obtain ⟨ε, p, low⟩ := (isClosed_closure.inter (isClosed_le continuous_const continuous_norm) : IsClosed (H ∩ {z : Angle | 1 / 4 ≤ ‖z‖})).isCompact.exists_forall_le'
    (f := fun z => ‖2 • z‖) (by fun_prop) (a := 0) fun z m => by
      simpa only [ofNat_zsmul] using free m.1 (norm_pos_iff.1 (lt_of_lt_of_le (by simp) m.2)) two_ne_zero
  have small (a : ℕ) {z} (m : z ∈ H) (l : ‖2 ^ a • z‖ < ε) : 2 ^ a * ‖z‖ < ε := by
    induction a generalizing z with
    | zero => simpa using l
    | succ a h =>
      replace h := h (nsmul_mem m 2) (by rwa [smul_smul])
      rwa [pow_succ, mul_assoc, ← norm_two_smul (not_le.1 fun k => (low z ⟨m, k⟩).not_gt
        ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)).trans_lt h))]
  obtain ⟨t, -, fin, cover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := Angle)) (half_pos p)
  choose c m near using fun z => Set.mem_iUnion₂.1 (cover (Set.mem_univ z))
  let S := Finset.range (fin.toFinset.card + 1)
  obtain ⟨a, big⟩ := (S.offDiag.eventually_all.2 fun x m => ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const
    (free mem n (k := x.1 - x.2) (by grind))).eventually_ge_atTop ε).exists
  obtain ⟨i, u, j, v, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := S) (t := fin.toFinset) (f := fun i => c (2 ^ a • i • θ)) (by simp [S])
    fun _ _ => by simpa using m _
  refine (big (i, j) (Finset.mem_offDiag.2 ⟨u, v, ne⟩)).not_gt (small a (zsmul_mem mem _) ?_)
  rw [sub_smul, smul_sub, ← dist_eq_norm, natCast_zsmul, natCast_zsmul, ← add_halves ε]
  exact (dist_triangle_right ..).trans_lt (add_lt_add (near _) (e ▸ near _))

theorem dense_map {M : Submodule FldInt Fld} (h : ∀ a : FldInt, a ≠ 0 → ∃ x ∈ M, frac (a • x) ≠ 0) : Dense (M.map frac : Set Angle) := by
  have inf : (M.map frac : Set Angle).Infinite := fun f => by
    have : Finite (M.map frac) := f
    obtain ⟨x, m, n⟩ := h (Nat.card (M.map frac)) (mod_cast Nat.card_pos.ne')
    rw [map_smul, Nat.cast_smul_eq_nsmul] at n
    exact n (congrArg Subtype.val (card_nsmul_eq_zero' (G := M.map frac) (x := ⟨_, x, m, rfl⟩)))
  refine Metric.dense_iff.2 fun z ε e => ?_
  have C := Adele.cellSize_pos
  have p : 0 < min 1 (ε / Adele.cellSize) := by positivity
  obtain ⟨t, -, fin, cover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := Angle)) (half_pos p)
  choose c m near using fun z => Set.mem_iUnion₂.1 (cover (Set.mem_univ z))
  obtain ⟨a, u, b, v, ne, eq⟩ := inf.exists_ne_map_eq_of_mapsTo (fun z _ => m z) fin
  have l := (dist_triangle_right a b (c a)).trans_lt (add_lt_add (near a) (eq ▸ near b))
  obtain ⟨x, ex, nx⟩ := exists_norm_eq (a - b)
  rw [add_halves, dist_eq_norm, ← nx, lt_min_iff, lt_div_iff₀' C] at l
  obtain ⟨x, rfl⟩ : ∃ y, Adele.inf y = x := ⟨x.1, Prod.ext rfl (Adele.snd_eq_zero l.1).symm⟩
  have mem : ofArch x ∈ M.map frac := by rw [ofArch_apply, ex]; exact sub_mem u v
  obtain ⟨y, rfl⟩ : ∃ y, toArch y = x := by
    obtain ⟨y, -, e⟩ := mem
    obtain ⟨k, -, e⟩ := (ofArch_eq_zero (x := x - toArch y)).1 (by rw [map_sub, ← e, frac_apply, sub_self])
    exact ⟨k + y, by simp [e]⟩
  have y0 : y ≠ 0 := fun e => sub_ne_zero.2 ne (by rw [← ex, e, map_zero, map_zero]; rfl)
  obtain ⟨z, rfl⟩ := ofArch_surjective z
  obtain ⟨z, rfl⟩ : ∃ w, w * toArch y = z := ⟨z * toArch y⁻¹, by rw [mul_assoc, ← map_mul]; simp [y0]⟩
  refine ⟨_, ?_, Submodule.smul_mem _ (Adele.floor (.inf z)) mem⟩
  rw [← ofArch_mul, mem_ball_iff_norm', ← map_sub, ← sub_mul, ofArch_apply]
  grw [norm_coe_le, Adele.norm_inf, norm_mul_le]
  exact lt_of_le_of_lt (mul_le_mul ((norm_fst_le _).trans (Adele.norm_sub_floor (.inf z))) (Adele.norm_inf _).ge (norm_nonneg _) C.le) l.2

theorem eventually_notMem {a : FldInt} (n : a ≠ 0) : ∀ᶠ p : RayPrime in cofinite, a ∉ p.asIdeal :=
  ((tendsto_natCast_atTop_atTop.comp RayPrime.tendsto_val).eventually_gt_atTop _).mono fun p l m => (p.le_norm_of_mem n m).not_gt l

theorem frequently_coprime {a : FldInt} (n : a ≠ 0) : ∃ᶠ p : RayPrime in cofinite, p.Principal ∧ IsCoprime p.gen a :=
  RayPrime.frequently_principal.mp ((eventually_notMem n).mono fun p m h => ⟨h, p.isCoprime_gen_iff.2 m⟩)

theorem exists_order (x : Fld) : ∃ a : FldInt, a ≠ 0 ∧ a • frac x = 0 := by
  obtain ⟨⟨b, a⟩, e⟩ := IsLocalization.surj (nonZeroDivisors FldInt) x
  refine ⟨natLevel * a, mul_ne_zero (mod_cast natLevel_pos.ne') (nonZeroDivisors.coe_ne_zero a), ?_⟩
  rw [← map_smul, frac_eq_zero]
  exact ⟨natLevel * b, Ideal.mul_mem_right _ _ natLevel_mem, by simp [Algebra.smul_def, ← e]; ring⟩

theorem exists_period (x : Fld) : ∃ i > 0, ∃ᶠ p : RayPrime in cofinite, p.Principal ∧ p.gen ^ i • frac x = frac x := by
  obtain ⟨a, n, z⟩ := exists_order x
  have := Ideal.finiteQuotientOfFreeOfNeBot (.span {a}) (by simpa)
  refine ⟨Nat.card (FldInt ⧸ Ideal.span {a})ˣ, Nat.card_pos, (frequently_coprime n).mono fun p => .imp_right fun c => ?_⟩
  obtain ⟨u, e⟩ : IsUnit (Ideal.Quotient.mk (.span {a}) p.gen) := by simpa [isCoprime_zero_right] using c.map (Ideal.Quotient.mk (.span {a}))
  obtain ⟨k, e⟩ : a ∣ p.gen ^ Nat.card (FldInt ⧸ Ideal.span {a})ˣ - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_pow, ← e, ← Units.val_pow_eq_pow_val, pow_card_eq_one']; rfl
  rw [eq_add_of_sub_eq e, add_smul, mul_comm, mul_smul, z]; simp

theorem exists_inverse (x : Fld) (k : ℕ) : ∃ u : FldInt, ∃ᶠ p : RayPrime in cofinite, p.Principal ∧ p.gen ^ k • frac (u • x) = frac x := by
  obtain ⟨a, n, z⟩ := exists_order x
  obtain ⟨_ | i, o, h⟩ := exists_period x; · omega
  have : (Set.range fun u : FldInt => frac (u • x)).Finite := .subset (s := {z | a • z = 0})
    (Nat.finite_of_card_ne_zero ((card_torsion n).trans_ne (by simpa))) (Set.range_subset_iff.2 fun u => by simp [smul_comm a, z])
  refine (Set.exists_range_iff (p := fun z => ∃ᶠ p : RayPrime in cofinite, p.Principal ∧ p.gen ^ k • z = frac x)).1
    (this.frequently_exists.1 (h.mono fun p ⟨o, e⟩ => ⟨_, ⟨p.gen ^ (i * k), rfl⟩, o, ?_⟩))
  convert Function.iterate_fixed (f := (p.gen ^ (i + 1) • ·)) e k using 1
  simp only [smul_iterate, map_smul, smul_smul]; congr 1; ring

end RankTwoForms.Integers.Orbits.Apart
