import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Dilation

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Filter Topology

variable [Datum] {x : Special} {y : CMPoint} {g a b : Gt} {I : Ideal Addr} {V : Set Addr}

theorem exists_fixed_of_mem (g : Gt) {d} (m : d ∈ x.pt.field) (n : d ≠ 0) :
    ∃ a : Gt, a • g • x.point = g • x.point ∧ a.1.1 = g.1.1 * addr d * g.1⁻¹.1 ∧ modulus a.1 = ‖(matL d).det‖⁻¹ :=
  ⟨g * toGt (.mk0 d n) * g⁻¹, by simp [mul_smul, Special.smul_point_eq_iff.2 ⟨.mk0 d n, m, rfl⟩], rfl, by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, mul_comm, ← map_mul]; simp [modulus_unitAddr]⟩

theorem exists_mem_of_fixed (h : a • g • x.point = g • x.point) : ∃ d ∈ x.pt.field, a.1.1 = g.1.1 * addr d * g.1⁻¹.1 :=
  have ⟨d, m, e⟩ := (Special.smul_point_eq_iff (g := g⁻¹ * a * g) (x := x)).1 (by simp [mul_smul, h])
  ⟨d, m, by rw [← val_unitAddr, ← val_toGt, e]; simp [mul_assoc]⟩

theorem commute_of_fixed (h : a • y = y) (k : b • y = y) : Commute a.1.1 b.1.1 := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  obtain ⟨c, m, e⟩ := exists_mem_of_fixed h
  obtain ⟨d, n, f⟩ := exists_mem_of_fixed k
  have : Commute c d := congrArg Subtype.val (x.isField.mul_comm ⟨c, m⟩ ⟨d, n⟩)
  simp [commute_iff_eq, e, f, mul_assoc, (this.map addr).left_comm]

theorem exists_tendsto_ideal (n : I ≠ ⊥) : ∃ (d : ℕ → D) (w : ℕ → Addr), (∀ n, w n ∈ I) ∧ (∃ᶠ n in atTop, d n ≠ 0) ∧
    Tendsto (fun n => addr (d n) - w n) atTop (𝓝 0) ∧ Tendsto (fun n => matL (d n)) atTop (𝓝 0) := by
  obtain ⟨w, m, n⟩ := I.ne_bot_iff.1 n
  obtain ⟨_, k, t⟩ := mem_closure_iff_seq_limit.1 (show 0 ∈ closure (addr '' {0}ᶜ) from mem_closure_iff_nhds.2 fun V h =>
    have ⟨d, i, m⟩ := exists_inert_mem h; ⟨_, m, d, fun (e : d = 0) => i.1 (e ▸ zero_mem _), rfl⟩)
  choose c z e using k
  obtain rfl := funext e
  have : LocallyCompactSpace (M3 ℚ_[ℓ]) := inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℚ_[ℓ]))
  have : FirstCountableTopology (M3 ℚ_[ℓ]) := inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℚ_[ℓ]))
  obtain ⟨B, b, o⟩ := exists_compact_mem_nhds (0 : M3 ℚ_[ℓ])
  obtain ⟨C, k, h⟩ := exists_compact_addr o
  let u n := addr (c n)⁻¹ * w
  choose a h using fun n => h (u n) 0
  obtain ⟨p, -, φ, s, l⟩ := (k.prod b).tendsto_subseq (x := fun n => (addr (a n) + u n, matL (a n))) (by simpa using h)
  have d := (l.comp (tendsto_add_atTop_nat 1)).sub l
  rw [sub_self] at d
  refine ⟨fun n => a (φ (n + 1)) - a (φ n), fun n => u (φ n) - u (φ (n + 1)), fun _ => sub_mem (I.mul_mem_left _ m) (I.mul_mem_left _ m),
    fun h => n ?_, d.fst_nhds.congr fun n => by simp; abel, by simpa using d.snd_nhds⟩
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  have q n (g : N ≤ n) : a (φ n) = a (φ N) := by
    induction n, g using Nat.le_induction with
    | base => rfl
    | succ n g i => exact (sub_eq_zero.1 (not_not.1 (h n g))).trans i
  have := (t.comp s.tendsto_atTop).mul (l.fst_nhds.sub_const (addr (a (φ N))))
  rw [zero_mul] at this
  refine tendsto_nhds_unique tendsto_const_nhds (this.congr' (eventually_atTop.2 ⟨N, fun n g => ?_⟩))
  simp only [Function.comp, q n g, add_sub_cancel_left, u, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (z _), map_one, one_mul]

theorem exists_field_projection (x : Special) : ∃ l r : Fin 3 → D, (∀ k, r k ∈ x.pt.field) ∧ (∀ d, ∑ k, l k * d * r k ∈ x.pt.field) ∧ ∑ k, l k * r k ≠ 0 := by
  obtain ⟨θ, m, n, -⟩ := x.exists_inert
  refine ⟨![θ ^ 2 - divisionReducedTrace θ • θ + reducedSecondCoeffBase θ • 1, θ - divisionReducedTrace θ • 1, 1], fun k => θ ^ k.1, fun _ => pow_mem m _, fun d => (x.mem_field_iff m n).2 ?_, fun h => ?_⟩
  · have c := division_reduced_cayley_hamilton θ
    have c' := congrArg (· * d) c
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, Algebra.algebraMap_eq_smul_one] at c c'
    simp [commute_iff_eq, Fin.sum_univ_three, pow_succ, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, c, c']
    module
  · refine three_ne_zero (Alg.eq_zero_of_quadratic (x := Alg.equivD θ) (a := 3) (b := -2 * divisionReducedTrace θ) (c := reducedSecondCoeffBase θ)
      (fun r e => n ⟨r, Alg.equivD.injective (by simp [e])⟩) ?_).1
    have : (3 : E) • θ ^ 2 + (-2 * divisionReducedTrace θ) • θ + reducedSecondCoeffBase θ • 1 = 0 := by
      rw [← h]; simp [Fin.sum_univ_three, pow_succ, sub_mul]; module
    simpa using congrArg Alg.equivD this

theorem exists_mem_near_ideal (n : I ≠ ⊥) (s : ∀ w ∈ I, ∀ d ∈ x.pt.field, w * addr d ∈ I) (h : V ∈ 𝓝 0) :
    ∃ d ∈ x.pt.field, d ≠ 0 ∧ ‖(matL d).det‖ ≤ 1 ∧ ∃ w ∈ I, addr d - w ∈ V := by
  obtain ⟨d, w, m, f, t, t'⟩ := exists_tendsto_ideal n
  obtain ⟨l, r, a, b, z⟩ := exists_field_projection x
  have p i := t.eventually_mem ((show Continuous fun u => ∑ k, addr (l k * basisD i) * u * addr (r k) by fun_prop).tendsto' 0 0 (by simp) h)
  have q i := t'.eventually (((show Continuous fun u => ‖(∑ k, matL (l k * basisD i) * u * matL (r k)).det‖ by fun_prop).tendsto' 0 0
    (by simp)).eventually_le_const one_pos)
  obtain ⟨n, o, p⟩ := (f.and_eventually (eventually_all.2 fun i => (p i).and (q i))).exists
  obtain ⟨i, z⟩ : ∃ i, ∑ k, l k * (basisD i * d n) * r k ≠ 0 := by
    contrapose! z
    have : ∑ k, LinearMap.mulLeftRight E (l k, d n * r k) = 0 := basisD.ext fun i => by simpa [mul_assoc] using z i
    simpa [mul_assoc, o] using congr($this (d n)⁻¹)
  exact ⟨_, b _, z, by simpa [mul_assoc] using (p i).2, ∑ k, addr (l k * basisD i) * w n * addr (r k),
    sum_mem fun k _ => s _ (I.mul_mem_left _ (m n)) _ (a k), by simpa [mul_assoc, mul_sub, sub_mul] using (p i).1⟩

theorem exists_fixed_near_ideal (n : I ≠ ⊥) (s : ∀ w ∈ I, ∀ a : Gt, a • y = y → w * a.1.1 ∈ I) (h : V ∈ 𝓝 0) :
    ∃ ν : Gt, ν • y = y ∧ 1 ≤ modulus ν.1 ∧ ∃ w ∈ I, ν.1.1 - w ∈ V := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  obtain ⟨w, m, n⟩ := I.ne_bot_iff.1 n
  obtain ⟨d, f, z, l, w, m, v⟩ := exists_mem_near_ideal (x := x) (I := Submodule.comap (LinearMap.toSpanSingleton Addr Addr g.1⁻¹.1) I)
    ((Submodule.ne_bot_iff _).2 ⟨w * g.1.1, by simpa, by simpa⟩) (fun w m d f => by
      obtain rfl | z := eq_or_ne d 0
      · simp
      obtain ⟨a, k, e, -⟩ := exists_fixed_of_mem g f z
      simpa [e, mul_assoc] using s _ m a k)
    ((show Continuous fun u => g.1.1 * u * g.1⁻¹.1 by fun_prop).tendsto' 0 0 (by simp) h)
  obtain ⟨a, k, e, o⟩ := exists_fixed_of_mem g f z
  exact ⟨a, k, o ▸ (one_le_inv₀ (by simpa)).2 l, _, I.mul_mem_left g.1.1 m, by simpa [e, mul_sub, sub_mul, mul_assoc] using v⟩

theorem frequently_dil_sub_one {N : ℕ} (h : N ≠ 0) : ∃ᶠ k : ℕ in atTop, (dil ^ (-k : ℤ)).1.1 - 1 ∈ Addr.multiples N := by
  obtain ⟨n, z, m⟩ := exists_nsmul_mem_multiples one_ne_zero 1
  obtain ⟨F, -, c⟩ := exists_cosets_lattice (mul_ne_zero z h) 1
  obtain ⟨f, -, q⟩ := F.frequently_exists.1 (Frequently.of_forall (f := atTop) fun k : ℕ =>
    c _ (addrFinitePart_mem_lattice.2 ((mul_dil_mem_multiples (k := k)).2 m)))
  obtain ⟨i, a⟩ := q.exists
  refine frequently_atTop.2 fun k => ?_
  obtain ⟨j, l, b⟩ := frequently_atTop.1 q (i + k)
  refine ⟨j - i, by omega, (mul_dil_mem_multiples (k := j)).1 ((nsmul_mem_multiples_iff z).1 (addrFinitePart_mem_lattice.1 ?_))⟩
  rw [sub_mul, ← Units.val_mul, ← Subgroup.coe_mul, ← zpow_add, show -((j - i : ℕ) : ℤ) + j = i by omega]
  simpa only [smul_mul_assoc, one_mul, sub_sub_sub_cancel_right, smul_sub, map_sub] using sub_mem a b

theorem eventually_dil_mul_sub_one (h : b • y = y) :
    ∀ᶠ k : ℕ in atTop, ∃ a : Gt, a • y = y ∧ a.1.1 = (dil ^ (-k : ℤ)).1.1 * b.1.1 - 1 ∧ 2⁻¹ ≤ modulus a.1 := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  obtain ⟨d, m, e⟩ := exists_mem_of_fixed h
  have l : 1 < ‖embL beta.1‖ ^ 3 := by simpa [dilRatio, dil, modulus_unitAddr, Algebra.algebraMap_eq_smul_one (A := M3 ℚ_[ℓ])] using one_lt_dilRatio
  have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (embL beta.1)⁻¹)
    (by simpa using inv_lt_one_of_one_lt₀ ((one_lt_pow_iff_of_nonneg (norm_nonneg _) three_ne_zero).1 l))
  have t := ((show Continuous fun c : ℚ_[ℓ] => ‖(c • matL d - 1).det‖ by fun_prop).tendsto' 0 1 (by simp [Matrix.det_neg])).comp t
  filter_upwards [(t.inv₀ one_ne_zero).eventually_const_le (u := 2⁻¹) (by norm_num)] with k l
  have l : 2⁻¹ ≤ ‖(matL (beta.1 ^ (-k : ℤ) • d - 1)).det‖⁻¹ := by simpa [matL_smul] using l
  obtain ⟨a, f, v, o⟩ := exists_fixed_of_mem g (sub_mem (Subalgebra.smul_mem _ m (beta.1 ^ (-k : ℤ))) (one_mem _)) fun z => by
    rw [z] at l; norm_num at l
  refine ⟨a, f, ?_, o ▸ l⟩
  rw [v, e, Algebra.smul_def, map_sub, map_mul, ← val_dil_zpow, map_one, mul_sub, sub_mul, mul_one, Units.mul_inv]
  simp only [← mul_assoc, dil_mul_comm _ g.1.1]

end SteinbergRankThree.Separation
