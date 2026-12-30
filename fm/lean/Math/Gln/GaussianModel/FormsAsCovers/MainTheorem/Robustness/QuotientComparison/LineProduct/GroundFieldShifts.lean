import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.ConstantShift

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Finset Transport.Toeplitz

variable {K α : Type} [OpField K] [Algebra ℚ K] [Fintype α] [DecidableEq α]

theorem exists_conj_units [Nonempty α] (κ ν : Matrix α α ℚ →+* K) : ∃ u : Kˣ, ∀ m, u * ν m * ↑u⁻¹ = κ m := by
  obtain ⟨o⟩ := ‹Nonempty α›
  obtain ⟨a, b, ab, ba, ea, af, fb, be⟩ := exists_equivalent (e := κ (.single o o 1)) (f := ν (.single o o 1)) (by simp [← map_mul]) (by simp [← map_mul])
    (mul_left_cancel₀ (by simp) ((norm_single κ o).trans (norm_single ν o).symm))
  let U (κ ν : Matrix α α ℚ →+* K) (a : K) := ∑ i, κ (.single i o 1) * a * ν (.single o i 1)
  have left (κ ν a i j) : κ (.single i j 1) * U κ ν a = κ (.single i o 1) * a * ν (.single o j 1) := by
    simp only [U, mul_sum, ← mul_assoc, ← map_mul]; rw [Fintype.sum_eq_single j fun k n => by simp [n.symm]]; simp
  have right (κ ν a i j) : U κ ν a * ν (.single i j 1) = κ (.single i o 1) * a * ν (.single o j 1) := by
    simp only [U, sum_mul, mul_assoc, ← map_mul]; rw [Fintype.sum_eq_single i fun k n => by simp [n]]; simp
  have inv {κ ν : Matrix α α ℚ →+* K} {a b} (e : a * ν (.single o o 1) * b = κ (.single o o 1)) : U κ ν a * U ν κ b = 1 := by
    rw [← κ.map_one, ← Matrix.sum_single_one, map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, left, ← mul_assoc, mul_assoc _ a, ← mul_assoc a, e]; simp [← map_mul]
  refine ⟨⟨U κ ν a, U ν κ b, inv (by rwa [af]), inv (by rwa [be])⟩, fun m => (Units.mul_inv_eq_iff_eq_mul _).2 ?_⟩
  induction m using Matrix.induction_on with
  | h_add _ _ h k => simp only [map_add, mul_add, add_mul, h, k]
  | h_std_basis i j x =>
    rw [show Matrix.single i j x = x • .single i j 1 by simp, map_rat_smul, map_rat_smul, mul_smul_comm, smul_mul_assoc]
    exact congrArg _ ((right ..).trans (left ..).symm)

def comb (a : ℕ+) (c : ℤ := 0) : Finset ℚ := (Ico (c * a) (a * a - c * a)).map ⟨fun i : ℤ => i / a, fun _ _ e => by simpa using e⟩

theorem mem_comb {a c x} : x ∈ comb a c ↔ ∃ i : ℤ, (c * a ≤ i ∧ i < a * a - c * a) ∧ (i / a : ℚ) = x := by simp [comb]

theorem card_comb (a) : #(comb a) = a * a := by rw [comb, card_map, Int.card_Ico, zero_mul, sub_zero, sub_zero]; rfl

instance (a) : Nonempty (comb a) := ⟨0, mem_comb.2 ⟨0, by simp⟩⟩

theorem exists_folner (A : Finset ℚ) {ε : ℝ} (p : 0 < ε) (a : ℕ+) : ∃ k, IsFolner A (comb (a * k)) ε := by
  obtain ⟨c, le⟩ := (A.eventually_all.2 fun q _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop |q|).exists
  obtain ⟨n, big⟩ := exists_nat_ge (2 * c / ε)
  refine ⟨n.succPNat * ∏ q ∈ A, ⟨q.den, q.pos⟩, ?_⟩
  generalize e : a * _ = b
  have large : 2 * c ≤ b * ε := (div_le_iff₀ p).1 (big.trans (Nat.cast_le.2 (n.le_succ.trans (PNat.le_of_dvd (m := n.succPNat) (e ▸ (dvd_mul_right ..).mul_left a)))))
  have step {s t : ℤ} (k : t + c = s) : ∀ q ∈ A, ∀ x ∈ comb b s, q + x ∈ comb b t := fun q m x o => by
    obtain ⟨i, ⟨u, v⟩, rfl⟩ := mem_comb.1 o
    obtain ⟨r, eq⟩ : q.den ∣ b := PNat.dvd_iff.1 (e ▸ ((dvd_prod_of_mem (fun q : ℚ => (⟨q.den, q.pos⟩ : ℕ+)) m).mul_left _).mul_left a)
    have j : (q.num * r : ℚ) = q * b := by rw [eq, Nat.cast_mul, ← mul_assoc, q.mul_den_eq_num]
    have := abs_le.1 (show |q.num * r| ≤ c * b by qify; grw [j, abs_mul, le q m, Nat.abs_cast])
    subst k
    exact mem_comb.2 ⟨q.num * r + i, by constructor <;> linarith, by push_cast; rw [j]; field_simp⟩
  have sub {s t : ℤ} (l : t ≤ s) : comb b s ⊆ comb b t := map_subset_map.2 (by gcongr)
  have card (s : ℤ) : (#(comb b s) : ℝ) = max (b * b - s * b - s * b : ℝ) 0 := by rw [comb, card_map, Int.card_Ico]; exact_mod_cast Int.ofNat_toNat _
  have pos : (0 : ℝ) < b := by positivity
  refine ⟨comb b c, comb b (-c), sub (by simp), sub (by simp), step (by simp), step (by simp), ?_, ?_⟩ <;> rw [card_comb, card] <;> push_cast
  exacts [le_max_of_le_left (by nlinarith), max_le (by nlinarith) (by positivity)]

theorem exists_tiling (a k : ℕ+) : ∃ (e : comb a × Fin k × Fin k ≃ comb (a * k)) (δ : _ → ℚ), ∀ x, (e x).1 = x.1 + δ x.2 := by
  refine ⟨.ofBijective (fun x => ⟨x.1 + (x.2.1 / (a * k) + x.2.2 * a), ?_⟩) ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun ⟨x, m⟩ => ?_, by simp [card_comb]; ring⟩),
    fun x => x.1 / (a * k) + x.2 * a, fun _ => rfl⟩
  · obtain ⟨⟨_, m⟩, r, s⟩ := x
    obtain ⟨i, ⟨u, v⟩, rfl⟩ := mem_comb.1 m
    rw [zero_mul] at u v
    have x : (r + 1 : ℤ) ≤ k := mod_cast r.2; have y : (s + 1 : ℤ) ≤ k := mod_cast s.2
    refine mem_comb.2 ⟨r + k * (i + a * a * s), ⟨by rw [zero_mul]; exact add_nonneg (Int.natCast_nonneg _) (mul_nonneg (Int.natCast_nonneg _) (add_nonneg u (Int.natCast_nonneg (a * a * s : ℕ)))), ?_⟩,
      by push_cast; field_simp; ring⟩
    rw [← Int.add_one_le_iff] at v ⊢; push_cast; linear_combination x + (k : ℤ) * v + (k * a * a : ℤ) * y
  obtain ⟨j, ⟨u, v⟩, rfl⟩ := mem_comb.1 m
  lift j to ℕ using by simpa using u
  refine ⟨⟨⟨_, mem_comb.2 ⟨(j / k % (a * a) : ℕ), ⟨by rw [zero_mul]; positivity, by rw [zero_mul, sub_zero]; exact_mod_cast Nat.mod_lt _ (a * a).pos⟩, rfl⟩⟩, ⟨j % k, j.mod_lt k.pos⟩,
    j / k / (a * a), Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by zify; push_cast at v; linarith))⟩, Subtype.ext ?_⟩
  have x := j.div_add_mod k; have y := (j / k).div_add_mod (a * a)
  simp only [Int.cast_natCast]
  generalize j % k = r, j / k % (a * a) = i, j / k / (a * a) = s at x y
  rw [← x, ← y]; push_cast; field_simp; ring

theorem exists_next {a} (κ : Matrix (comb a) (comb a) ℚ →+* K) (k) : ∃ ν : Matrix (comb (a * k)) (comb (a * k)) ℚ →+* K,
    ∀ ⦃A ε⦄, IsFolner A (comb a) ε → ∀ q ∈ A, ‖κ (slide _ q) - ν (slide _ q)‖ ≤ ε := by
  obtain ⟨e, δ, add⟩ := exists_tiling a k
  obtain ⟨ν, old⟩ : ∃ ν : Matrix (comb a × Fin k × Fin k) _ ℚ →+* K, ∀ m, ν (.blockDiagonal fun _ => m) = κ m := by
    obtain ⟨ν⟩ := nonempty_units K (comb a × Fin k × Fin k)
    obtain ⟨u, h⟩ := exists_conj_units κ (ν.comp ((Matrix.blockDiagonalRingHom ..).comp (Pi.constRingHom ..)))
    exact ⟨(MulSemiringAction.toRingHom _ K (ConjAct.toConjAct u)).comp ν, h⟩
  refine ⟨ν.comp (Matrix.reindexAlgEquiv ℚ ℚ e.symm), fun A ε ⟨T, _, sub, _, h, _, big, _⟩ q m => ?_⟩
  rw [← old, RingHom.comp_apply, ← map_sub]
  refine le_of_mul_le_mul_left ((norm_le ν (s := ({t | t.1 ∈ T} : Finset (comb a))ᶜ ×ˢ univ) fun x y n => ?_).trans ?_) (by positivity)
  · have : q + (e y).1 = e x ↔ (⟨q + y.1, h q m _ (by simpa using n)⟩, y.2) = x := by rw [← e.injective.eq_iff, Subtype.ext_iff, add y, add (⟨_, _⟩, y.2), add_assoc]
    simp [Matrix.blockDiagonal_apply, slide, this, Prod.ext_iff, Subtype.ext_iff]; grind
  rw [card_product, card_compl, card_attach_le sub, Fintype.card_prod, Fintype.card_coe, card_univ, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (card_le_card sub), mul_right_comm]
  gcongr; linarith

variable (K) in
theorem exists_shifts : ∃ (S : Transport.Shifts K ℚ) (op : ℚ → K), ∀ q, Tendsto (fun j => S.κ j (slide _ q)) late (𝓝 (op q)) := by
  obtain ⟨A, top⟩ := exists_seq_tendsto (atTop : Filter (Finset ℚ))
  choose k folner using fun n => exists_folner (A n) (pow_pos one_half_pos n)
  choose ν near using @exists_next K _ _
  let s (n : ℕ) : Σ a, Matrix (comb a) (comb a) ℚ →+* K := n.rec ⟨1, (nonempty_units K _).some⟩ fun n s => ⟨_, ν s.2 (k n s.1)⟩
  have this q : CauchySeq fun n => (s (n + 1)).2 (slide _ q) := cauchySeq_of_summable_dist <| summable_geometric_two.of_norm_bounded_eventually_nat <|
    (top.eventually_ge_atTop {q}).mono fun n m => by rw [dist_eq_norm, norm_norm]; exact near _ _ (folner n _) q (m (mem_singleton_self q))
  choose op lim using fun q => cauchySeq_tendsto_of_complete (this q)
  refine ⟨⟨_, fun n => nonempty_coe_sort.1 inferInstance, fun n => (s (n + 1)).2, fun B ε p => Nat.hyperfilter_le_atTop ?_⟩, op, (lim · |>.mono_left Nat.hyperfilter_le_atTop)⟩
  filter_upwards [top.eventually_ge_atTop B, summable_geometric_two.tendsto_atTop_zero.eventually_le_const p] with j sub l
  obtain ⟨T, S, a, b, c, d, e, f⟩ := folner j (s j).1
  exact ⟨T, S, a, b, fun _ m => c _ (sub m), fun _ m => d _ (sub m), by grw [← e, l], by grw [f, l]⟩

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}

variable (Y) in
theorem exists_exists_shift_rep : ∃ T : ShiftRepresentation Y.power, ∀ q, T.op q ∈ Set.range Y.power.change.j := by
  obtain ⟨S, op, lim⟩ := exists_shifts X.k
  obtain ⟨T, e⟩ := exists_of_shifts Y ⟨S.Φ, S.nonempty, (Y.change.j.toRingHom.comp <| S.κ ·), S.folner⟩
  refine ⟨T, fun q => ⟨op q, e ▸ .symm ((UltraPower.mk_eq_mk late).2 ?_)⟩⟩
  exact (tendsto_iff_norm_sub_tendsto_zero.1 (lim q)).congr fun _ => (norm_map Y.change.j _).symm.trans (congrArg norm (map_sub Y.change.j ..))

theorem ShiftRepresentation.exists_ground (T : ShiftRepresentation Y) (h : ∀ q, T.op q ∈ Set.range Y.change.j) : ∃ ψ : X.line.F →+* X.F, (∀ f, Y.change.hom (ψ f) = T.ψ (Y.line.change.hom f)) ∧ Isometry ψ ∧
    (∀ s, ψ (X.toLine.change.hom s) = ev s) ∧ ∀ q, ∃ c, ψ ((Line.rational X.k X.F ℚ).x q) = od (emb X.k X.F c) := by
  let R := Line.rational X.k X.F ℚ
  let φ : R.G →+* Y.F := T.ψ.comp Y.line.change.hom.toRingHom
  have iso := AddMonoidHomClass.isometry_of_norm _ (norm_map Y.change.hom)
  have norm f : ‖φ f‖ = ‖f‖ := (T.norm _).trans (norm_map Y.line.change.hom f)
  have old s : φ (emb X.F _ s) = Y.change.hom (ev s) := (congrArg T.ψ (R.lift_hom_emb _ Y.change s)).trans ((T.old _).trans (map_ev ..).symm)
  have new q : ∃ c, φ (R.x q) = Y.change.hom (od (emb X.k X.F c)) := (h q).imp fun c e => (congrArg T.ψ (R.lift_x _ Y.change q)).trans (by rw [T.new, map_oddEmbedding, Y.change.const, e])
  have poly {f} (m : f ∈ R.polys) : φ f ∈ Y.change.hom.toRingHom.range := by
    induction m using Submodule.span_induction with
    | mem _ h => obtain ⟨q, -, rfl⟩ := h; exact ⟨_, (new q).choose_spec.symm⟩
    | zero => exact φ.map_zero ▸ zero_mem _
    | add _ _ _ _ h k => exact φ.map_add .. ▸ add_mem h k
    | smul c a _ h => exact Set.mem_of_eq_of_mem (φ.map_mul a _) (mul_mem h ⟨_, (old c.unop).symm⟩)
  have all f : φ f ∈ Set.range Y.change.hom := iso.isClosedEmbedding.isClosed_range.closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
    obtain ⟨q, m, u, b, n, l⟩ := R.isFraction f _ (half_pos p)
    obtain ⟨⟨q', x : Y.change.hom q' = _⟩, b', y : Y.change.hom b' = _⟩ := And.intro (poly m) (poly n)
    obtain ⟨q', rfl⟩ : IsUnit q' := isUnit_iff_rank.2 (by rw [← norm_map Y.change.hom, x, norm, isUnit_iff_rank.1 u])
    refine ⟨_, ⟨b' * ↑q'⁻¹, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← rank_mul_unit (q'.isUnit.map Y.change.hom), sub_mul, ← map_mul, q'.inv_mul_cancel_right, x, y, ← map_mul, ← map_sub, norm]; linarith
  choose ψ e using all
  exact ⟨.mk' ⟨⟨ψ, iso.injective (by simp [e])⟩, fun _ _ => iso.injective (by simp [e])⟩ fun _ _ => iso.injective (by simp [e]), e,
    AddMonoidHomClass.isometry_of_norm _ fun f => (norm_map Y.change.hom (ψ f)).symm.trans (e f ▸ norm f), fun s => iso.injective ((e _).trans (old s)),
    fun q => (new q).imp fun _ k => iso.injective ((e _).trans k)⟩

end FormsAsCovers.Summit.Robustness.Link
