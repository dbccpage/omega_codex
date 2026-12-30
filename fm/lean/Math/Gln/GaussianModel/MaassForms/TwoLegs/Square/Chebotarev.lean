import Gln.GaussianModel.MaassForms.TwoLegs.Square.Interpolation

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology

theorem exists_finset_forall_le_imp_mem {T α : Type*} [TopologicalSpace T] {C O : Set T} (k : IsCompact C) (o : IsOpen O) (f : α → T → ℝ) (c : ∀ a, Continuous (f a))
    (h : ∀ t ∈ C, (∀ a, f a t ≤ 0) → t ∈ O) : ∃ I : Finset α, ∃ ε > 0, ∀ t ∈ C, (∀ a ∈ I, f a t ≤ ε) → t ∈ O := by
  classical
  obtain ⟨I, e⟩ := (k.diff o).elim_finite_subcover (fun a : α × Set.Ioi (0 : ℝ) => {t | a.2 < f a.1 t}) (fun a => isOpen_lt continuous_const (c _)) fun t m => by
    obtain ⟨a, p⟩ := not_forall.1 (mt (h t m.1) m.2)
    exact Set.mem_iUnion.2 ⟨(a, ⟨_, half_pos (not_le.1 p)⟩), half_lt_self (not_le.1 p)⟩
  obtain ⟨ε, p, l⟩ := (I.eventually_all.2 fun a _ => eventually_le_nhds (Set.mem_Ioi.1 a.2.2)).exists_gt
  refine ⟨I.image Prod.fst, ε, p, fun t m s => by_contra fun n => ?_⟩
  obtain ⟨a, i, lt⟩ := Set.mem_iUnion₂.1 (e ⟨m, n⟩)
  exact ((s _ (Finset.mem_image_of_mem _ i)).trans (l a i)).not_gt lt

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {r : ℝ}

def periodGroup (v : L.Place) : Subgroup Z where
  carrier := N.act.periods v
  one_mem' _ _ _ m := by rw [N.act.one_apply m]
  mul_mem' a b _ _ _ m := (N.act.val_mul b m _).trans (a _ _ m)
  inv_mem' {u} a _ _ _ m := by rw [← N.act.val_mul a m u⁻¹, inv_mul_cancel, N.act.one_apply m]

variable [HasCopies L]

theorem small_inertia (p : 0 < r) : ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, ∀ w ∈ N.act.periods x.2, Z.pos u = Z.pos w → dist u w < r := by
  obtain ⟨I, ε, e, h⟩ := exists_finset_forall_le_imp_mem Z.isCompact_ker (Metric.isOpen_ball (x := 1) (ε := r))
    (fun (a : Σ' (ι : Type) (_ : Finite ι), {X : L.Sub ι // N.field X}) g => haveI := a.2.1; dist a.2.2.1 (N.act g a.2.2.1))
    (fun ⟨ι, _, X⟩ => continuous_const.dist (N.act.continuous X.2))
    fun g z k => by rw [N.faithful g z fun ι i X m => (dist_le_zero.1 (k ⟨ι, i, X, m⟩)).symm]; exact Metric.mem_ball_self p
  filter_upwards [I.eventually_all.2 fun a _ => haveI := a.2.1; N.dist_period a.2.2.2 e] with x k u a w b eq
  rw [← dist_mul_right _ _ w⁻¹, mul_inv_cancel]
  exact h _ (by simp [eq]) fun X m => by have := X.2.1; simpa [N.act.one_apply X.2.2.2] using (k X m _ ((periodGroup N x.2).mul_mem a ((periodGroup N x.2).inv_mem b)) 1 (by simp [eq])).le

theorem exists_lie_near (p : 0 < r) : ∃ (Y : Flow) (f : Z.Hom Y) (M : Cover Θ Y), Y.Lie ∧ ∃ δ > 0,
    (∀ z u w, IsConj (f z) w → dist (f u) w ≤ 2 * δ → ∃ y, IsConj z y ∧ dist u y < r) ∧
    ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, ∀ w ∈ M.act.periods x.2, Z.pos u = Y.pos w → dist (f u) w < δ := by
  obtain ⟨Y, f, lie, ker⟩ := exists_lie_hom (Metric.ball_mem_nhds (1 : Z) p)
  obtain ⟨M, mem, act⟩ := N.exists_quotient f
  obtain ⟨_, ε, e, h⟩ := exists_finset_forall_le_imp_mem (Z.isCompact_preimage_pos (isCompact_closedBall 0 1)) (Metric.isOpen_ball (x := 1) (ε := r))
    (fun (_ : Unit) g => dist (f g) 1) (fun _ => by fun_prop) fun g _ k => ker g (dist_le_zero.1 (k ()))
  refine ⟨Y, f, M, lie, min ε 1 / 2, by positivity, fun z u w c d => ?_, (small_inertia M (r := min ε 1 / 2) (by positivity)).mono fun x k u a w b eq =>
    k _ (fun ι _ X m => by rw [act u m, a ι X (mem.1 m).1]) w b (by simpa using eq)⟩
  obtain ⟨g, rfl⟩ := f.surjective.exists.1 (isConj_iff.1 c)
  refine ⟨g * z * g⁻¹, isConj_iff.2 ⟨g, rfl⟩, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul] at d
  generalize g * z * g⁻¹ = y at *
  rw [← dist_mul_right _ _ (f y⁻¹), ← map_mul, ← map_mul, mul_inv_cancel, map_one, mul_div_cancel₀ _ two_ne_zero, le_min_iff] at d
  rw [← dist_mul_right _ _ y⁻¹, mul_inv_cancel]
  exact h _ (by simpa using (Y.abs_pos_sub_le ..).trans d.2) fun _ _ => d.1

theorem exists_frobenius (p : 0 < r) : ∃ Fr : ℕ → Z, ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 →
    ∃ w, IsConj (Fr x.1) w ∧ dist u w < r := by
  obtain ⟨Y, f, M, lie, δ, d, lift, near⟩ := exists_lie_near N p
  obtain ⟨_, Fr, pos, h, -⟩ := HasFrobenius.out M lie
  choose s e using f.surjective
  refine ⟨s ∘ Fr, ?_⟩
  filter_upwards [near, h] with x near ⟨w, b, c⟩ u a eq
  refine lift _ u w (by simpa only [Function.comp_apply, e] using c) ((near u a w b ?_).le.trans (by linarith))
  obtain ⟨g, rfl⟩ := isConj_iff.1 c
  simp [eq, pos]

theorem dense_periods {Q : Z → Prop} (h : ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → Q u) (z : Z) (p : 0 < r) :
    ∀ᶠ t in atTop, ∃ u w, Q u ∧ IsConj z w ∧ dist (u * Z.real (-t)) w < r := by
  obtain ⟨Y, f, M, lie, δ, d, lift, near⟩ := exists_lie_near N p
  refine (M.dense_periods lie (Q := fun w => ∃ u, Q u ∧ dist (f u) w < δ) (most_le_likely ?_) (f z) d).mono fun t ⟨v, w, ⟨u, q, a⟩, c, b⟩ => ?_
  · filter_upwards [h, near, N.exists_period] with x h near ⟨u, a, e⟩ w b e' using ⟨u, h u a e, near u a w b (e.trans e'.symm)⟩
  · refine ⟨u, (lift z _ w c ?_).imp fun _ k => ⟨q, k⟩⟩
    rw [map_mul, f.map_real]
    linarith [dist_triangle (f u * Y.real (-t)) (v * Y.real (-t)) w, dist_mul_right (f u) v (Y.real (-t))]

theorem real_mem {G : Subgroup Z} (two : G.index ∣ 2) (t : ℝ) : Z.real t ∈ G := by
  obtain e | e := (Nat.dvd_prime Nat.prime_two).1 two
  · simp [Subgroup.index_eq_one.1 e]
  · simpa [← Z.real_add] using G.mul_self_mem_of_index_two e (Z.real (t / 2))

theorem le_of_periods {G J : Subgroup Z} (two : G.index = 2) (cG : IsClosed (G : Set Z)) (cJ : IsClosed (J : Set Z)) {y : Z} (my : y ∈ J) (py : Z.pos y = 1)
    (normal : ∀ g ∈ G, ∀ z ∈ J, g * z * g⁻¹ ∈ J)
    (h : ∀ r > 0, ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → u ∈ G → ∃ z ∈ J, dist u z < r) : G ≤ J := by
  obtain ⟨γ, -, coset⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.1 two
  have nG := G.normal_of_index_eq_two two
  have : G.FiniteIndex := ⟨by omega⟩
  obtain ⟨ρ, pρ, ball⟩ := Metric.isOpen_iff.1 (G.isOpen_of_isClosed_of_finiteIndex cG) 1 G.one_mem
  have key z (m : z ∈ G) : z ∈ J ∨ γ * z * γ⁻¹ ∈ J := by
    refine (cJ.union (cJ.preimage (f := fun z => γ * z * γ⁻¹) (by fun_prop))).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
    have p : 0 < min ρ (ε / 3) := by positivity
    obtain ⟨n, a, u, w, q, c, b⟩ := (((recurrent y).frequently (Metric.ball_mem_nhds 1 p)).and_eventually
      (tendsto_natCast_atTop_atTop.eventually (dense_periods N (h _ p) z p))).exists
    obtain ⟨g, rfl⟩ := isConj_iff.1 c
    have mu : u * Z.real (-n) * (g * z * g⁻¹)⁻¹ ∈ G :=
      ball (by rw [Metric.mem_ball, ← dist_mul_right _ _ (g * z * g⁻¹), inv_mul_cancel_right, one_mul]; exact b.trans_le (min_le_left ..))
    obtain ⟨j, mj, d⟩ := q (by rwa [mul_mem_cancel_right (inv_mem (nG.conj_mem z m g)), mul_mem_cancel_right (real_mem two.dvd _)] at mu)
    have k := mul_mem mj (inv_mem (pow_mem my n))
    refine ⟨g⁻¹ * (j * (y ^ n)⁻¹) * g⁻¹⁻¹, (coset g⁻¹).symm.imp (normal _ · _ k) fun i => by simpa [mul_assoc] using normal _ i _ k, ?_⟩
    have e₁ : dist z (g⁻¹ * (j * (y ^ n)⁻¹) * g⁻¹⁻¹) = dist (g * z * g⁻¹) (j * (y ^ n)⁻¹) := by
      rw [← dist_mul_left g, ← dist_mul_right _ _ g⁻¹]; congr 1; group
    have e₂ : dist (Z.real (-n)) (y ^ n)⁻¹ < min ρ (ε / 3) := by
      rw [← dist_mul_right _ _ (y ^ n), inv_mul_cancel]; simpa only [Z.phase_apply, Z.pos_pow, py, mul_one] using a
    linarith [dist_triangle_left (g * z * g⁻¹) (j * (y ^ n)⁻¹) (u * Z.real (-n)), Z.dist_mul_mul_le u (Z.real (-n)) j (y ^ n)⁻¹, min_le_right ρ (ε / 3)]
  refine fun z m => (key z m).elim id fun a => (key _ (mul_mem m (nG.conj_mem z m γ))).elim (mul_mem_cancel_right a).1 fun b => ?_
  convert normal _ (inv_mem (G.mul_self_mem_of_index_two two γ)) _ (mul_mem (inv_mem a) b) using 1
  group

end Maass.Legs.Square
