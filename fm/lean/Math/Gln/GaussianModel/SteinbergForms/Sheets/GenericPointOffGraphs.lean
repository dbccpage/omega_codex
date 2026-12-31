import Gln.GaussianModel.SteinbergForms.Sheets.CircleGenericPoint
import Gln.GaussianModel.SteinbergForms.Local.RationalLines.RationalPeriodTubes
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.LogarithmExponential

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations Maass RankTwoForms Filter Topology SteinbergRankThree Polynomial
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦}

theorem Circles.exists_root {w : Cl} (u : ‖w‖ = 1) {n : ℕ} (p : 0 < n) : ∃ ζ ∈ nthRootsFinset n (1 : Cl), ‖(n : Cl)‖ * ‖w - ζ‖ ≤ ‖w ^ n - 1‖ := by
  obtain e | ne := eq_or_ne (w ^ n) 1
  · exact ⟨w, (mem_nthRootsFinset p _).2 e, by simp⟩
  have eq := (IsAlgClosed.splits (X ^ n - C 1 : Cl[X])).eval_derivative_div_eval_of_ne_zero (x := w) (by simpa [sub_eq_zero])
  obtain ⟨ζ, m, l⟩ := IsUltrametricDist.exists_norm_multiset_sum_le (nthRoots n (1 : Cl)) (f := fun z => 1 / (w - z))
  replace m := (mem_nthRoots p).1 (m fun z => by simpa [z] using (mem_nthRoots p).2 (one_pow n : (1 : Cl) ^ n = 1))
  refine ⟨ζ, (mem_nthRootsFinset p _).2 m, ?_⟩
  rw [nthRoots, ← eq, norm_div, norm_div, div_le_div_iff₀ (by simpa [sub_eq_zero]) (norm_sub_pos_iff.2 (show w ≠ ζ from fun e => ne (e ▸ m)))] at l
  simpa [derivative_X_pow, u] using l

theorem Circles.exists_off {y : ℕ → Roots Cl} {r : ℝ} (p : 0 < r) (small : ∀ n, ‖y n‖ ^ 2 ≤ (ℓ : ℝ)⁻¹) (far : Pairwise fun m n => r ≤ ‖y m - y n‖) :
    ∃ c > 0, ∀ᶠ n in cofinite, c ≤ ‖Roots.log (y n)‖ := by
  have lt := inv_lt_one_of_one_lt₀ Bop.one_lt
  have pos := inv_pos.2 (one_pos.trans Bop.one_lt)
  have nl : ‖(ℓ : Cl)‖ = (ℓ : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[ℓ] Cl), norm_algebraMap', Padic.norm_p]
  obtain ⟨k, deep⟩ := exists_pow_lt_of_lt_one p lt
  obtain ⟨j, near⟩ := (SteinbergForms.Leaf.Rigid.eventually_small (K := Cl) (max_lt ((Real.sqrt_lt' one_pos).2 (lt.trans_eq (one_pow 2).symm)) lt) (pow_pos pos (k + 1))).exists
  have (n : {n | ¬(ℓ : ℝ)⁻¹ ^ (k + 1) ≤ ‖Roots.log (y n)‖}) : ∃ ζ : nthRootsFinset (ℓ ^ (j + k)) (1 : Cl), ‖level k (y n) - ζ‖ ≤ (ℓ : ℝ)⁻¹ := by
    obtain ⟨ζ, m, l⟩ := exists_root (w := level k (y n)) (Roots.norm_apply ..) (NeZero.pos (ℓ ^ (j + k)))
    have s := (dist_triangle_max _ (Roots.log (y n)) 0).trans (max_le ((dist_eq_norm' ..).trans_le
      (near (y n) ((le_max_left ..).trans ((y n).max_norm.le.trans (max_le_max_right _ (Real.le_sqrt_of_sq_le (small n)))))).2) (by simpa using (not_le.1 n.2).le))
    rw [show level k (y n) ^ ℓ ^ (j + k) = y n (ℓ ^ j) by rw [level, ← Roots.apply_nat_mul]; simp [pow_add, NeZero.ne ℓ], Nat.cast_pow, norm_pow, nl] at l
    simp only [dist_zero_right, Roots.slope, norm_div, norm_pow, nl] at s
    exact ⟨⟨ζ, m⟩, le_of_mul_le_mul_left ((l.trans ((div_le_iff₀ (by positivity)).1 s)).trans_eq (by ring)) (by positivity)⟩
  choose ζ h using this
  refine ⟨_, pow_pos pos (k + 1), Finite.of_injective ζ fun a b e => Subtype.ext (by_contra fun ne => (far ne).not_gt (lt_of_le_of_lt ?_ deep))⟩
  have l := (dist_triangle_max _ (ζ b).1 _).trans (max_le ((dist_eq_norm ..).trans_le (e ▸ h a)) ((dist_eq_norm' ..).trans_le (h b)))
  refine ((le_max_left ..).trans (max_norm_level k _).ge).trans ((max_le (pow_le_pow_left₀ (norm_nonneg _) (l.trans_eq' ?_) _) le_rfl).trans
    (pow_le_pow_of_le_one pos.le lt.le (Nat.lt_pow_self (Fact.out : Nat.Prime ℓ).one_lt).le))
  simp [level, dist_eq_norm, div_sub_one]

theorem Fibre.exists_off (F : Fibre P) {r : ℝ} (p : 0 < r) (s : P.Spread F.pt r) :
    ∃ G : Fibre (.plain K P.free), Set.range G.pt ⊆ .range F.pt ∧ (Power.plain K P.free).Spread G.pt r ∧ Local.Off (.range G.pt) Roots.up := by
  have : Std.Symm fun a b => r ≤ ‖F.pt (0, a) - F.pt (0, b)‖ := ⟨fun _ _ => by rw [norm_sub_rev]; exact id⟩
  obtain ⟨u, -, far⟩ := exists_seq_of_forall_finset_exists' ⊤ (fun a b => r ≤ ‖F.pt (0, a) - F.pt (0, b)‖) fun t _ =>
    (t.eventually_all.2 fun a _ => s 0 (F.pt (0, a))).exists.imp fun _ h => ⟨trivial, fun a m => (h a m).trans_eq (norm_sub_rev ..)⟩
  obtain ⟨c, pos, off⟩ := Circles.exists_off p (fun n => F.small (0, u n)) far
  obtain ⟨n, off⟩ := eventually_atTop.1 (Nat.cofinite_eq_atTop ▸ off)
  let y (i : ℕ) := F.pt (0, u (n + i))
  have s : (Power.plain K P.free).Spread (fun i => y i.2) r := fun _ w => hyperfilter_le_cofinite (α := ℕ) <| Set.Subsingleton.finite fun i a j b =>
    by_contra fun ne => (far ((add_right_injective n).ne ne)).not_gt <| by
      rw [← dist_eq_norm]
      exact (dist_triangle_max _ w _).trans_lt (max_lt ((dist_eq_norm ..).trans_lt (not_le.1 a)) ((dist_eq_norm' ..).trans_lt (not_le.1 b)))
  exact ⟨⟨_, fun _ => F.small _, r, p, s⟩, Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩, s,
    ⟨_, (Real.sqrt_lt' one_pos).2 (by simpa using inv_lt_one_of_one_lt₀ Bop.one_lt), Set.forall_mem_range.2 fun _ => (Roots.norm_up _).trans_le (Real.le_sqrt_of_sq_le (F.small _))⟩,
    c, pos, Set.forall_mem_range.2 fun i => by simpa [Roots.log_up] using off _ (Nat.le_add_right n i.2)⟩

variable (K) in
theorem exists_onCircle_off (free : (𝒦 : Filter ℕ) ≤ atTop) (M : ℕ) : ∃ F : Fibre (.plain K free), F.OnCircle M ∧ Local.Off (.range F.pt) Roots.up :=
  let ⟨F, a, b⟩ := exists_onCircle K free M
  let ⟨G, le, s, off⟩ := F.exists_off (Real.rpow_pos_of_pos (one_pos.trans Bop.one_lt) _) b
  ⟨G, ⟨fun i => let ⟨j, e⟩ := le ⟨i, rfl⟩; e ▸ a j, s⟩, off⟩

end SteinbergForms.Sheets
