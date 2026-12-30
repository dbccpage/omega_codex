import Gln.GaussianModel.AllRanks.Variety.FreePolytopes

noncomputable section
namespace FormsAsCovers.Tests.Sec
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal
variable {K E ι β : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d) {N : Val E → ℝ} {s q : X.Lim} {c : UltraPower K late}

def reach (N : Val E → ℝ) (s : X.Lim) : ℝ≥0∞ := Rk ((X.Γ N).map (X.act s)) ⊥

theorem map_mul_act (V : Submodule (Values K)ᵐᵒᵖ X.Amb) (s q) : V.map (X.act (s * q)) = (V.map (X.act q)).map (X.act s) := by
  rw [← Submodule.map_comp]; exact congrArg V.map (LinearMap.ext (mul_smul s q))

@[simp] theorem map_one_act (V : Submodule (Values K)ᵐᵒᵖ X.Amb) : V.map (X.act 1) = V := by ext; simp

variable {X}

theorem map_le_Γ {D} (h : s ∈ X.𝒜 D) (N) : (X.Γ N).map (X.act s) ≤ X.Γ (D + N) := Submodule.map_le_iff_le_comap.2 (h N)

theorem map_const_le (s c) : (X.Γ N).map (X.act (s * emb (UltraPower K late) _ c)) ≤ (X.Γ N).map (X.act s) := by
  rw [map_mul_act]; exact Submodule.map_mono (by simpa using map_le_Γ (X.const_mem c) N)

theorem exists_left_mul {x y : K} (l : ‖x‖ ≤ ‖y * x‖) : ∃ a, a * (y * x) = x := by
  obtain ⟨w, h⟩ := OpField.regular (y * x)
  have k t : y * (x * (w * (y * (x * t)))) = y * (x * t) := by simpa only [mul_assoc] using congrArg (· * t) h
  have := rank_one_sub_mul (e := x * (w * (y * x) * w * y)) (by simp only [mul_assoc, k]) rfl
  have b := (rank_mul_le_left (y * (x * (w * (y * x) * w * y))) x).trans (rank_mul_le_right ..)
  rw [show y * (x * (w * (y * x) * w * y)) * x = y * x by simpa only [mul_assoc, k] using h] at b
  replace := norm_le_zero_iff.1 (this.trans_le (by linarith))
  rw [one_sub_mul, sub_eq_zero] at this
  exact ⟨x * (w * (y * x) * w), by simpa only [mul_assoc] using this.symm⟩

theorem reach_const_le (l : ‖c‖ ≤ ‖q‖) : reach X N (emb _ _ c) ≤ reach X N q := by
  obtain ⟨γ, e⟩ := exists_rank_mul_const (UltraPower K late) q (emb _ _ c)
  obtain ⟨a, e⟩ := exists_left_mul (x := emb _ X.Lim c) (y := q * emb _ _ γ) (by simpa [e])
  rw [← e, reach, map_mul_act, Rk.map_bot, mul_assoc, ← map_mul]
  exact Rk.mono (map_const_le ..) bot_le

variable (X N) in
theorem exists_half (j : ℕ) : ∃ c : UltraPower K late, c * c = c ∧ ‖c‖ = (2 ^ j)⁻¹ ∧ 2 ^ j * reach X N (emb _ _ c) = Rk (X.Γ N) ⊥ := by
  induction j with
  | zero => exact ⟨1, by simp [reach]⟩
  | succ j ih =>
    obtain ⟨f, i, n, e⟩ := ih
    obtain ⟨x, -, r⟩ := exists_idempotent (R := UltraPower K late) (r := ‖f‖ / 2) (by positivity) (by linarith [rank_le_one f])
    obtain ⟨c, cc, fc, cf, k⟩ := exists_part_rank (x := x) i (by linarith [norm_nonneg f])
    have o : ‖f - c‖ = ‖c‖ := by
      have := rank_one_sub_mul cc fc
      rw [one_sub_mul, cf] at this; linarith
    refine ⟨c, cc, by rw [k, r, n]; ring, ?_⟩
    rw [← e, pow_succ, mul_assoc, two_mul]
    nth_rw 1 [(reach_const_le (X := X) (q := emb _ _ (f - c)) (by rw [norm_map, o])).antisymm (reach_const_le (by rw [norm_map, o]))]
    rw [reach, reach, ← Rk.sup_add_inf bot_le, Rk.eq_zero (X := _ ⊓ _), add_zero, reach]
    · refine congrArg (2 ^ j * Rk · ⊥) (le_antisymm (sup_le ?_ ?_) ?_)
      · simpa only [← map_mul, mul_sub, i, fc] using map_const_le (X := X) (emb _ _ f) (f - c)
      · simpa only [← map_mul, fc] using map_const_le (X := X) (emb _ _ f) c
      · rintro _ ⟨v, m, rfl⟩; exact Submodule.mem_sup.2 ⟨_, ⟨v, m, rfl⟩, _, ⟨v, m, rfl⟩, by simp [sub_smul]⟩
    · rintro _ ⟨⟨v, -, e⟩, w, -, rfl⟩
      simpa [smul_smul, ← map_mul, mul_sub, cf, cc] using congrArg (emb _ X.Lim c • ·) e.symm

variable [Fintype ι] [Finite β]

theorem exists_greatest (g : β → ι → X.Lim) (D : ι → Val E → ℝ) (o : ι) : ∃ (b : ι → X.Lim) (q : X.Lim), (∀ j, b j ∈ X.𝒜 (D j)) ∧ (∀ k, ∑ j, g k j * b j = 0) ∧
    ‖q‖ = 1 - ‖b o‖ ∧ ∀ ξ : ι → X.Amb, (∀ j, ξ j ∈ X.Γ (D j)) → (∀ k, ∑ j, g k j • ξ j = 0) → q • ξ o = 0 := by
  classical
  let Z : Submodule (UltraPower K late)ᵐᵒᵖ X.Lim := {
    carrier := {x | ∃ b : ι → X.Lim, (∀ j, b j ∈ X.𝒜 (D j)) ∧ (∀ k, ∑ j, g k j * b j = 0) ∧ b o = x}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := fun ⟨b, m, e, k⟩ ⟨c, n, f, l⟩ => ⟨b + c, fun j => add_mem (m j) (n j), by simp [mul_add, Finset.sum_add_distrib, e, f, k, l]⟩
    smul_mem' := fun c _ ⟨b, m, e, k⟩ => ⟨(b · * emb _ _ c.unop), fun j => by simpa using X.mul_mem (m j) (X.const_mem c.unop),
      by simp [← mul_assoc, ← Finset.sum_mul, e, k]⟩ }
  obtain ⟨ρ, sup⟩ := Real.exists_isLUB (s := norm '' (Z : Set X.Lim)) ⟨_, 0, Z.zero_mem, rfl⟩ ⟨1, Set.forall_mem_image.2 fun x _ => rank_le_one x⟩
  choose g' hg using fun k j => UltraPower.mk_surjective late (g k j)
  have iff (b : ι → ℕ → X.F) k : ∑ j, g k j * .mk late (b j) = 0 ↔ ∀ ε > 0, ∀ᶠ n in late, ‖∑ j, g' k j n * b j n‖ ≤ ε := by
    simp [← hg, Pads.sum_mk, UltraPower.mk_eq_zero, Metric.nhds_basis_closedBall.tendsto_right_iff]
  obtain ⟨b, m, e⟩ := Pads.exists_limit (X := X.toPads) (D := D) (P := fun ε n b => (∀ k, ‖∑ j, g' k j n * b j‖ ≤ ε) ∧ ρ - ε ≤ ‖b o‖)
    (fun l h => ⟨fun k => (h.1 k).trans l, by linarith [h.2]⟩) fun U u ε p => by
    obtain ⟨_, ⟨_, ⟨b, m, e, rfl⟩, rfl⟩, l, -⟩ := sup.exists_between (sub_lt_self ρ p)
    obtain ⟨b, rfl⟩ := (UltraPower.mk_surjective late).comp_left b
    filter_upwards [eventually_all.2 fun j => X.mk_mem_iff.1 (m j) (u j), eventually_all.2 fun k => (iff b k).1 (e k) ε p,
      (UltraPower.tendsto_rank late (b o)).eventually_const_le l] with n x y z using ⟨(b · n), x, y, z⟩
  have eq k := (iff b k).2 fun ε p => (e ε p).mono fun _ h => h.1 k
  have top : ρ ≤ ‖UltraPower.mk late (b o)‖ := le_of_forall_sub_le fun ε p => ge_of_tendsto (UltraPower.tendsto_rank _ _) ((e ε p).mono fun _ h => h.2)
  set y := UltraPower.mk late (b o)
  obtain ⟨w, reg⟩ := OpField.regular y
  have idem : y * w * (y * w) = y * w := by rw [← mul_assoc, reg]
  refine ⟨_, 1 - y * w, m, eq, by rw [rank_one_sub idem, rank_mul_quasi reg], fun ξ mξ eξ => by_contra fun n => ?_⟩
  obtain ⟨z, k⟩ := Ambient.mk_surjective K _ _ ((1 - y * w) • ξ o)
  obtain ⟨r, q, big⟩ : ∃ r > 0, ∀ᶠ q in iteratedPairUltrafilter, r ≤ Variety.size K (X.κ q.2) (z q) := by
    simpa [← k, Ambient.mk_eq_zero, Metric.tendsto_nhds, abs_of_nonneg, Variety.size_nonneg, Ultrafilter.frequently_iff_eventually] using n
  obtain ⟨c, mc, ec, l⟩ := X.axioms.exists_sections (α := Unit) (p := fun j => if j = o then 1 - y * w else 0) (r := r) (fun _ => mξ) (fun _ => eξ) fun w i ε q =>
    (big.and (Ambient.exists_of_mem (show _ ∈ X.inside w from Set.mem_of_eq_of_mem k (by simpa using i ())) q)).mono <| by
      rintro i ⟨l, b, ⟨c, d⟩, e⟩
      grw [l, ← add_sub_cancel b (z i), Variety.size_add_le, e, size_le_norm, ← rank_mul_le_left (w i) c, ← d]; rfl
  obtain ⟨z, s, dvd⟩ := exists_sample (UltraPower K late) (Set.toFinite {y, c o})
  obtain ⟨⟨u, a⟩, v, b⟩ : z ∣ y ∧ z ∣ c o := by simpa using dvd
  have := rank_mul_le_left ((1 - y * w) * z) v
  rw [mul_assoc, ← b, rank_one_sub_mul idem (x := z) (y := u * w) (by rw [← mul_assoc, ← a]), rank_mul_quasi reg] at this
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at l
  linarith [sup.1 ⟨z, Submodule.span_le.2 (Set.pair_subset (show y ∈ Z from ⟨_, m, eq, rfl⟩) ⟨c, mc, ec, rfl⟩) s, rfl⟩]

def solvable (g : β → ι → X.Lim) (a : β → X.Lim) (D : ι → Val E → ℝ) : Submodule (Values K)ᵐᵒᵖ X.Amb where
  carrier := {ξ | ∃ η : ι → X.Amb, (∀ j, η j ∈ X.Γ (D j)) ∧ ∀ k, ∑ j, g k j • η j = a k • ξ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨b, m, e⟩ ⟨c, n, f⟩ => ⟨b + c, fun j => add_mem (m j) (n j), by simp [Finset.sum_add_distrib, e, f]⟩
  smul_mem' := fun c _ ⟨b, m, e⟩ => ⟨(c • b ·), fun j => Submodule.smul_mem _ _ (m j), by simp only [smul_comm _ c, ← Finset.smul_sum, e, implies_true]⟩

def HasFraction (g : β → ι → X.Lim) (a : β → X.Lim) (D : ι → Val E → ℝ) (N : Val E → ℝ) (n : ℕ) : Prop := ∃ (σ : X.Limˣ) (c : X.Lim) (b : ι → X.Lim),
  σ.1 ∈ X.𝒜 N ∧ (∀ R, 2 ^ n * reach X R c ≤ Rk (X.Γ R) ⊥) ∧ (∀ j, b j ∈ X.𝒜 (D j)) ∧ ∀ k, ∑ j, g k j * b j = a k * (σ - c)

theorem one_mem_𝒜 (p : 0 ≤ N) : 1 ∈ X.𝒜 N := by simpa using X.unit_mem (φ := 0) (D := N) (by simpa [Pi.le_def] using p)

omit [Finite β] in
theorem hasFraction_zero {g : β → ι → X.Lim} {a D} (p : 0 ≤ N) : HasFraction g a D N 0 := ⟨1, 1, 0, one_mem_𝒜 p, by simp [reach]⟩

theorem hasFraction {g : β → ι → X.Lim} {a D} {n : ℕ} (p : 0 ≤ N) (l : 2 ^ n * Rk (X.Γ N) (solvable g a D) < Rk (X.Γ N) ⊥) : HasFraction g a D N n := by
  obtain ⟨b, q, m, e, r, z⟩ := exists_greatest (fun k (j : Option ι) => j.elim (-a k) (g k)) (·.elim N D) none
  obtain ⟨c, s, u⟩ := exists_isUnit_add (UltraPower K late) (b none)
  have small : ‖q‖ ≤ (2 ^ n)⁻¹ := le_of_not_ge fun big => l.not_ge <| by
    obtain ⟨c, -, r, e⟩ := exists_half X N n
    grw [← e, reach_const_le (r ▸ big), reach, Rk.map_bot, ← Rk.self_inf _ (solvable ..)]
    gcongr 2 ^ n * Rk _ ?_
    exact fun ξ ⟨m, η, n, e⟩ => z (·.elim ξ η) (Option.forall.2 ⟨m, n⟩) (by simp [e])
  refine ⟨u.unit, emb _ _ c, (b <| some ·), add_mem (m none) (X.𝒜_mono p (X.const_mem c)), fun R => ?_, (m <| some ·),
    fun k => by symm; simpa [neg_add_eq_zero] using e k⟩
  obtain ⟨f, -, k, e⟩ := exists_half X R n
  grw [← e, reach_const_le (q := emb _ _ f) (by rw [norm_map]; linarith)]

end FormsAsCovers.Tests.Sec
