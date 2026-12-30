import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.Main

noncomputable section
namespace FormsAsCovers.Tests.Hecke
open Grand FormsAsCovers.Tube Global NumberField Filter Topology Space Cusp Finset
open Grand.Limit (Divisors)
variable {n N : ℕ} {P : Type} [Divisors P] {Ω : Set P} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n]
  {c : P → Chain n} {τ : P → ℝ → ℝ} {σ : ℝ} {f : Lattices n N → ℝ}

theorem IsFibre.converges {S : Ω → ℝ} (h : IsFibre N c τ S) (K : Charts Ω c τ N) {g : ℕ → Lattices n N → ℝ} (w : IsWeight f) (w' : ∀ m, IsWeight (g m))
    (s : f.support ⊆ {z | |spot z - σ| ≤ 1 / 4}) (s' : ∀ m, (g m).support ⊆ {z | |spot z - σ| ≤ 1 / 4})
    (lim : ∀ d, ∃ ε, Tendsto ε atTop (𝓝 0) ∧ ∀ m, K.net.Decays (f - g m) d (ε m)) : ∀ᶠ T in (space Ω).rich, ∀ a χ, T.IsTest (T.LiesOn S) a χ → ∀ ε > 0,
      ∀ᶠ m in atTop, ∀ M, T.LiesOn S M → |K.net.test T f S χ M - K.net.test T (g m) S χ M| ≤ ε * T.mass M := by
  obtain ⟨H, _, b⟩ := K.net_bounded
  obtain ⟨_, adm⟩ := h.admits K σ
  choose d E k using K.net.exists_bound b
  choose η z dec using lim
  filter_upwards [eventually_absorbs b.convex, eventually_countable_forall.2 fun m => K.net.linear b adm h.convexOn (w.rapid K s) ((w' m).rapid K (s' m)) 1 (-1),
    eventually_countable_forall.2 fun C => eventually_countable_forall.2 fun m => k C adm h.convexOn (sub_mem (w.smooth K) ((w' m).smooth K))
      ((Function.support_sub ..).trans (Set.union_subset s (s' m))) (dec _ m)] with T ⟨R, l, nef⟩ lin k a χ t ε pos
  filter_upwards [(((z (d T.C)).const_mul (E T.C * R ^ d T.C)).mul_const a).eventually_le_const (by simpa : _ < ε)] with m le M on
  have := (k _ m rfl R a χ l nef t).2.le on
  simp only [one_smul, neg_smul, one_mul, neg_mul, ← sub_eq_add_neg] at lin
  exact lin m a χ t M on ▸ this.trans (mul_le_mul_of_nonneg_right le (T.mass_nonneg M))

namespace Good
variable {G : Good n N} (h : IsFibre N c τ (G.S Ω c)) (K : Charts Ω c τ N)

variable (G) in
def combination (T : Sheaves Ω) (f : Lattices n N → ℝ) (χ : T.Ob → ℝ) (M : T.Ob) : ℝ :=
  ∑ j : Fin (frank n + 1), G.coeff j * K.net.test T (hecke G.v j f) (G.S Ω c) χ M

include h in
theorem decompose (w : IsWeight f) (s : ∀ {z}, f z ≠ 0 → |spot z - σ| ≤ 1 / 4) {ι : Type*} [Countable ι] {B : ι → Ω → ℝ} (d : ∀ i, B i ∈ (space Ω).Div) :
    ∀ᶠ T in (space Ω).rich, T.HasAngles (G.S Ω c) → ∀ a χ, T.IsTest (T.LiesOn (G.S Ω c)) a χ → ∀ ε > 0,
      ∃ (δ : T.Ob → ℝ) (δ' : Fin (frank n + 1) → T.Ob → ℝ), (∃ b, T.IsTest (T.LiesOn (G.S Ω c)) b δ) ∧ (∀ j, ∃ b, T.IsTest (T.LiesOn (G.S Ω c)) b (δ' j)) ∧
        T.Slight (G.S Ω c) (G.Z' Ω c) (G.Z Ω c) δ ∧
        (∀ i (j : Fin _), Under τ (G.S Ω c) (B i) (σ + j.1 * Real.log G.v.asIdeal.absNorm) → T.Slight (G.S Ω c) (G.Z Ω c) (B i) (δ' j)) ∧
        ∀ M, T.LiesOn (G.S Ω c) M → |G.combination K T f χ M - (δ M + ∑ j, δ' j M)| ≤ ε * T.mass M := by
  have pos (m : ℕ) : 0 < 1 / (m + 1 : ℝ) := by positivity
  let g (m : ℕ) := trim f (1 / (m + 1))
  have sm (m j) : IsSmall (hecke G.v j (g m)) (σ + j * Real.log G.v.asIdeal.absNorm) :=
    ⟨(w.trim (pos m).le).hecke j G.not_mem, spot_hecke G.not_mem fun o => s fun z => o (by simp [g, trim, z, (pos m).le, -one_div]), w.compact j G.not_mem (pos m)⟩
  have sm₀ (m) : IsSmall (g m) σ := by simpa only [g, hecke_zero G.not_mem (w.trim (pos m).le), Nat.cast_zero, zero_mul, add_zero] using sm m 0
  filter_upwards [eventually_countable_forall.2 fun m => (slight_leg h (sm₀ m)).and (isTest h (sm₀ m)),
    eventually_countable_forall.2 fun x : ℕ × ℕ => h.isTest K (sm x.1 x.2).weight fun _ => (sm _ _).spot,
    eventually_countable_forall.2 fun x : ℕ × ℕ × ι => eventually_imp_distrib_left.2 (slight_hecke_sub_sum_test h K (sm₀ x.1) (sm x.1 x.2.1) (d x.2.2)),
    eventually_all.2 fun j : Fin (frank n + 1) => h.converges K (w.hecke j G.not_mem) (fun m => (sm m j).weight) (fun _ => spot_hecke G.not_mem s)
      (fun m _ => (sm m j).spot) fun d => let ⟨C, k⟩ := w.converges (j := j) (d := d) G.not_mem K
      ⟨_, by simpa only [Real.sqrt_zero, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.sqrt.const_mul C, fun m => k _ (pos m)⟩]
    with T leg ts band lim an a χ t ε p
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (∑ j : Fin (frank n + 1), |G.coeff j|)
  obtain ⟨m, lim⟩ := (eventually_all.2 fun j => lim j a χ t η p).exists
  have tw (s) := (leg m).2 s a χ t
  refine ⟨_, fun j => G.coeff j • (K.net.test T (hecke G.v j (g m)) (G.S Ω c) χ - ∑ s with G.codim s = j, test h s T (g m) χ), exists_isTest_sum _ _ tw,
    fun j => ?_, (leg m).1 an a χ t, fun i j u => (band (m, j, i) u an a χ t).smul _, fun M on => ?_⟩
  · obtain ⟨⟨_, x⟩, _, y⟩ := And.intro (ts (m, j) a χ t) (exists_isTest_sum {s | G.codim s = j} (-1) tw)
    exact ⟨_, by simpa [sub_eq_add_neg, -smul_add] using (x.add y).smul (G.coeff j)⟩
  have e : ∑ s, G.coeff (G.codim s) * test h s T (g m) χ M = ∑ j : Fin (frank n + 1), G.coeff j * ∑ s with G.codim s = j, test h s T (g m) χ M := by
    rw [← sum_fiberwise_of_maps_to (g := G.codim) (t := range (frank n + 1)) fun _ _ => mem_range_succ_iff.2 (Nat.sub_le ..), sum_range]
    exact sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl (by simp +contextual)
  simp only [combination, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e]
  simp only [← sum_add_distrib, ← mul_add, add_sub_cancel, ← sum_sub_distrib, ← mul_sub]
  have := T.mass_nonneg M
  grw [abs_sum_le_sum_abs, ← small, mul_assoc, sum_mul]
  exact sum_le_sum fun j _ => by grw [abs_mul, lim j M on]

end Good
end FormsAsCovers.Tests.Hecke
