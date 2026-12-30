import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.NakayamaFrames

namespace SteinbergForms.Cover.Monomials
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Levels Frac
open SteinbergRankThree (Bop)
open Filling.Divisor (poles deg volume)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {J : Type} [Fintype J]
  {x : Frac Y 𝒰} {p s ε θ : ℝ} {D E : Filling.Divisor n} {Θ : Width} {𝓜 : Finset (Filling.Divisor n)}

theorem above_of_bound {a : ℕ → Y.ring} (h : ∀ i, Bound Y.gauss p (a i).1) : Above p (of 𝒰 a) := fun _ l => by
  simp only [Bound, Bop.deep_iff] at h
  exact ((Deep.of_lattice (t := fun _ => p) (.of_forall h)).count_eq (.of_forall fun _ => l)).le

variable (Y 𝒰) in
theorem exists_val (p : ℝ) : ∃ c ∈ S Y 𝒰 0, HasVal p c := by
  have e : const Y 𝒰 (fun _ => (Bop.power K p).1) * const Y 𝒰 (fun _ => (Bop.power K p)⁻¹.1) = 1 := by
    rw [← map_mul, ← map_one (const Y 𝒰)]; exact congrArg _ (funext fun _ => Units.mul_inv _)
  have u := isUnit_iff_norm.2 ((norm_one.ge.trans (congrArg _ e).ge).trans (norm_mul_le_left ..))
  refine ⟨_, exact_le (const_exact _), u, above_of_bound fun _ => .of_forall fun _ => .power p, ?_⟩
  rw [u.mul_left_cancel ((mul_inv u).trans e.symm)]
  exact above_of_bound fun _ => .of_forall fun _ => .power_inv p

theorem exists_denominator {x : J → Frac Y 𝒰} {D : J → Filling.Divisor n} (m : ∀ j, x j ∈ S Y 𝒰 (D j)) (h : E.Ample) (e : 0 < ε) (pos : 0 < θ) :
    ∃ c ∈ exact Y 𝒰 E, (∀ j, x j * c ∈ exact Y 𝒰 (D j + E)) ∧ Above 0 c ∧ 1 - ε ≤ meanGaussValuationCount θ c := by
  replace e := mul_pos (half_pos e) h.volume_pos
  obtain ⟨δ, d, l⟩ := (((Divisor.continuous_volume (-E) E).tendsto 0).eventually_const_lt (sub_lt_self _ e)).exists_gt
  obtain ⟨_, ⟨c, mc, rfl⟩, u, f⟩ := exists_common (s := .univ) (fun j _ => m j) (h.smul d)
  choose b mb i r using fun i => Levels.exists_normal Y.gauss (mc i) (δ • -E + E) e pos
  obtain ⟨b, rfl⟩ : ∃ b' : ℕ → Y.ring, b = (b' · |>.1) := ⟨fun i => ⟨_, _, mb i⟩, rfl⟩
  have k : of 𝒰 b ∈ exact Y 𝒰 _ := ⟨b, mb, rfl⟩
  have := le_of_tendsto_of_tendsto' (((tendsto_rank 𝒰 c).const_mul (volume (δ • -E + E))).sub_const (ε / 2 * volume E))
    ((tendsto_count 𝒰 (fun _ => Y.gauss) (fun _ => θ) (c * b)).const_mul (volume (δ • E + (δ • -E + E)))) fun i => by
      simpa only [Pi.mul_apply, Subring.coe_mul] using r i
  refine ⟨_, mul_exact ⟨c, mc, rfl⟩ k, fun j => by rw [← mul_assoc]; exact mul_exact (f j (by simp)) k, fun t l => ?_, ?_⟩
  · exact (Deep.count_eq (t := 0) (by rw [← map_mul]; exact .of_lattice (.of_forall i)) (.of_forall fun _ => l)).le
  simp [norm_unit u] at this l; unfold meanGaussValuationCount; nlinarith [h.volume_pos]

theorem diag_sum {J : Type} (s : Finset J) (x : J → ℕ → Frac Y 𝒰) : ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ (fun k => ∑ j ∈ s, x j k) = ∑ j ∈ s, diag κ (x j) := by
  induction s using Finset.cons_induction with
  | empty => exact diag_const 0
  | cons j s _ ih => filter_upwards [ih, diag_add (x j) fun k => ∑ j ∈ s, x j k] with κ a b; simp only [Finset.sum_cons, a, b]

variable [n.AtLeastTwo]

theorem diag_form {x : ℕ → Frac Y 𝒰} {ε : ℕ → ℝ} (z : Tendsto ε atTop (𝓝 0)) (m : ∀ k, x k ∈ S Y 𝒰 (D + poles n (both (ε k)))) :
    ∀ᶠ κ in slow (𝒰 : Filter ℕ), diag κ x ∈ S Y 𝒰 D :=
  diag_S (E := poles n 1) (by simp [Divisor.Ample]) (by simpa using poles_mono (n := n) zero_le_one) fun _ e =>
    (z.eventually_le_const e).mono fun k l => S_mono (m k) (add_le_add le_rfl (by rw [← poles_both]; exact poles_mono fun _ => l))

namespace IsNet
variable (net : IsNet Y s Θ 𝓜) {G : 𝓜 → Frac Y 𝒰} (mG : ∀ m : 𝓜, G m ∈ S Y 𝒰 m) (tiny : ∀ m, Tiny (G m - 1)) (le : both s + Θ ≤ deg D) (mx : x ∈ S Y 𝒰 D)
include net mG tiny le mx

theorem exists_near (int : Above 0 x) (pos : 0 < ε) : ∃ e ∈ S Y 𝒰 (0 + poles n (both ε)), Above 0 e ∧ 1 - ε ≤ meanGaussValuationCount ε e ∧
    ∃ b : 𝓜 → _, (∀ m : 𝓜, b m ∈ S Y 𝒰 (D - m + poles n (both ε))) ∧ (∀ m, Above (-(2 * ε)) (b m)) ∧ x * e = ∑ m, G m * b m := by
  obtain ⟨θ, p, rfl⟩ : ∃ θ > 0, θ + θ = ε := ⟨_, half_pos pos, add_halves ε⟩
  have am : (poles n (both θ)).Ample := by simpa [Divisor.Ample]
  obtain ⟨δ, d, l, small⟩ := ((eventually_le_nhds p).and (Tendsto.eventually_le_const (mul_pos p am.volume_pos) (Continuous.tendsto'
    (f := fun δ : ℝ => ∑ m : 𝓜, (volume (δ • poles n 1 + (D + poles n (both θ) - m.1)) - volume (D + poles n (both θ) - m.1) * (1 - δ)))
    (continuous_finsetSum _ fun _ _ => (Divisor.continuous_volume ..).sub (by fun_prop)) 0 0 (by simp)))).exists_gt
  obtain ⟨_, ⟨c, mc, rfl⟩, k, ic, uc⟩ := exists_denominator (J := Option 𝓜) (x := (·.elim x G)) (D := (·.elim D (·.1))) (E := poles n (both δ))
    (by rintro (_ | m); exacts [mx, mG m]) (by simpa [Divisor.Ample]) d p
  obtain ⟨f, mf, ef⟩ := k none
  choose g mg eg using fun m => k (some m)
  simp only [Option.elim_none, Option.elim_some] at mf ef mg eg
  choose e me u ie mu eq r using fun i => net.exists_solution (E := poles n (both θ)) (le.trans fun _ => by simp; linarith) (height_gauss _) p (mc i) (mf i) (mg · i)
  obtain ⟨e, rfl⟩ : ∃ e' : ℕ → Y.ring, e = (e' · |>.1) := ⟨fun i => ⟨_, _, me i⟩, rfl⟩
  obtain ⟨u, rfl⟩ : ∃ u' : 𝓜 → ℕ → Y.ring, u = fun i m => (u' m i).1 := ⟨fun m i => ⟨_, _, (mu i m).1⟩, rfl⟩
  have wide : poles n (both δ) + poles n (both θ) ≤ poles n (both (θ + θ)) := by rw [← map_add]; exact poles_mono fun _ => by simpa
  refine ⟨of 𝒰 c * of 𝒰 e, S_mono (exact_le (mul_exact ⟨c, mc, rfl⟩ ⟨e, me, rfl⟩ rfl)) (by rwa [zero_add]), ic.mul (above_of_bound (a := e) ie), ?_, fun m => of 𝒰 c * of 𝒰 (u m),
    fun m => S_mono (exact_le (mul_exact ⟨c, mc, rfl⟩ ⟨u m, (mu · m |>.1), rfl⟩ (by abel))) (add_le_add le_rfl wide), fun m => ic.mul (above_of_bound (a := u m) (p := -(4 * θ)) (mu · m |>.2)), ?_⟩
  · have t (t : ℝ) (a : ℕ → Y.ring) : Tendsto _ _ (𝓝 (meanGaussValuationCount t (of 𝒰 a))) := tendsto_count 𝒰 (fun _ => Y.gauss) (fun _ => t) a
    have := le_of_tendsto_of_tendsto' (((t θ e).const_sub 1).const_mul _) (((t (-θ) f).const_mul _).add (tendsto_finsetSum _ fun m _ =>
      (((t θ c).const_mul _).const_sub _).add ((t (4 * θ) (c - g m)).const_mul _))) r
    have a : meanGaussValuationCount (-θ) (of 𝒰 f) = 0 := (ef ▸ int.mul ic le_rfl _ (by simpa) : _ ≤ _).antisymm (count_nonneg ..)
    have b (m : 𝓜) : meanGaussValuationCount (4 * θ) (of 𝒰 (c - g m)) = 0 := le_antisymm (by simpa [eg] using (tiny m).symm.right ic _ _ (lt_add_one (4 * θ))) (count_nonneg ..)
    simp only [a, b, mul_zero, zero_add, add_zero, Y.rk_frame, mul_assoc, ← mul_sub, ← Finset.mul_sum, mul_le_mul_iff_right₀ Y.unit_pos] at this
    grw [← uc] at this
    · simp only [← poles_both, ← add_sub_assoc] at small
      have k : meanGaussValuationCount θ (of 𝒰 c) + meanGaussValuationCount θ (of 𝒰 e) ≤ 1 + meanGaussValuationCount (θ + θ) (of 𝒰 c * of 𝒰 e) := le_count_mul _ _ _ _ _ _
      linarith [le_of_mul_le_mul_left (this.trans (small.trans_eq (mul_comm ..))) am.volume_pos]
    exact Divisor.volume_nonneg _
  simp only [← mul_assoc, ← ef, ← eg]
  simp only [← map_mul, ← map_sum]
  exact of_congr (.of_forall fun i => by simpa using eq i)

theorem exists_sum (int : Above p x) : ∃ b : 𝓜 → _, (∀ m : 𝓜, b m ∈ S Y 𝒰 (D - m) ∧ Above p (b m)) ∧ x = ∑ m, G m * b m := by
  obtain ⟨c, mc, vc⟩ := exists_val Y 𝒰 (-p)
  obtain ⟨ε, -, pos, z⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose e me ie ue b mb ib eq using fun k => net.exists_near mG tiny le (mul_S mx mc (add_zero _)) (int.mul vc.above) (pos k)
  obtain ⟨κ, me, ue, l, s, k⟩ := ((diag_form z me).and ((diag_gauss z (fun k => (ie k _ (neg_neg_of_pos (pos k))).trans (pos k).le) ue).and ((diag_const_mul (x * c) e).and
    ((diag_sum .univ fun m k => G m * b k m).and (eventually_all.2 fun m : 𝓜 => (diag_form z (mb · m)).and ((diag_const_mul (G m) (b · m)).and
    (diag_above (x := (b · m)) (ε := (3 * ε ·)) (by simpa using z.const_mul 3) fun k => (ib k m _ (by linarith [pos k])).trans (by linarith [pos k])))))))).exists
  have w := vc.mul ue (add_zero _).symm
  refine ⟨fun m => diag κ (b · m) * (c * diag κ e)⁻¹, fun m => ⟨mul_S (k m).1 (inv_S (mul_S mc me rfl) w.unit (by simp)), (k m).2.2.mul w.above_inv⟩, ?_⟩
  simp only [eq, s, fun m => (k m).2.1] at l
  simp only [← mul_assoc (G _), ← Finset.sum_mul]
  rw [l, mul_assoc x, mul_assoc x, mul_inv w.unit, mul_one]

end IsNet
end SteinbergForms.Cover.Monomials
