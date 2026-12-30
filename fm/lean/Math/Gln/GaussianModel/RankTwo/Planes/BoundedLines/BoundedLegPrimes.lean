import Gln.GaussianModel.RankTwo.Planes.BoundedLines.MatrixFamilyAction
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.Colouring
import Gln.GaussianModel.RankTwo.Lattices.Mertens

namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Maass Filter Topology Real Finset Letters
open NumberField (InfinitePlace)
open RayPrime (upTo mem_upTo)
variable {τ : Scale} {Q : Width τ} {L : Lin} [World L] {W : AllFields τ L}

theorem exists_range {a : ℝ} (p : 1 ≤ a) (A : ℝ) : ∃ b > 0, ∃ T, ∀ x : ℝ, ∃ P ⊆ upTo (x / a) \ upTo (x / b),
    (∀ p ∈ P, p.Principal) ∧ Set.InjOn RayPrime.val P ∧ (T ≤ x → A ≤ ∑ p ∈ P, log p.1 / p.1) := by
  obtain ⟨c, o, big⟩ := ((eventually_ge_atTop 1).and ((tendsto_log_atTop.atTop_div_const (r := (Fintype.card RayClass : ℝ)) (by positivity)).eventually_gt_atTop (classDeg * A))).exists
  obtain ⟨T, H⟩ := eventually_atTop.1 ((RayPrime.tendsto_window_principal o).eventually_const_le big)
  refine ⟨c * a, by positivity, T * (c * a), fun x => ?_⟩
  specialize H (x / (c * a)); rw [le_div_iff₀ (by positivity), show c * (x / (c * a)) = x / a by field] at H
  obtain ⟨P, sub, inj, e⟩ := exists_subset_injOn_image_eq_of_surjOn (f := RayPrime.val) ({p ∈ upTo (x / a) \ upTo (x / (c * a)) | p.Principal} : Finset _) _ coe_image.le
  refine ⟨P, fun _ m => (mem_filter.1 (sub m)).1, fun _ m => (mem_filter.1 (sub m)).2, inj, fun h => le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 classDeg_pos)⟩
  have w := (H h).trans (RayPrime.sum_le _ (f := fun p => log p / p) fun _ _ => by positivity)
  rwa [← e, sum_image inj] at w

theorem eventually_large (n : Ideal FldInt) [Letters.Clear n] :
    ∀ᶠ p : RayPrime in cofinite, p.Principal → IsUnit (residue p.gen : Residue n) ∧ ∀ v : InfinitePlace Fld, v p.gen ∈ Set.Icc (fldRoot p.1) (fldRoot p.1 ^ 3) := by
  filter_upwards [RayPrime.tendsto_val.eventually_gt_atTop n.absNorm,
    (tendsto_fldRoot.comp (tendsto_natCast_atTop_atTop.comp RayPrime.tendsto_val)).eventually_ge_atTop Leg.maxSkew] with p l (big : _ ≤ fldRoot p.1) _
  refine ⟨?_, fun v => ?_⟩
  · have co {a} (h : ¬p.gen ∣ a) : IsCoprime p.gen a := by
      obtain ⟨y, i, m, e⟩ := p.ideal.isMaximal.exists_inv (x := a) (by rwa [← p.span_gen, Ideal.mem_span_singleton])
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 (p.span_gen ▸ m)
      exact ⟨z, y, (add_comm ..).trans e⟩
    have := (co (mt p.dvd_natCast.1 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (NeZero.ne n))) l))).map (residue (n := n))
    rwa [residue_eq_zero.2 n.absNorm_mem, isCoprime_zero_right] at this
  have := p.leg.norm_val_apply v
  simp only [p.val_leg, p.coe_leg, toAdele_fst, norm_toArch_apply] at this
  have s := p.skew_le.trans big
  have := p.leg.skew_pos
  refine Set.Icc_subset_Icc ?_ ?_ ‹_› <;> grw [s] <;> exact le_of_eq (by field)

variable (Q W) in
theorem exists_windows {h : ℝ} (h0 : 0 < h) {a : ℝ} (a1 : 1 ≤ a) (A : ℝ) : ∃ 𝒞 : Set Leg, IsCompact 𝒞 ∧ (∀ r ∈ 𝒞, a ≤ r ∧ r.skew ≤ Leg.maxSkew) ∧
    ∀ (F : Frame W Q) (n : Ideal FldInt) [Letters.Clear n], ∀ U ∈ 𝓝 (1 : Leg),
    ∃ (Λ : Leg × (Residue n)ˣ → Lin) (_ : ∀ j, Ranked (Λ j)) (φ : ∀ j, Spec L (Λ j)) (Δ : _ → ℝ) (T : Finset _), Liouville T Δ φ ∧ A ≤ ∑ j ∈ T, Δ j ∧
      ∀ j ∈ T, j.1 ∈ 𝒞 ∧ ∃ M : Window F (φ j), M.k ≤ h * j.1 + 1 ∧ ∀ i, ∀ p ∈ M.primes i, p.leg * j.1 / .real (τ.N i) ∈ U ∧ j.2.1 = residue p.gen := by
  classical
  have n0 := fldDeg_pos
  obtain ⟨b, b0, b', H⟩ := exists_range a1 (4 * fldDeg * A / h)
  let 𝒞 : Set Leg := Leg.log ⁻¹' Set.Icc (log a) (log b) ×ˢ Metric.closedBall 0 Leg.maxTurn
  have compact : IsCompact 𝒞 := IsCompact.prod (X := ℝ) isCompact_Icc (isCompact_closedBall ..)
  refine ⟨𝒞, compact, fun r m => ⟨(log_le_iff_le_exp (by positivity)).1 m.1.1, Leg.skew_le_maxSkew (by simpa using m.2)⟩, fun F n _ U u => ?_⟩
  obtain ⟨o, large⟩ := RayPrime.eventually_iff.1 (eventually_large n)
  choose! unit hu using fun p l q => (large p l q).1
  choose P' sub principal inj ample using fun i => H (τ.N i)
  let P i := {p ∈ P' i | o ≤ p.1}
  obtain ⟨R, inside, cover⟩ := compact.elim_nhds_subcover (fun r => (r / ·) ⁻¹' (U ∩ {σ | 1 / 2 < (σ : ℝ)})) fun r _ =>
    Continuous.tendsto' (f := (r / ·)) (by fun_prop) r 1 (div_self' r) (inter_mem u ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by norm_num)))
  have N0 i : (0 : ℝ) < τ.N i := mod_cast τ.N_pos i
  have (i p) (q : p ∈ P i) : ∃ r ∈ R, p.leg * r / .real (τ.N i) ∈ U ∧ τ.N i / p.1 / 2 ≤ (r : ℝ) := by
    have p0 : (0 : ℝ) < p.1 := mod_cast p.2.pos
    have := N0 i
    have m := sub i (mem_filter.1 q).1
    rw [Finset.mem_sdiff, mem_upTo, mem_upTo, le_div_comm₀ p0 (by positivity), le_div_comm₀ p0 b0, not_le] at m
    obtain ⟨r, m, x, y⟩ := Set.mem_iUnion₂.1 (@cover (.real (τ.N i) / p.leg) ⟨by
      simpa [log_div this.ne' p0.ne'] using And.intro (log_le_log (by positivity) m.1) (log_le_log (by positivity) m.2.le),
      by simpa using p.norm_turn_le⟩)
    simp only [div_div_eq_mul_div, mul_comm r, Set.mem_ofPred_eq, Leg.coe_div, Leg.coe_mul, p.coe_leg, Leg.coe_real this, lt_div_iff₀ this] at x y
    exact ⟨r, m, x, by rw [div_div, div_le_iff₀ (by positivity)]; linarith⟩
  choose! r mem near ratio using this
  let c i p := (r i p, unit p)
  let k (j : Leg × (Residue n)ˣ) := ⌈h * j.1⌉₊
  let S j i := {p ∈ P i | c i p = j}
  have hS {j i p} : p ∈ S j i ↔ (p ∈ P' i ∧ o ≤ p.1) ∧ c i p = j := by simp [S, P]
  have coprime {j j' i p q} (x : p ∈ S j i) (y : q ∈ S j' i) (ne : p ≠ q) : IsCoprime (p.gen ^ k j) (q.gen ^ k j') :=
    have := principal i p (hS.1 x).1.1; have := principal i q (hS.1 y).1.1
    (RayPrime.isCoprime_gen fun e => ne (inj i (hS.1 x).1.1 (hS.1 y).1.1 (RayPrime.val_eq_of_ideal e))).pow
  let ℓ j i := ∑ p ∈ S j i, k j * (log p.1 / (2 * fldDeg))
  have conj j i (v : InfinitePlace Fld) : v (∏ p ∈ S j i, p.gen ^ k j : FldInt) ∈ Set.Icc (exp (ℓ j i)) (exp (ℓ j i) ^ 3) := by
    simp only [ℓ, exp_sum, exp_nat_mul, map_prod, map_pow, ← prod_pow, pow_right_comm _ (k j)]
    constructor <;> gcongr with p m
    all_goals have := (large p (hS.1 m).1.2 (principal i p (hS.1 m).1.1)).2 v
    exacts [this.1, this.2]
  obtain ⟨C, C0, chebyshev⟩ := RayPrime.chebyshev
  obtain ⟨Λ, _, φ, Δ, T, le, l, total, M⟩ := exists_family F (C := A) (R ×ˢ univ) (d := fun j i => ∏ p ∈ S j i, p.gen ^ k j)
    (fun j => ⟨fun i v => (one_le_exp (by positivity)).trans (conj j i v).1, 3 * k j * (C / a / (2 * fldDeg)) + 1, by positivity, .of_forall fun i => by
      have := N0 i
      refine ArchOf.norm_le_iff.2 fun v => ?_
      grw [norm_toArch_apply, (conj j i v).2, ← exp_nat_mul, exp_le_exp]
      simp only [ℓ, ← mul_sum, ← sum_div]
      grw [sum_le_sum_of_subset_of_nonneg (fun p m => (mem_sdiff.1 (sub i (hS.1 m).1.1)).1) fun _ _ _ => by positivity, chebyshev _ (by positivity)]
      linear_combination this⟩)
    (fun j j' ne i => .prod_left fun p x => .prod_right fun q y => coprime x y fun e => ne ((hS.1 x).2.symm.trans (e ▸ (hS.1 y).2)))
    (fun j i v => (conj j i v).1)
    (by
      filter_upwards [τ.tendsto_cast.eventually_ge_atTop b', (τ.tendsto_cast.atTop_div_const b0).eventually_ge_atTop o] with i l big
      have H := ample i l
      rw [← show P i = P' i from filter_true_of_mem fun p m => Nat.cast_le.1 (big.trans (le_of_not_ge (mt mem_upTo.2 (mem_sdiff.1 (sub i m)).2)))] at H
      calc _ = h * τ.N i / (4 * fldDeg) * (4 * fldDeg * A / h) := by field
        _ ≤ _ := ?_
      grw [H, mul_sum, ← sum_fiberwise_of_maps_to (g := c i) fun p q => mk_mem_product (mem i p q) (mem_univ _)]
      refine sum_le_sum fun j J => sum_le_sum fun p q => ?_
      obtain ⟨m, rfl⟩ := mem_filter.1 q
      grw [← show h * r i p ≤ k (c i p) from Nat.le_ceil _, ← ratio i p m]
      exact le_of_eq (by ring))
  refine ⟨Λ, _, φ, Δ, T, l, total, fun j J => ⟨inside _ (mem_product.1 (le J)).1, ⟨S j, k j, fun i p m => principal i p (hS.1 m).1.1, fun _ _ x _ => coprime x, M j J⟩,
    (Nat.ceil_lt_add_one (by positivity)).le, fun i p q => ?_⟩⟩
  obtain ⟨m, rfl⟩ := mem_filter.1 q
  exact ⟨near i p m, hu p (mem_filter.1 m).2 (principal i p (mem_filter.1 m).1)⟩

end RankTwoForms.Planes.Bounded
