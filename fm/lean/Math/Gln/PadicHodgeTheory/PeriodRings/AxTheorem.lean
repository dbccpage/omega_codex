import Gln.PadicHodgeTheory.PeriodRings.AbsoluteValue
import Gln.ForMathlib.Compatibility.ShortNames

open WittVector
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime] (O K : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "Ω" => AlgebraicClosure K

section Ax
open Polynomial
variable {F : Type} [NormedField F] [IsUltrametricDist F] (hp : ‖(p : F)‖ < 1)
include hp

theorem norm_natCast_of_not_dvd {u : ℕ} (h : ¬ p ∣ u) : ‖(u : F)‖ = 1 := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)
  have h1 : (a : F) * p + b * u = 1 := by exact_mod_cast congrArg (Int.cast (R := F)) hab
  have key (a : ℤ) (x : F) : ‖a * x‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one F a)
  refine (IsUltrametricDist.norm_natCast_le_one F u).eq_of_not_lt fun hu => ?_
  have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt ((key a _).trans_lt hp) ((key b _).trans_lt hu))
  simp [h1] at this

theorem exists_norm_choose {n : ℕ} (hn : 2 ≤ n) :
    ∃ m, 0 < m ∧ 2 * m ≤ n ∧ ‖(p : F)‖ ≤ ‖(n.choose m : F)‖ := by
  have pp : p.Prime := Fact.out
  set j := Nat.log p (n / 2)
  have h1 : p ^ j ≤ n / 2 := Nat.pow_log_le_self p (by omega)
  have h2 : n / 2 < p ^ (j + 1) := Nat.lt_pow_succ_log_self pp.one_lt _
  have hle : p ^ j ≤ n := by omega
  refine ⟨p ^ j, pow_pos pp.pos _, by omega, ?_⟩
  have hv : (n.choose (p ^ j)).factorization p ≤ 1 := by
    rw [Nat.factorization_choose pp hle (Nat.lt_succ_self _), ← Finset.card_singleton (j + 1)]
    refine Finset.card_le_card fun i hi => Finset.mem_singleton.2 ?_
    have hi := (Finset.mem_filter.1 hi).2
    by_contra hne
    rcases le_or_gt i j with h | h
    · rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow p h), zero_add] at hi
      exact (Nat.mod_lt _ (pow_pos pp.pos i)).not_ge hi
    · have h3 : p ^ (j + 1) * 2 ≤ p ^ i :=
        (Nat.mul_le_mul_left _ pp.two_le).trans (Nat.pow_le_pow_right (i := j + 2) pp.pos (by omega))
      have := Nat.mod_le (p ^ j) (p ^ i)
      have := Nat.mod_le (n - p ^ j) (p ^ i)
      omega
  rw [← Nat.ordProj_mul_ordCompl_eq_self (n.choose (p ^ j)) p, Nat.cast_mul, norm_mul,
    norm_natCast_of_not_dvd p hp (Nat.not_dvd_ordCompl pp (Nat.choose_pos hle).ne'), mul_one,
    Nat.cast_pow, norm_pow]
  exact (pow_one _).symm.trans_le (pow_le_pow_of_le_one (norm_nonneg _) hp.le hv)

omit hp [IsUltrametricDist F] in
theorem exists_root_near [IsAlgClosed F] {h : F[X]} (hd : 0 < h.natDegree) (x : F) :
    ∃ y ∈ h.roots, ‖h.leadingCoeff‖ * ‖x - y‖ ^ h.natDegree ≤ ‖h.eval x‖ := by
  classical
  have hc := IsAlgClosed.card_roots_eq_natDegree (p := h)
  obtain ⟨y, hy, hmin⟩ := h.roots.toFinset.exists_min_image (fun y => ‖x - y‖₊)
    (Multiset.toFinset_nonempty.2 (Multiset.card_pos.1 (by omega)))
  refine ⟨y, Multiset.mem_toFinset.1 hy, ?_⟩
  have := Multiset.pow_card_le_prod (s := h.roots.map fun y => ‖x - y‖₊) (a := ‖x - y‖₊)
    (Multiset.forall_mem_map_iff.2 fun a ha => hmin a (Multiset.mem_toFinset.2 ha))
  rw [(IsAlgClosed.splits h).eval_eq_prod_roots, norm_mul]
  gcongr
  rw [Multiset.card_map, hc] at this
  have e : ‖(h.roots.map (x - ·)).prod‖₊ = (h.roots.map fun y => ‖x - y‖₊).prod := by
    simpa using map_multiset_prod (nnnormHom (α := F)) (h.roots.map (x - ·))
  exact_mod_cast this.trans_eq e.symm

variable [IsAlgClosed F] [CharZero F] {G : Type} [Group G] [MulSemiringAction G F]
  (hG : ∀ (g : G) (x : F), ‖g • x‖ = ‖x‖)
include hG

theorem ax_orbit (n : ℕ) (x : F) (r : ℝ) (S : Finset F) (hS : ∀ g : G, g • x ∈ S) (hn : S.card ≤ n)
    (h : ∀ g : G, ‖g • x - x‖ ≤ r) :
    ∃ y, (∀ g : G, g • y = y) ∧ ‖x - y‖ ≤ ‖(p : F)‖⁻¹ ^ (2 - 2 / (n : ℝ)) * r := by
  classical
  induction n using Nat.strong_induction_on generalizing x r S with | _ n ih => ?_
  have hr : 0 ≤ r := (norm_nonneg _).trans (h 1)
  have hp0 : 0 < ‖(p : F)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (NeZero.ne p))
  have hq : 1 ≤ ‖(p : F)‖⁻¹ := (one_le_inv₀ hp0).2 hp.le
  set T := S.filter (· ∈ MulAction.orbit G x)
  have hT {s} : s ∈ T ↔ ∃ g : G, g • x = s :=
    Finset.mem_filter.trans ⟨And.right, fun ⟨g, hg⟩ => ⟨hg ▸ hS g, g, hg⟩⟩
  have hTn : T.card ≤ n := (Finset.card_filter_le _ _).trans hn
  rcases le_or_gt T.card 1 with h1 | h1
  · refine ⟨x, fun g => Finset.card_le_one.1 h1 _ (hT.2 ⟨g, rfl⟩) _ (hT.2 ⟨1, one_smul _ _⟩), ?_⟩
    rw [sub_self, norm_zero]
    positivity
  obtain ⟨m, hm, hmT, hc⟩ := exists_norm_choose p hp h1
  set f : F[X] := ∏ s ∈ T, (X - C s) with hf
  have hfm : f.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hfd : f.natDegree = T.card := by simp [hf, natDegree_prod_of_monic, monic_X_sub_C]
  have hfg (g : G) : f.map (MulSemiringAction.toRingHom G F g) = f := by
    rw [hf, Polynomial.map_prod]
    refine Finset.prod_bijective (g • ·) (MulAction.bijective g) (fun s => ?_) (by simp)
    simp only [hT]
    exact ⟨fun ⟨k, hk⟩ => ⟨g * k, by rw [mul_smul, hk]⟩,
      fun ⟨k, hk⟩ => ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩⟩
  set D := hasseDeriv (T.card - m) f with hD
  have hDd : D.natDegree = m := by
    rw [hD, natDegree_hasseDeriv, hfd]
    omega
  have hDl : D.leadingCoeff = T.card.choose m := by
    rw [leadingCoeff, hDd, hD, hasseDeriv_coeff, Nat.add_sub_cancel' (by omega),
      Nat.choose_symm (by omega), ← hfd, hfm.coeff_natDegree, mul_one]
  have hDg (g : G) : D.map (MulSemiringAction.toRingHom G F g) = D := by
    ext i
    rw [coeff_map, hD, hasseDeriv_coeff, map_mul, map_natCast, ← coeff_map, hfg]
  have hDx : ‖D.eval x‖ ≤ r ^ m := by
    have e : taylor x f = ∏ s ∈ T, (X + C (x - s)) := by
      simp [hf, taylor_apply, Polynomial.prod_comp, add_sub_assoc]
    rw [hD, ← taylor_coeff, e, Finset.prod_X_add_C_coeff _ _ (Nat.sub_le _ _),
      Nat.sub_sub_self (by omega)]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t ht => ?_
    obtain ⟨ht, hc⟩ := Finset.mem_powersetCard.1 ht
    rw [norm_prod, ← hc, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s hs => ?_
    obtain ⟨g, rfl⟩ := hT.1 (ht hs)
    rw [norm_sub_rev]
    exact h g
  obtain ⟨y, hy, hxy⟩ := exists_root_near (hDd ▸ hm) x
  set r' := ‖(p : F)‖⁻¹ ^ (1 / (m : ℝ)) * r
  have hrr : r ≤ r' := le_mul_of_one_le_left hr (Real.one_le_rpow hq (by positivity))
  have hy' : ‖x - y‖ ≤ r' := by
    refine le_of_pow_le_pow_left₀ hm.ne' (hr.trans hrr) ?_
    rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) hm.ne', le_inv_mul_iff₀ hp0]
    rw [hDl, hDd] at hxy
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (hxy.trans hDx)
  obtain ⟨z, hz, hyz⟩ := ih m (by omega) y r' D.roots.toFinset
    (fun g => by
      rw [Multiset.mem_toFinset, mem_roots'] at *
      exact ⟨hy.1, hDg g ▸ hy.2.map⟩)
    ((Multiset.toFinset_card_le _).trans (hDd ▸ card_roots' D)) fun g => by
      have e : g • y - y = g • x - x - g • (x - y) + (x - y) := by
        rw [smul_sub]
        ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hy')
      exact (norm_sub_le_max _ _).trans (max_le ((h g).trans hrr) (by rwa [hG]))
  have hm' : (0 : ℝ) < m := by positivity
  have hmn : 2 / (n : ℝ) ≤ 1 / m := by
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < n)) hm']
    exact_mod_cast (by omega : 2 * m ≤ 1 * n)
  have h2 : 2 / (m : ℝ) = 2 * (1 / m) := by ring
  have h3 : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm']
    exact_mod_cast hm
  have h4 : 2 / (n : ℝ) ≤ 1 := hmn.trans h3
  refine ⟨z, hz, ?_⟩
  rw [← sub_add_sub_cancel x y z]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy'.trans ?_) (hyz.trans ?_))
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq (by linarith)) hr
  · rw [← mul_assoc, ← Real.rpow_add (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq (by linarith)) hr

end Ax

include p in
theorem ax : ∃ c : ℝ, 1 ≤ c ∧ ∀ (H : Subgroup (GalK K)) (x : CompletedAlgebraicClosure O K) (r : ℝ), 0 < r →
    (∀ g ∈ H, ‖g • x - x‖ ≤ r) →
      ∃ y ∈ IntermediateField.fixedField H, ‖x - toC O K y‖ ≤ c * r := by
  classical
  letI := NormedField.induced Ω (CompletedAlgebraicClosure O K) (toC O K) (toC O K).injective
  have hn (x : Ω) : ‖x‖ = ‖toC O K x‖ := rfl
  haveI : IsUltrametricDist Ω :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
      simp only [hn, map_add, IsUltrametricDist.norm_add_le_max]
  have hp : ‖(p : Ω)‖ < 1 := by simpa [hn] using (isC p (O := O) (K := K)).norm_p
  have hq : 1 ≤ ‖(p : Ω)‖⁻¹ := (one_le_inv₀ (norm_pos_iff.2 (NeZero.ne _))).2 hp.le
  refine ⟨‖(p : Ω)‖⁻¹ ^ (2 : ℝ), Real.one_le_rpow hq two_pos.le, fun H c r hr h => ?_⟩
  obtain ⟨x, hx⟩ := exists_toCompletion_near c hr
  have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  obtain ⟨y, hy, hxy⟩ := ax_orbit p hp (G := H) (fun g x => (congrArg norm (smul_toCompletion g.1 x)).symm.trans (norm_gal _ _)) _ x r ((minpoly K x).aroots Ω).toFinset
    (fun g => by
      rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
      exact ⟨minpoly.ne_zero hi, (Polynomial.aeval_algHom_apply g.1 x _).trans (by simp)⟩)
    le_rfl fun g => by
      have e : toC O K (g • x - x) = g.1 • c - c - g.1 • (c - toC O K x) + (c - toC O K x) := by
        rw [smul_sub, smul_toCompletion, map_sub, show g • x = g.1 x from rfl]
        ring
      rw [hn, e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hx.le)
      exact (norm_sub_le_max _ _).trans (max_le (h g g.2) (by rw [norm_gal]; exact hx.le))
  refine ⟨y, fun g => hy g, ?_⟩
  rw [← sub_add_sub_cancel c (toC O K x), ← map_sub]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx.le.trans ?_) (hxy.trans ?_))
  · exact le_mul_of_one_le_left hr.le (Real.one_le_rpow hq two_pos.le)
  · gcongr
    exact sub_le_self _ (by positivity)

variable {O K}

include p in
theorem exists_eq_of_fixed (H : Subgroup (GalK K)) (hH : IsOpen (H : Set (GalK K))) {c : CompletedAlgebraicClosure O K}
    (h : ∀ g ∈ H, g • c = c) : ∃ y, c = toC O K y := by
  obtain ⟨a, ha, hax⟩ := ax p O K
  haveI : FiniteDimensional K (IntermediateField.fixedField H) :=
    (InfiniteGalois.isOpen_iff_finite _).1
      (Subgroup.isOpen_mono ((IntermediateField.le_iff_le H _).1 le_rfl) hH)
  obtain ⟨y, -, hy⟩ := exists_eq_of_near (IntermediateField.fixedField H) (c := c) fun ε hε => by
    obtain ⟨y, hy, hc⟩ := hax H c (ε / 2 / a) (by positivity) fun g hg => by
      rw [h g hg, sub_self, norm_zero]
      positivity
    rw [mul_div_cancel₀ _ (by positivity)] at hc
    exact ⟨y, hy, by linarith⟩
  exact ⟨y, hy⟩

end PeriodRingTheory
