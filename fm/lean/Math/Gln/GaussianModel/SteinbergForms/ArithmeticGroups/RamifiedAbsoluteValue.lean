import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.InertSubfield
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.FiniteCompletion

noncomputable section

namespace SteinbergForms

open NumberField GaussianFoundations.Ideles Filter Topology Function Inert

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {v : Place F}

variable (B v) in
structure Ramified : Prop where
  pnorm : pnorm v = ℓ
  param : abv v (Cyclic.param B) = ℓ ∨ abv v (Cyclic.param B) = (ℓ : ℝ)⁻¹

theorem Ramified.of (h : abv v (Cyclic.param B) = ℓ ∨ abv v (Cyclic.param B) = (ℓ : ℝ)⁻¹) : Ramified B v := by
  refine ⟨?_, h⟩
  obtain ⟨a, e⟩ : ∃ a : v.adicCompletion F, ‖a‖ = ℓ := h.elim (⟨_, ·⟩) fun e => ⟨_, (norm_inv _).trans (inv_eq_iff_eq_inv.2 e)⟩
  have p : ℓ.Prime := Fact.out
  obtain ⟨k, q⟩ := exists_norm_eq_zpow (norm_pos_iff.1 ((Nat.cast_pos.2 p.pos).trans_eq e.symm))
  rw [e] at q
  lift k to ℕ using (one_le_zpow_iff_right₀ (one_lt_pnorm' v)).1 (q ▸ Nat.one_le_cast.2 p.pos)
  exact ((p.pow_eq_iff (k := k)).1 (by exact_mod_cast q.symm)).1

variable (B v) in
theorem split_or_ramified : Nonempty (Alg B (v.adicCompletion F) ≃ₐ[v.adicCompletion F] Mat (v.adicCompletion F)) ∨ Ramified B v :=
  (Cyclic.split_or v).imp (.map Alg.equivOf) fun h => .of h.2

variable (B) in
theorem nonempty_algEquiv (h : (ℓ : 𝓞 F) ∉ v.asIdeal) : Nonempty (Alg B (v.adicCompletion F) ≃ₐ[v.adicCompletion F] Mat (v.adicCompletion F)) :=
  ((Cyclic.split_or v).resolve_right fun k => h k.1).map Alg.equivOf

variable (v) in
def absReducedNorm : B →*₀ ℝ := ⟨⟨fun x => abv v (baseReducedNorm x), by simp⟩, by simp, by simp⟩

theorem absReducedNorm_apply (x : B) : absReducedNorm v x = abv v (baseReducedNorm x) := rfl
theorem absReducedNorm_nonneg (x : B) : 0 ≤ absReducedNorm v x := (abv v).nonneg _
theorem absReducedNorm_pos {x : B} (h : x ≠ 0) : 0 < absReducedNorm v x := (abv v).pos (by simpa)
theorem absReducedNorm_algebraMap (a) : absReducedNorm v (algebraMap F B a) = abv v a ^ n := by simp [absReducedNorm_apply]
theorem absReducedNorm_eq (x : B) : absReducedNorm v x = ‖reducedNorm₂ (Alg.of (v.adicCompletion F) x)‖ := by rw [reducedNorm_of₂]; rfl

@[simp] theorem absReducedNorm_neg (x : B) : absReducedNorm v (-x) = absReducedNorm v x :=
  (mul_self_inj (absReducedNorm_nonneg _) (absReducedNorm_nonneg _)).1 (by rw [← map_mul, ← map_mul, neg_mul_neg])

theorem absReducedNorm_int (c : 𝓞 M) : absReducedNorm v (ofM (c : M) : B) ≤ 1 := by rw [absReducedNorm_apply, reducedNorm_ofSubfield_eq_norm]; exact norm_int_le v (RingOfIntegers.norm F c)

local notation "K" => v.adicCompletion F

theorem exists_absReducedNorm_le (C : ℝ) : ∃ C', ∀ x : B, ‖Alg.coords (Alg.of K x)‖ ≤ C → absReducedNorm v x ≤ C' :=
  (((Alg.coords (B := B) (R := K)).toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 C)).exists_bound_of_continuousOn
    continuous_reducedNorm₃.continuousOn).imp fun _ h x l => (absReducedNorm_eq x).trans_le (h _ (mem_closedBall_zero_iff.2 l))

namespace Cyclic

def IsTerm (x : B) : Prop := ∃ (c : M) (i : Fin n), ofM c * gen ^ i.1 = x

theorem isTerm (c) (k : ℕ) : IsTerm (ofM c * gen ^ k : B) := ⟨c * algebraMap F M (param B) ^ (k / n), .ofNat n k, by
  rw [map_mul, map_pow, AlgHom.commutes, ← gen_pow, mul_assoc, ← pow_mul, ← pow_add, Fin.val_ofNat, Nat.div_add_mod]⟩

variable {x y : B} {r s : ℝ}

theorem IsTerm.mul (a : IsTerm x) (b : IsTerm y) : IsTerm (x * y) := by
  obtain ⟨⟨c, i, rfl⟩, d, j, rfl⟩ := And.intro a b
  rw [← mul_assoc, mul_assoc (ofM c), gen_pow_mul, ← mul_assoc, ← map_mul, mul_assoc, ← pow_add]; exact isTerm ..

theorem IsTerm.inv (a : IsTerm x) : IsTerm x⁻¹ := by
  obtain ⟨c, i, rfl⟩ := a
  convert (isTerm (B := B) (algebraMap F M (param B) ^ i.1)⁻¹ (m * i)).mul (isTerm c⁻¹ 0) using 1
  rw [map_inv₀, map_pow, AlgHom.commutes, ← gen_pow, ← pow_mul, show n * i.1 = m * i + i from add_one_mul .., pow_add]
  simp [gen_ne_zero]

variable (B v) in
def sums (r : ℝ) : AddSubgroup B := .closure {x | IsTerm x ∧ absReducedNorm v x ≤ r}

theorem sums_mono (h : r ≤ s) : sums B v r ≤ sums B v s := AddSubgroup.closure_mono fun _ k => ⟨k.1, k.2.trans h⟩
theorem IsTerm.mem (a : IsTerm x) (h : absReducedNorm v x ≤ r) : x ∈ sums B v r := AddSubgroup.subset_closure ⟨a, h⟩
theorem one_mem_sums : 1 ∈ sums B v 1 := IsTerm.mem ⟨1, 0, by simp⟩ (by simp)

theorem mul_mem_sums (a : x ∈ sums B v r) (b : y ∈ sums B v s) : x * y ∈ sums B v (r * s) :=
  (AddSubgroup.closure_le ((sums B v _).comap (.mulRight y))).2 (fun x p =>
    (AddSubgroup.closure_le ((sums B v _).comap (.mulLeft x))).2 (fun y q => (p.1.mul q.1).mem <|
      (map_mul ..).trans_le (mul_le_mul p.2 q.2 (absReducedNorm_nonneg y) ((absReducedNorm_nonneg x).trans p.2))) b) a

end Cyclic

namespace Ramified

open Cyclic

variable (h : Ramified B v)
include h

theorem int_lt_iff {c : 𝓞 M} : absReducedNorm v (ofM (c : M) : B) < 1 ↔ c ∈ ideal v := by rw [absReducedNorm_apply, reducedNorm_ofSubfield_eq_norm, mem_iff h.pnorm]

theorem int_eq {c : 𝓞 M} (z : c ∉ ideal v) : absReducedNorm v (ofM (c : M) : B) = 1 := (absReducedNorm_int c).antisymm (not_lt.1 (h.int_lt_iff.not.2 z))

theorem exists_smul {c : M} (z : c ≠ 0) : ∃ (a : F) (d : 𝓞 M), d ∉ ideal v ∧ a • (d : M) = c := by
  have : Algebra.IsAlgebraic ℤ M := (IsFractionRing.comap_isAlgebraic_iff («K» := ℚ)).2 inferInstance
  obtain ⟨a, d, o, rfl⟩ : ∃ (a : F) (d : 𝓞 M), d ≠ 0 ∧ a • (d : M) = c := by
    obtain ⟨N, o, i⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) c).exists_integral_multiple
    exact ⟨(N : F)⁻¹, ⟨_, i⟩, fun e => smul_ne_zero o z (congrArg Subtype.val e), by
      show (N : F)⁻¹ • N • c = c; rw [← Int.cast_smul_eq_zsmul F, inv_smul_smul₀ (by simpa)]⟩
  obtain ⟨t, p, q⟩ := SetLike.not_le_iff_exists.1 (FractionalIdeal.not_inv_le_one_of_ne_bot («K» := F) v.ne_bot v.isPrime.ne_top)
  have s (b) (m : b ∈ v.asIdeal) : ∃ b' : 𝓞 F, (b' : F) = t * b := (FractionalIdeal.mem_one_iff _).1 <|
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)).1 p _ (FractionalIdeal.mem_coeIdeal_of_mem _ m)
  replace s (b) (m : b ∈ ideal v) : ∃ b' : 𝓞 M, (b' : M) = t • (b : M) := by
    induction m using Submodule.span_induction with
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b => exact a.elim fun a p => b.elim fun b q => ⟨a + b, by simp [p, q]⟩
    | smul a _ _ b => exact b.elim fun b q => ⟨a * b, by simp [q]⟩
    | mem _ m =>
      obtain ⟨b, m, rfl⟩ := m
      obtain ⟨b', e⟩ := s b m
      exact ⟨algebraMap _ _ b', (congrArg (algebraMap F M) e).trans ((map_mul ..).trans (Algebra.smul_def ..).symm)⟩
  by_contra! no
  have k (j : ℕ) : ∃ b : 𝓞 M, (b : M) = t ^ j • (d : M) := by
    induction j with
    | zero => exact ⟨d, by simp⟩
    | succ j e =>
      obtain ⟨b, e⟩ := e
      rw [pow_succ', mul_smul, ← e]
      exact s b (by_contra fun m => no (a / t ^ j) b m (by rw [e, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ (by rintro rfl; exact q (FractionalIdeal.zero_mem _)))]))
  have : IsIntegral (𝓞 M) (algebraMap F M t) := IsAlmostIntegral.isIntegral
    ⟨d, mem_nonZeroDivisors_of_ne_zero o, fun j => (k j).imp fun b e => e.trans (by simp [Algebra.smul_def, mul_comm])⟩
  exact q ((FractionalIdeal.mem_one_iff _).2 ⟨⟨t, (isIntegral_trans (R := ℤ) _ this).tower_bot_of_field⟩, rfl⟩)

theorem exists_zpow {c : M} (z : c ≠ 0) : ∃ k : ℤ, absReducedNorm v (ofM c : B) = (ℓ : ℝ) ^ (k * n) := by
  obtain ⟨a, d, u, rfl⟩ := h.exists_smul z
  refine (exists_norm_eq_zpow ((map_ne_zero (algebraMap F K)).2 (left_ne_zero_of_smul z))).imp fun k e => ?_
  rw [map_smul, Algebra.smul_def, map_mul, h.int_eq u, mul_one, absReducedNorm_algebraMap, abv_apply, e, h.pnorm, zpow_mul, zpow_natCast]

theorem absReducedNorm_gen : ∃ e : ℤˣ, absReducedNorm v (gen : B) = (ℓ : ℝ) ^ e.1 := by
  rw [(pow_left_inj₀ (absReducedNorm_nonneg (gen : B)) ((abv v).nonneg (Cyclic.param B)) n_ne_zero).1 (by rw [← map_pow, gen_pow, absReducedNorm_algebraMap])]
  exact h.param.elim (⟨1, by simpa using ·⟩) (⟨-1, by simpa using ·⟩)

theorem eq_of_terms {c d : M} {i j : Fin n} (z : c ≠ 0) (q : absReducedNorm v (ofM c * gen ^ i.1 : B) = absReducedNorm v (ofM d * gen ^ j.1 : B)) : i = j := by
  have l : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt
  obtain ⟨a, p⟩ := h.exists_zpow z
  obtain ⟨b, r⟩ := h.exists_zpow (c := d) (by rintro rfl; simp [z, gen_ne_zero] at q)
  obtain ⟨e, s⟩ := h.absReducedNorm_gen
  simp only [map_mul, map_pow, p, r, s] at q
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (one_pos.trans l).ne', zpow_right_inj₀ (one_pos.trans l) l.ne'] at q
  exact Fin.ext ((Nat.modEq_iff_dvd.2 (e.dvd_mul_left.1 ⟨a - b, by linear_combination -q⟩)).eq_of_lt_of_lt i.2 j.2)

theorem bound_sums : ∃ C, ∀ x ∈ sums B v 1, ‖Alg.coords (Alg.of K x)‖ ≤ C := by
  let f (x : B) := ‖Alg.coords (Alg.of K x)‖
  have add {x y C} (a : f x ≤ C) (b : f y ≤ C) : f (x + y) ≤ C := by
    simpa only [f, map_add] using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  have q (i : Fin n) : ∀ᶠ C in atTop, ∀ c, absReducedNorm v (ofM c * gen ^ i.1 : B) ≤ 1 → f (ofM c * gen ^ i.1) ≤ C := by
    obtain ⟨C, p, k⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun j => eventually_ge_atTop (f (ofM (RingOfIntegers.basis M j : M) * gen ^ i.1)))).exists
    replace k (d : 𝓞 M) : f (ofM (d : M) * gen ^ i.1) ≤ C := by
      induction (RingOfIntegers.basis M).mem_span d using Submodule.span_induction with
      | mem _ m => exact m.elim fun j e => e ▸ k j
      | zero => simpa [f]
      | add _ _ _ _ a b => simpa [add_mul] using add a b
      | smul z _ _ a => simpa only [f, map_zsmul, smul_mul_assoc] using (IsUltrametricDist.norm_zsmul_le _ z).trans a
    filter_upwards [eventually_ge_atTop (max 1 (1 / absReducedNorm v (gen ^ i.1 : B)) * C)] with _ l c o
    refine le_trans ?_ l
    obtain rfl | z := eq_or_ne c 0
    · simp only [f, map_zero, zero_mul, norm_zero]; positivity
    obtain ⟨a, d, u, rfl⟩ := h.exists_smul z
    rw [map_smul, Algebra.smul_def, map_mul, map_mul, h.int_eq u, mul_one, absReducedNorm_algebraMap, ← le_div_iff₀ (absReducedNorm_pos (pow_ne_zero _ gen_ne_zero))] at o
    simp only [f, map_smul, smul_mul_assoc, Alg.of_smul, norm_smul]
    exact mul_le_mul (le_max_iff.2 ((le_total _ _).imp id fun l => (le_self_pow₀ l n_ne_zero).trans o)) (k d) (norm_nonneg _) (by positivity)
  refine ((eventually_ge_atTop 0).and (eventually_all.2 q)).exists.imp fun C k x m => ?_
  induction m using AddSubgroup.closure_induction with
  | mem _ m => obtain ⟨⟨c, i, rfl⟩, l⟩ := m; exact k.2 i c l
  | zero => simpa using k.1
  | add _ _ _ _ a b => exact add a b
  | neg _ _ a => simpa using a

theorem le_of_mem {x} (m : x ∈ sums B v 1) : absReducedNorm v x ≤ 1 := not_lt.1 fun l => by
  obtain ⟨C, a⟩ := h.bound_sums
  obtain ⟨C, b⟩ := exists_absReducedNorm_le (B := B) (v := v) C
  obtain ⟨k, l⟩ := pow_unbounded_of_one_lt C l
  exact l.not_ge ((map_pow ..).ge.trans (b _ (a _ (k.rec (by simp [one_mem_sums]) fun k p => by simpa [pow_succ] using mul_mem_sums p m))))

theorem exists_leading {x : B} (z : x ≠ 0) : ∃ t s, IsTerm t ∧ absReducedNorm v t ≤ absReducedNorm v x ∧ absReducedNorm v (s : B) < absReducedNorm v t ∧ x - t ∈ sums B v (absReducedNorm v s) := by
  have q {x : B} (z : x ≠ 0) : ∃ t s, IsTerm t ∧ absReducedNorm v (s : B) < absReducedNorm v t ∧ x - t ∈ sums B v (absReducedNorm v s) := by
    obtain ⟨c, rfl⟩ := Cyclic.exists_sum x
    obtain ⟨i, p⟩ := Finite.exists_max fun i => absReducedNorm v (ofM (c i) * gen ^ i.1 : B)
    obtain ⟨j, o, q⟩ := (Finset.univ.erase i).exists_max_image (fun i => absReducedNorm v (ofM (c i) * gen ^ i.1 : B)) Finset.univ_nontrivial.erase_nonempty
    obtain ⟨k, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    refine ⟨_, _, isTerm (c i) i, (p j).lt_of_ne' fun e => Finset.ne_of_mem_erase o (h.eq_of_terms (fun e => ?_) e).symm, ?_⟩
    · simpa [e] using (absReducedNorm_pos z).trans_le (p k)
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]; exact sum_mem fun k m => (isTerm ..).mem (q k m)
  obtain ⟨t, s, a, l, m⟩ := q z
  have p := (absReducedNorm_nonneg s).trans_lt l
  have o : t ≠ 0 := by rintro rfl; simp at p
  obtain ⟨r, k⟩ : ∃ r, x⁻¹ * t ∈ sums B v r :=
    have ⟨t', _, a, l, m⟩ := q (mul_ne_zero (inv_ne_zero z) o)
    ⟨_, by simpa using add_mem (sums_mono l.le m) (a.mem le_rfl)⟩
  have y := mul_mem_sums (a.inv.mem le_rfl) m
  have u : absReducedNorm v t⁻¹ * absReducedNorm v s ∈ Set.Ico 0 1 := ⟨mul_nonneg (absReducedNorm_nonneg _) (absReducedNorm_nonneg _), by rwa [map_inv₀, inv_mul_lt_one₀ p]⟩
  generalize absReducedNorm v t⁻¹ * absReducedNorm v s = ρ at y u
  have (j : ℕ) : x⁻¹ * t ∈ sums B v (max 1 (ρ ^ j * r)) := by
    induction j with
    | zero => exact sums_mono (by simp) k
    | succ j k =>
      convert sub_mem (sums_mono (le_max_left _ (ρ ^ (j + 1) * r)) one_mem_sums) (sums_mono ?_ (mul_mem_sums y k)) using 1
      · simp [mul_sub, sub_mul, mul_assoc, z, o]
      · rw [mul_max_of_nonneg _ _ u.1, pow_succ', mul_assoc, mul_one]; exact max_le_max u.2.le le_rfl
  obtain ⟨j, e⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one u.1 u.2).mul_const r).eventually_le_const (u := 1) (by simp)).exists
  have := h.le_of_mem (sums_mono (max_le le_rfl e) (this j))
  exact ⟨t, s, a, by rwa [map_mul, map_inv₀, inv_mul_le_one₀ (absReducedNorm_pos z)] at this, l, m⟩

theorem mem_sums {x r} (l : absReducedNorm v x ≤ r) : x ∈ sums B v r := by
  obtain rfl | z := eq_or_ne x 0
  · exact zero_mem _
  obtain ⟨t, s, a, p, q, m⟩ := h.exists_leading z
  exact sums_mono (p.trans l) (by simpa using add_mem (sums_mono q.le m) (a.mem le_rfl))

theorem add_le {x y : B} {r} (a : absReducedNorm v x ≤ r) (b : absReducedNorm v y ≤ r) : absReducedNorm v (x + y) ≤ r := by
  wlog l : absReducedNorm v y ≤ absReducedNorm v x generalizing x y
  · exact add_comm x y ▸ this b a (not_le.1 l).le
  obtain rfl | z := eq_or_ne x 0
  · simpa
  rw [show x + y = x * (1 + x⁻¹ * y) by simp [mul_add, z], map_mul]
  exact (mul_le_of_le_one_right (absReducedNorm_nonneg _) (h.le_of_mem (add_mem one_mem_sums (h.mem_sums (by rwa [map_mul, map_inv₀, inv_mul_le_one₀ (absReducedNorm_pos z)]))))).trans a

theorem add_lt {x y : B} {r} (a : absReducedNorm v x < r) (b : absReducedNorm v y < r) : absReducedNorm v (x + y) < r := (h.add_le le_sup_left le_sup_right).trans_lt (max_lt a b)

theorem eq_of_lt {x y : B} (l : absReducedNorm v (x - y) < absReducedNorm v x) : absReducedNorm v y = absReducedNorm v x :=
  le_antisymm (by simpa using h.add_le le_rfl ((absReducedNorm_neg _).trans_le l.le)) (not_lt.1 fun k => by simpa using h.add_lt l k)

theorem exists_term {x : B} (z : x ≠ 0) : ∃ (c : M) (i : Fin n), absReducedNorm v (x - ofM c * gen ^ i.1) < absReducedNorm v x := by
  obtain ⟨_, s, ⟨c, i, rfl⟩, p, q, m⟩ := h.exists_leading z
  exact ⟨c, i, lt_of_le_of_lt (AddSubgroup.closure_induction (p := fun y _ => absReducedNorm v y ≤ absReducedNorm v s) (fun _ m => m.2) (by simp [absReducedNorm_nonneg])
    (fun _ _ _ _ => h.add_le) (by simp) m) (q.trans_le p)⟩

theorem tendsto : Tendsto (Alg.of (B := B) K) ((𝓝 0).comap (absReducedNorm v)) (𝓝 0) := by
  obtain ⟨C, k⟩ := h.bound_sums
  rw [Alg.coords.toHomeomorph.isEmbedding.tendsto_nhds_iff]
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  have c : 0 ≤ C := (norm_nonneg _).trans (k 0 (zero_mem _))
  obtain ⟨N, z, l⟩ := exists_nat_small {v} (ε := fun _ => ε / (C + 1)) fun _ => by positivity
  have o : algebraMap F B N ≠ 0 := (map_ne_zero _).2 (Nat.cast_ne_zero.2 z)
  filter_upwards [tendsto_comap.eventually_le_const (absReducedNorm_pos (v := v) o)] with x q
  obtain ⟨x, rfl⟩ := mul_left_surjective₀ o x
  rw [map_mul, mul_le_iff_le_one_right (absReducedNorm_pos o)] at q
  simp only [comp_apply, ContinuousLinearEquiv.coe_toHomeomorph, map_zero, dist_zero_right, ← Algebra.smul_def, Alg.of_smul, map_smul, norm_smul]
  rw [map_natCast]
  exact lt_of_le_of_lt (by grw [k x (h.mem_sums q)]; gcongr; simp) ((lt_div_iff₀ (by positivity)).1 (l v (by simp)))

end Ramified

end SteinbergForms
