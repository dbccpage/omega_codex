import Gln.GaussianModel.SteinbergForms.Leaf.RootsOfUnity
import Mathlib.FieldTheory.Perfect

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped NNReal Topology

@[ext] structure Tilted [SteinbergRankThree.Datum] : Type where
  seq : ℕ → ℂ_[ℓ]
  seq_succ (n) : seq (n + 1) ^ ℓ = seq n
variable [SteinbergRankThree.Datum]

namespace Curve
theorem prime : Nat.Prime ℓ := Fact.out
theorem ell_ne : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 prime.ne_zero
theorem two_le : (2 : ℝ) ≤ ℓ := mod_cast prime.two_le
theorem nnnorm_ell : ‖(ℓ : ℚ_[ℓ])‖₊ = pw 1 := by ext; simp [negPower_one]
theorem nnnorm_ell' : ‖(ℓ : ℂ_[ℓ])‖₊ = pw 1 := by rw [← map_natCast (algebraMap ℚ_[ℓ] ℂ_[ℓ]), nnnorm_algebraMap', nnnorm_ell]
theorem nnnorm_ell_zpow (i : ℤ) : ‖(ℓ : ℚ_[ℓ]) ^ i‖₊ = pw i := by rw [nnnorm_zpow, nnnorm_ell, ← NNReal.rpow_intCast, negPower_rpow, one_mul]
theorem exists_eq_negPower {c : ℝ≥0} (h : 0 < c) : ∃ v, c = pw v :=
  ⟨Real.logb (ℓ : ℝ)⁻¹ c, NNReal.eq (Real.rpow_logb (by simpa using prime.pos) (by simpa using prime.ne_one) (NNReal.coe_pos.2 h)).symm⟩

variable {A : Type*} [CommRing A] (v : Valuation A ℝ≥0) {x y z : A} {C M κ ε : ℝ≥0}
section
omit [SteinbergRankThree.Datum]
theorem val_nat (n : ℕ) : v n ≤ 1 := natCast_mem v.integer n
theorem val_trans (y) (a : v (x - y) ≤ C) (b : v (y - z) ≤ C) : v (x - z) ≤ C := by simpa using v.map_add_le a b
theorem val_le (y) (a : v (x - y) ≤ C) (b : v y ≤ C) : v x ≤ C := by simpa using v.map_add_le a b
theorem geometric (h : κ < 1) (C : ℝ≥0) : Tendsto (fun n : ℕ => κ ^ n * C) atTop (𝓝 0) := by
  simpa using (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h).mul_const C
theorem eventually_geometric (h : κ < 1) (C : ℝ≥0) (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, κ ^ n * C ≤ ε := (geometric h C).eventually_le_const e
theorem le_of_eps (h : ∀ ε > 0, M ≤ max C ε) : M ≤ C := le_of_forall_gt_imp_ge_of_dense fun ε e => (h ε e.pos).trans (max_le e.le le_rfl)
theorem le_of_pow (k : κ < 1) (h : ∀ n : ℕ, M ≤ max C (κ ^ n)) : M ≤ C := le_of_eps fun _ e =>
  have ⟨n, l⟩ := NNReal.exists_pow_lt_of_lt_one e k
  (h n).trans (max_le_max le_rfl l.le)
theorem squeeze {ι} {l : Filter ι} {f g : ι → ℝ≥0} (t : Tendsto g l (𝓝 0)) (h : ∀ i, f i ≤ g i) : Tendsto f l (𝓝 0) :=
  tendsto_const_nhds.squeeze t (fun _ => by simp) h
theorem max_pow (a b : ℝ≥0) (n : ℕ) : max a b ^ n = max (a ^ n) (b ^ n) := (pow_left_mono n).map_max
theorem val_pow_sub_pow (a : v x ≤ 1) (b : v y ≤ 1) (n : ℕ) : v (x ^ n - y ^ n) ≤ v (x - y) := by
  rw [← geom_sum₂_mul, map_mul]
  exact mul_le_of_le_one_left' (v.map_sum_le fun i _ => v.integer.mul_mem (v.integer.pow_mem a _) (v.integer.pow_mem b _))
end

theorem val_binomial (a : v x ≤ M) (b : v y ≤ M) : v ((x + y) ^ ℓ - (x ^ ℓ + y ^ ℓ)) ≤ v ℓ * (M ^ (ℓ - 1) * v y) := by
  rw [add_pow_prime_eq' prime, add_sub_cancel_left, map_mul]; gcongr
  refine v.map_sum_le fun k m => ?_
  have := Finset.mem_Ioo.1 m
  rw [show ℓ - k = ℓ - k - 1 + 1 by omega, show ℓ - 1 = k + (ℓ - k - 1) by omega]
  simp only [map_mul, map_pow, pow_add, pow_one, ← mul_assoc]
  refine (mul_le_of_le_one_right' (val_nat ..)).trans ?_; gcongr
theorem val_pow_sub (a : v x ≤ M) (b : v y ≤ M) : v (x ^ ℓ - y ^ ℓ) ≤ max (v ℓ * (M ^ (ℓ - 1) * v (x - y))) (v (x - y) ^ ℓ) :=
  val_le v ((x - y) ^ ℓ) (le_max_of_le_left (by simpa [sub_sub] using val_binomial v b (v.map_sub_le a b))) (by simp)
theorem val_pow_pow_sub (a : v x ≤ M) (b : v y ≤ M) (p : v ℓ ≤ κ) (k : κ ≤ 1) (h : v (x - y) ≤ κ * M) (n : ℕ) :
    v (x ^ ℓ ^ n - y ^ ℓ ^ n) ≤ κ ^ n * (κ * M ^ ℓ ^ n) := by
  induction n with
  | zero => simpa
  | succ n i =>
    simp only [pow_succ ℓ, pow_mul]
    refine (val_pow_sub v (M := M ^ ℓ ^ n) (by rw [map_pow]; gcongr) (by rw [map_pow]; gcongr)).trans (max_le ?_ ?_)
    · grw [i, p, ← pow_sub_one_mul prime.ne_zero (M ^ _)]; apply le_of_eq; ring
    · grw [i]; simp only [← mul_assoc, ← pow_succ]; rw [mul_pow, ← pow_mul]
      exact mul_le_mul' (pow_le_pow_of_le_one (by simp) k (by nlinarith [prime.two_le])) le_rfl
end Curve

namespace Tilted
open Curve
variable (a b : Tilted) (n : ℕ) {u : ℕ → ℂ_[ℓ]}

theorem seq_add_pow (m : ℕ) : a.seq (n + m) ^ ℓ ^ m = a.seq n := by
  induction m with
  | zero => simp
  | succ m i => rw [pow_succ', pow_mul, ← add_assoc, seq_succ, i]
theorem seq_pow_self : a.seq n ^ ℓ ^ n = a.seq 0 := by simpa using a.seq_add_pow 0 n

theorem exists_near {M : ℕ → ℝ≥0} (e : ∀ n m, M (n + m) ^ ℓ ^ m = M n) (b : ∀ n, ‖u n‖₊ ≤ M n) (h : ∀ n, ‖u (n + 1) ^ ℓ - u n‖₊ ≤ pw 1 * M n) :
    ∃ a : Tilted, ∀ n, ‖a.seq n - u n‖₊ ≤ pw 1 * M n := by
  have s (n m) : ‖u (n + (m + 1)) ^ ℓ ^ (m + 1) - u (n + m) ^ ℓ ^ m‖₊ ≤ pw 1 ^ m * (pw 1 * M n) := by
    rw [pow_succ', pow_mul, ← e n m]
    refine val_pow_pow_sub NormedField.valuation ?_ (b _) nnnorm_ell'.le (by simp) (h _) m
    rw [← e _ 1, map_pow, pow_one]; exact pow_le_pow_left' (b _) _
  have (n : ℕ) : CauchySeq fun m => u (n + m) ^ ℓ ^ m :=
    cauchySeq_of_le_geometric (pw 1) (pw 1 * M n) (by simp) fun m => by rw [dist_eq_norm', mul_comm]; exact_mod_cast s n m
  choose z t using fun n => cauchySeq_tendsto_of_complete (this n)
  refine ⟨⟨z, fun n => tendsto_nhds_unique ((t _).pow ℓ) (((tendsto_add_atTop_iff_nat 1).2 (t n)).congr fun m => ?_)⟩,
    fun n => le_of_tendsto' ((t n).sub_const _).nnnorm fun m => ?_⟩
  · rw [pow_succ, pow_mul, add_right_comm, add_assoc]
  · induction m with
    | zero => simp
    | succ m i => exact val_trans NormedField.valuation _ ((s n m).trans (mul_le_of_le_one_left' (pow_le_one' (by simp) _))) i
theorem exists_add : ∃ c : Tilted, ∀ n, ‖c.seq n - (a.seq n + b.seq n)‖₊ ≤ pw 1 * max ‖a.seq n‖₊ ‖b.seq n‖₊ := by
  refine exists_near (fun n m => by simp only [max_pow, ← nnnorm_pow, seq_add_pow]) (fun _ => IsUltrametricDist.nnnorm_add_le_max ..) fun n => ?_
  rw [← a.seq_succ n, ← b.seq_succ n, nnnorm_pow, nnnorm_pow, ← max_pow, ← pow_sub_one_mul prime.ne_zero (max ..), ← nnnorm_ell']
  exact (val_binomial NormedField.valuation (le_max_left ..) (le_max_right ..)).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_max_right ..)))

def small : AddSubgroup (ℕ → ℂ_[ℓ]) where
  carrier := {u | ∃ r < 1, ∀ᶠ n in atTop, ‖u n‖₊ ≤ r}
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by simp
  add_mem' := fun ⟨_, r, a⟩ ⟨_, s, b⟩ => ⟨_, max_lt r s, (a.and b).mono fun _ h => (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le_max h.1 h.2)⟩
theorem mul_small (h : u ∈ small) : a.seq * u ∈ small := by
  obtain ⟨r, l, h⟩ := h
  obtain ⟨s, p, q⟩ := exists_between l
  refine ⟨s, q, ?_⟩
  filter_upwards [h, (tendsto_pow_atTop_atTop_of_one_lt prime.one_lt).eventually (eventually_geometric ((div_lt_one p.pos).2 p) ‖a.seq 0‖₊ one_pos)] with n h k
  grw [Pi.mul_apply, nnnorm_mul, h]
  refine le_of_pow_le_pow_left₀ (pow_ne_zero n prime.ne_zero) p.pos.le ?_
  rwa [mul_pow, ← nnnorm_pow, seq_pow_self, ← div_le_one (pow_pos p.pos _), mul_div_assoc, ← div_pow, mul_comm]

instance instZero : Zero Tilted := ⟨0, fun _ => zero_pow prime.ne_zero⟩
instance instOne : One Tilted := ⟨1, fun _ => one_pow _⟩
instance instMul : Mul Tilted := ⟨fun a b => ⟨a.seq * b.seq, fun n => by simp [mul_pow, seq_succ]⟩⟩
instance instInv : Inv Tilted := ⟨fun a => ⟨a.seq⁻¹, fun n => by simp [seq_succ]⟩⟩
instance instAdd : Add Tilted := ⟨fun a b => (exists_add a b).choose⟩
instance instNeg : Neg Tilted := ⟨nsmulRec (ℓ - 1)⟩
@[simp] theorem seq_zero : (0 : Tilted).seq = 0 := rfl
@[simp] theorem seq_one : (1 : Tilted).seq = 1 := rfl
@[simp] theorem seq_mul : (a * b).seq = a.seq * b.seq := rfl
@[simp] theorem seq_inv : a⁻¹.seq = a.seq⁻¹ := rfl
theorem seq_add : ‖(a + b).seq n - (a.seq n + b.seq n)‖₊ ≤ pw 1 * max ‖a.seq n‖₊ ‖b.seq n‖₊ := (exists_add a b).choose_spec n
@[simp] theorem seq_eq_zero : a.seq n = 0 ↔ a = 0 := by
  have (m : ℕ) : a.seq 0 = 0 ↔ a.seq m = 0 := by rw [← a.seq_pow_self m, pow_eq_zero_iff (pow_ne_zero _ prime.ne_zero)]
  exact ⟨fun h => Tilted.ext (funext fun m => (this m).1 ((this n).2 h)), fun h => h ▸ rfl⟩

theorem eq_of_small {a b : Tilted} (h : (a.seq : _ ⧸ small) = b.seq) : a = b := by
  wlog o : b ≠ 0 generalizing a b
  · by_cases z : a = 0
    · rw [z, not_not.1 o]
    · exact (this h.symm z).symm
  obtain ⟨r, l, h⟩ := mul_small b⁻¹ (QuotientAddGroup.eq_iff_sub_mem.1 h)
  have k : max r (pw 1) < 1 := by simpa
  ext n
  suffices ‖(b⁻¹ * a).seq n - 1‖₊ ≤ 0 from (eq_of_inv_mul_eq_one (by simpa [sub_eq_zero] using this)).symm
  refine ge_of_tendsto (geometric k (max r (pw 1))) (((tendsto_add_atTop_nat n).eventually h).mono fun m h => ?_)
  have h : ‖(b⁻¹ * a).seq (n + m) - 1‖₊ ≤ r := by simpa [mul_sub, o, add_comm] using h
  have := val_pow_pow_sub NormedField.valuation (val_le _ 1 (h.trans l.le) (by simp)) (y := 1) (by simp) (le_max_of_le_right nnnorm_ell'.le) k.le
    (h.trans (by simp)) m
  rwa [seq_add_pow, one_pow, one_pow, mul_one] at this
theorem ell_small : ℓ • a.seq ∈ small := by
  rw [nsmul_eq_mul, mul_comm]; exact a.mul_small ⟨pw 1, by simp, .of_forall fun _ => nnnorm_ell'.le⟩
theorem add_small : (a + b).seq - (a.seq + b.seq) ∈ small := by
  obtain ⟨r, p, h⟩ := a.ell_small
  obtain ⟨s, q, k⟩ := b.ell_small
  refine ⟨_, max_lt p q, (h.and k).mono fun n h => (seq_add a b n).trans ?_⟩
  rw [mul_max, ← nnnorm_ell']; exact max_le_max (by simpa using h.1) (by simpa using h.2)
theorem mk_add : ((a + b).seq : _ ⧸ small) = (a.seq : _ ⧸ small) + (b.seq : _ ⧸ small) := QuotientAddGroup.eq_iff_sub_mem.2 (add_small a b)

instance instField : Field Tilted := .ofMinimalAxioms _ (fun a b c => eq_of_small (by simp [mk_add, add_assoc])) (fun a => eq_of_small (by simp [mk_add]))
  (fun a => eq_of_small (by
    have (n : ℕ) : ((nsmulRec n a).seq : _ ⧸ small) = n • (a.seq : _ ⧸ small) := by induction n <;> simp [nsmulRec, mk_add, succ_nsmul, *]
    refine (this (ℓ - 1 + 1)).trans ?_
    rw [Nat.sub_add_cancel prime.pos]; exact (QuotientAddGroup.eq_zero_iff _).2 a.ell_small))
  (fun _ _ _ => Tilted.ext (mul_assoc ..)) (fun _ _ => Tilted.ext (mul_comm ..)) (fun _ => Tilted.ext (one_mul _))
  (fun a h => by ext; simp [h]) (by ext; simp)
  (fun a b c => eq_of_small (by
    rw [mk_add]; refine QuotientAddGroup.eq_iff_sub_mem.2 ?_
    simpa only [mul_sub, mul_add, seq_mul] using a.mul_small (add_small b c)))
  ⟨0, 1, fun h => by simpa using congr(($h).seq 0)⟩

def level : Tilted →*₀ ℂ_[ℓ] := ⟨⟨(·.seq n), rfl⟩, rfl, fun _ _ => rfl⟩
@[simp] theorem seq_pow (k : ℕ) : (a ^ k).seq n = a.seq n ^ k := map_pow (level n) a k
theorem seq_add_le : ‖(a + b).seq n‖₊ ≤ max ‖a.seq n‖₊ ‖b.seq n‖₊ :=
  val_le NormedField.valuation _ ((seq_add a b n).trans (mul_le_of_le_one_left' (by simp))) (IsUltrametricDist.nnnorm_add_le_max ..)
instance : NormedField Tilted := AbsoluteValue.toNormedField
  { toFun a := ‖a.seq 0‖
    map_mul' := by simp
    nonneg' := by simp
    eq_zero' := by simp
    add_le' a b := (seq_add_le a b 0).trans (max_le le_self_add le_add_self) }
instance : IsUltrametricDist Tilted := IsUltrametricDist.isUltrametricDist_of_forall_nnnorm_add_le_max_nnnorm fun a b => seq_add_le a b 0
instance : CharP Tilted ℓ := (CharP.charP_iff_prime_eq_zero prime).2 <| eq_of_small <| by
  have (n : ℕ) : ((n : Tilted).seq : _ ⧸ small) = n • ((1 : Tilted).seq : _ ⧸ small) := by induction n <;> simp [mk_add, succ_nsmul, *]
  rw [this]; exact (QuotientAddGroup.eq_zero_iff _).2 (ell_small 1)

def root : Tilted := ⟨fun m => a.seq (n + m), fun _ => a.seq_succ _⟩
@[simp] theorem root_pow : a.root n ^ ℓ ^ n = a := by ext m; rw [seq_pow, ← a.seq_add_pow m n, add_comm]; rfl
theorem exists_root : ∃ b, b ^ ℓ = a := ⟨_, by simpa using a.root_pow 1⟩
instance : PerfectRing Tilted ℓ := .ofSurjective _ _ exists_root

theorem nnnorm_seq : ‖a.seq n‖₊ ^ ℓ ^ n = ‖a‖₊ := by rw [← nnnorm_pow, seq_pow_self]; rfl
theorem seq_le_iff {r : ℝ≥0} : ‖a.seq n‖₊ ≤ r ↔ ‖a‖₊ ≤ r ^ ℓ ^ n := by
  rw [← a.nnnorm_seq n, pow_le_pow_iff_left₀ (by simp) (by simp) (pow_ne_zero _ prime.ne_zero)]
theorem seq_le_one {a : Tilted} (h : ‖a‖₊ ≤ 1) : ‖a.seq n‖₊ ≤ 1 := by rwa [seq_le_iff, one_pow]
theorem seq_sub {a b : Tilted} (h : ‖a‖₊ ≤ 1) (k : ‖b‖₊ ≤ 1) : ‖a.seq n - b.seq n - (a - b).seq n‖₊ ≤ pw 1 := by
  have := (seq_add b (a - b) n).trans (mul_le_of_le_one_right' (max_le (seq_le_one n k) (seq_le_one n (NormedField.valuation.map_sub_le h k))))
  rwa [add_sub_cancel, ← sub_sub] at this
theorem seq_sub_le_iff {a b : Tilted} (h : ‖a‖₊ ≤ 1) (k : ‖b‖₊ ≤ 1) {r} (l : pw 1 ≤ r) : ‖a.seq n - b.seq n‖₊ ≤ r ↔ ‖a - b‖₊ ≤ r ^ ℓ ^ n := by
  have := (seq_sub n h k).trans l
  rw [← seq_le_iff]; exact ⟨val_le NormedField.valuation _ (by rwa [Valuation.map_sub_swap]), val_le NormedField.valuation _ this⟩
theorem tendsto_of_seq {x : ℕ → Tilted} {a : Tilted} (h : ∀ n, ‖x n‖₊ ≤ 1) (k : ∀ n, ‖a.seq n - (x n).seq n‖₊ ≤ pw 1) : Tendsto x atTop (𝓝 a) := by
  have : ‖a‖₊ ≤ 1 := val_le NormedField.valuation (x := a.seq 0) _ ((k 0).trans (negPower_le_one.2 zero_le_one)) (seq_le_one 0 (h 0))
  rw [tendsto_iff_dist_tendsto_zero]; simp only [dist_eq_norm']
  simpa using NNReal.tendsto_coe.2 (squeeze ((geometric (powNeg_lt_one_iff.2 one_pos) 1).comp (tendsto_pow_atTop_atTop_of_one_lt prime.one_lt))
    fun n => ((seq_sub_le_iff n this (h n) le_rfl).1 (k n)).trans (mul_one _).ge)
instance instCompleteSpace : CompleteSpace Tilted := Metric.complete_of_convergent_controlled_sequences (fun n => (pw 1 ^ ℓ ^ n : ℝ≥0)) (fun _ => pow_pos (negPower_pos 1) _) fun x h => by
  have h (n m) (l : n ≤ m) : ‖x m - x n‖₊ ≤ pw 1 ^ ℓ ^ n := by have := (h n m n l le_rfl).le; rwa [dist_eq_norm] at this
  have b (n) : ‖x n - x 0‖₊ ≤ 1 := (h 0 n n.zero_le).trans (by simp)
  obtain ⟨a, k⟩ := exists_near (u := fun n => (x n - x 0).seq n) (M := 1) (by simp) (fun n => seq_le_one n (b n)) fun n => by
    simpa [seq_succ, seq_sub_le_iff n (b _) (b _) le_rfl] using h n (n + 1) (by simp)
  exact ⟨a + x 0, by simpa using (tendsto_of_seq b (by simpa using k)).add_const (x 0)⟩
end Tilted

def untilt : Tilted →*₀ ℂ_[ℓ] := Tilted.level 0
theorem untilt_apply (a) : untilt a = a.seq 0 := rfl
@[simp] theorem nnnorm_untilt (a) : ‖untilt a‖₊ = ‖a‖₊ := (rfl)
theorem untilt_surjective : Function.Surjective untilt := fun x => by
  choose r h using fun x : ℂ_[ℓ] => IsAlgClosed.exists_pow_nat_eq x Curve.prime.pos
  exact ⟨⟨fun n => r^[n] x, fun n => by rw [Function.iterate_succ_apply', h]⟩, rfl⟩
theorem untilt_add (a b) : ‖untilt (a + b) - (untilt a + untilt b)‖₊ ≤ pw 1 * max ‖a‖₊ ‖b‖₊ := Tilted.seq_add a b 0
attribute [irreducible] untilt

end SteinbergForms.Leaf
