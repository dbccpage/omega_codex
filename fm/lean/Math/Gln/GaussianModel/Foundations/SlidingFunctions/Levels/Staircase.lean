import Gln.GaussianModel.Foundations.SlidingFunctions.Levels.Pairings
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Styles

noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function Matrix
open Motives.Arithmetic (numeral numeral_modEq)
variable {L : Lin} [World L] {ℓ r s j n t : ℕ} (R : Digits L ℓ) {γ : Gate Digit (Fin ℓ)} {J J' : ℕ → ℕ}

def stairs (r s n : ℕ) (J : ℕ → ℕ) : Digit → ℕ
  | .inl (r', i, a) => if r' = r ∧ i < s ∧ a < n then a + 1 - J i else 0
  | .inr _ => 0

def stair (r s n : ℕ) (J : ℕ → ℕ) : Digit →₀ ℝ := .onFinset (block r s 0 n) (stairs r s n J ·) <| by
  rintro (⟨_, _, _⟩ | _) <;> simp only [ne_eq, Nat.cast_eq_zero] <;> simp +contextual [stairs]

theorem stair_apply (i) : stair r s n J i = stairs r s n J i := rfl

abbrev full (s j n : ℕ) : L.SubspaceFlag := R.q (stair 1 s n fun _ => j)

abbrev short (s j n b : ℕ) : L.SubspaceFlag := R.q (stair 1 s n fun i => if i = b then j + 1 else j)

abbrev low (r s j n : ℕ) : L.SubspaceFlag := R.q (ones (block r s j n))

theorem centred_q {c : Digit →₀ ℝ} {S : Set Digit} (h : ↑c.support ⊆ S) : Centred (R.site '' S) (R.q c) :=
  Centred.mono ⟨R.on_q c, R.mean_q c⟩ (image_mono h)

theorem centred_stair : Centred (R.site '' block r s 0 n) (R.q (stair r s n J)) := centred_q R (Finset.coe_subset.2 Finsupp.support_onFinset_subset)

theorem stair_succ : stair r s n (fun _ => j) = stair r s n (fun _ => j + 1) + ones (block r s j n) := by
  ext (⟨_, _, _⟩ | _) <;> simp only [Finsupp.add_apply, stair_apply, ones_apply] <;> norm_cast <;> simp [stairs]; grind

theorem sum_stair : ones (block 1 s j n) + ∑ b : Fin s, stair 1 s n (fun i => if i = b then j + 1 else j) = (s : ℝ) • stair 1 s n fun _ => j := by
  ext (⟨r, i, a⟩ | _)
  swap; · simp [stair_apply, stairs]
  have (b : ℕ) : stair 1 s n (fun i => if i = b then j + 1 else j) (.inl (r, i, a)) =
      stair 1 s n (fun _ => j) (.inl (r, i, a)) - if i = b then ones (block 1 s j n) (.inl (r, i, a)) else 0 := by
    simp only [stair_apply, ones_apply, eq_sub_iff_add_eq]; norm_cast; simp [stairs]; grind
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply,
    Fin.sum_univ_eq_sum_range fun b => stair 1 s n (fun i => if i = b then j + 1 else j) (.inl (r, i, a))]
  by_cases h : i < s <;> simp [this, h]

theorem gate_smul_q_of_nat_levels {c c' : Digit →₀ ℝ} (f f' : Digit → ℕ) (e : ∀ i, c i = f i) (e' : ∀ i, c' i = f' i)
    (h : ∀ k x y, EqOn (pull γ x) (pull γ y) {i | k < f i} ↔ EqOn x y {i | k < f' i}) : R.gate γ • R.q c = R.q c' := R.gate_q fun τ x y => by
  simp only [e, e', ← Nat.ceil_le]
  cases ⌈τ⌉₊; · simp
  exact Iff.trans (by simp [pull, Nat.succ_le_iff]) (h ..)

variable [Fact ℓ.Prime] {x y : State ℓ}

def diff (r n i : ℕ) (x y : State ℓ) : ZMod (ℓ ^ n) := number r n i x - number r n i y

theorem diff_eq (i : Fin s) : diff r n i x y = (register ℓ r s n).read x i - (register ℓ r s n).read y i := rfl

theorem pow_mul_diff {i} : ℓ ^ t * diff r n i x y = 0 ↔ ∀ a, t ≤ a → a < n → x (.inl (r, i, a)) = y (.inl (r, i, a)) := by
  obtain l | l := le_total n t
  · exact iff_of_true (mul_eq_zero_of_left (pow_eq_zero_of_le l (by rw [← Nat.cast_pow, ZMod.natCast_self])) _) (by omega)
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  rw [diff, mul_sub, sub_eq_zero, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, pow_add,
    Nat.ModEq.mul_left_cancel_iff' (NeZero.ne _), number, number, numeral_modEq]
  exact ⟨fun h k l _ => Nat.add_sub_cancel' l ▸ h (k - t) (by omega), fun h k _ => h _ (by omega) (by omega)⟩

theorem eqOn_low : EqOn x y (block r s j n) ↔ ∀ i : Fin s, ℓ ^ j * diff r n i x y = 0 := by simp only [pow_mul_diff, eqOn_block]

theorem eqOn_stairs : EqOn x y {d | t < stairs r s n J d} ↔ ∀ i : Fin s, ℓ ^ (t + J i) * diff r n i x y = 0 := by
  simp only [pow_mul_diff]
  refine ⟨fun h i a _ _ => h (by grind [stairs]), ?_⟩
  rintro h (⟨r', i, a⟩ | _) (l : t < _)
  · obtain ⟨rfl, e⟩ : r' = r ∧ i < s := by grind [stairs]
    apply h ⟨i, e⟩ <;> grind [stairs]
  · cases l

variable (ℓ s) in
abbrev congruent : Subgroup (GL (Fin s) ℤ_[ℓ]) := ((PadicInt.toZModPow 1).mapMatrix.toMonoidHom.comp (Units.coeHom _)).ker

theorem diff_linear (g : GL (Fin s) ℤ_[ℓ]) (i : Fin s) :
    diff r n i (pull (linear r n g) x) (pull (linear r n g) y) = ∑ k, PadicInt.toZModPow n (g⁻¹.1 i k) * diff r n k x y := by
  simp [-coe_units_inv, diff_eq, read_linear, mulVec, dotProduct, mul_sub]

theorem linear_iff (H : Subgroup (GL (Fin s) ℤ_[ℓ])) (P : State ℓ → State ℓ → Prop)
    (h : ∀ g ∈ H, ∀ x y, P x y → P (pull (linear r n g) x) (pull (linear r n g) y)) {g} (m : g ∈ H) (x y) :
    P (pull (linear r n g) x) (pull (linear r n g) y) ↔ P x y := ⟨fun e => by simpa using h g⁻¹ (inv_mem m) _ _ e, h g m x y⟩

theorem linear_low_iff (g : GL (Fin s) ℤ_[ℓ]) (x y) :
    (∀ i : Fin s, ℓ ^ t * diff r n i (pull (linear r n g) x) (pull (linear r n g) y) = 0) ↔ ∀ i : Fin s, ℓ ^ t * diff r n i x y = 0 :=
  linear_iff ⊤ (fun x y => ∀ i : Fin s, ℓ ^ t * diff r n i x y = 0)
    (fun g _ x y h i => by simp [diff_linear, Finset.mul_sum, mul_left_comm (_ ^ t), h]) trivial x y

@[simp] theorem linear_low (g : GL (Fin s) ℤ_[ℓ]) : R.gate (linear r n g) • low R r s j n = low R r s j n := by
  rw [low, ← R.flag_digits, R.digits_lemma1 (.digits _)]
  exact R.flag_congr fun x y => by simp only [restrict_eq_iff_eqOn, eqOn_low, linear_low_iff]

@[simp] theorem linear_full (g : GL (Fin s) ℤ_[ℓ]) : R.gate (linear 1 n g) • full R s j n = full R s j n :=
  gate_smul_q_of_nat_levels R _ _ stair_apply stair_apply fun k x y => by simp only [eqOn_stairs, linear_low_iff]

theorem linear_short {g} (m : g ∈ congruent ℓ s) (b) : R.gate (linear 1 n g) • short R s j n b = short R s j n b := by
  refine gate_smul_q_of_nat_levels R _ _ stair_apply stair_apply fun t => linear_iff _ (EqOn · · _) (fun g m x y => ?_) m
  simp only [eqOn_stairs, diff_linear, Finset.mul_sum]
  refine fun h i => Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨c, e⟩ : (ℓ : ℤ_[ℓ]) ^ 1 ∣ g⁻¹.1 i k - if i = k then 1 else 0 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
    have : (PadicInt.toZModPow 1).mapMatrix g⁻¹.1 = 1 := inv_mem m
    exact (Matrix.ext_iff.2 this i k).trans (by simp [Matrix.one_apply])
  have : ℓ ^ ((t + if i = b then j + 1 else j) + 1) * diff 1 n k x y = 0 :=
    zero_dvd_iff.1 (h k ▸ mul_dvd_mul_right (pow_dvd_pow _ (by split_ifs <;> omega)) _)
  rw [eq_add_of_sub_eq e, map_add, map_mul, map_pow, map_natCast]
  obtain rfl | d := eq_or_ne i k
  · simp only [↓reduceIte, map_one]; linear_combination PadicInt.toZModPow n c * this + h i
  · simp only [d, ↓reduceIte, map_zero]; linear_combination PadicInt.toZModPow n c * this

def spare (j n : ℕ) (x : State ℓ) : ℕ := ((register ℓ 2 1 n).read x 0).val % ℓ ^ (n - j)

theorem register_off_spare_digits : (register ℓ 1 s n).Off (spare j n) := (off_register (r' := 2) (by simp)).comp fun v : Fin 1 → ZMod (ℓ ^ n) => (v 0).val % _

theorem pow_mul_spare (l : j ≤ t) : (ℓ ^ t * spare j n x : ZMod (ℓ ^ n)) = ℓ ^ t * (register ℓ 2 1 n).read x 0 := by
  rw [← ZMod.natCast_zmod_val ((register ℓ 2 1 n).read x 0), ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact ((Nat.mod_modEq ..).mul_left' _).of_dvd (by rw [← pow_add]; exact pow_dvd_pow _ (by omega))

def test (j n : ℕ) : AddChar (Fin s → ℤ_[ℓ]) (Gate Digit (Fin ℓ)) :=
  ((register ℓ 1 s n).push (register_off_spare_digits (j := j))).compAddMonoidHom (residue n)

theorem pull_test (e : Fin s → ℤ_[ℓ]) (x) : pull (test j n e) x = ((register ℓ 1 s n).add _ ((register_off_spare_digits (j := j)).comp (· • residue n e))).1 x := by
  rw [pull, test, AddChar.compAddMonoidHom_apply, Boxes.Register.push_inv]

theorem read_test (e : Fin s → ℤ_[ℓ]) (x) :
    (register ℓ 1 s n).read (pull (test j n e) x) = (register ℓ 1 s n).read x + spare j n x • residue n e := by
  rw [pull_test, Boxes.Register.read_add]

theorem test_apply (e : Fin s → ℤ_[ℓ]) (x) {i} (h : i ∉ block 1 s 0 n) : pull (test j n e) x i = x i := by
  rw [pull_test]; exact Boxes.Register.add_apply _ _ _ _ h

theorem linear_mul_test (g : GL (Fin s) ℤ_[ℓ]) (e) : linear 1 n g * test j n e = test j n (g.1 *ᵥ e) * linear 1 n g :=
  gate_ext fun x => (register ℓ 1 s n).ext (by
    simp only [pull_mul, read_test, read_linear, mulVec_add, mulVec_smul, ← residue_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec,
      (register_off_spare_digits (s := s)).eq fun _ => linear_apply g x]) fun i h => by simp only [pull_mul, test_apply _ _ h, linear_apply _ _ h]

theorem diff_test (l : j ≤ t) (e : Fin s → ℤ_[ℓ]) (i : Fin s) :
    ℓ ^ t * diff 1 n i (pull (test j n e) x) (pull (test j n e) y) = ℓ ^ t * diff 1 n i x y + ℓ ^ t * diff 2 n 0 x y * residue n e i := by
  rw [show diff 2 n 0 x y = _ from diff_eq (0 : Fin 1)]
  simp only [diff_eq, read_test, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul _ (residue n e i)]
  linear_combination residue n e i * (pow_mul_spare (x := x) (n := n) l - pow_mul_spare (x := y) (n := n) l)

theorem diff_test_spare (e : Fin s → ℤ_[ℓ]) : diff 2 n 0 (pull (test j n e) x) (pull (test j n e) y) = diff 2 n 0 x y := by
  simp [diff, number, test_apply]

theorem gate_smul_q_stair_add {a a' : ℕ} (h : ∀ t x y,
    (∀ i : Fin s, ℓ ^ (t + J i) * diff 1 n i (pull γ x) (pull γ y) = 0) ∧ ℓ ^ (t + a) * diff 2 n 0 (pull γ x) (pull γ y) = 0 ↔
      (∀ i : Fin s, ℓ ^ (t + J' i) * diff 1 n i x y = 0) ∧ ℓ ^ (t + a') * diff 2 n 0 x y = 0) :
    R.gate γ • (R.q (stair 1 s n J) + R.q (stair 2 1 n fun _ => a)) = R.q (stair 1 s n J') + R.q (stair 2 1 n fun _ => a') := by
  rw [← R.q_add, ← R.q_add]
  refine gate_smul_q_of_nat_levels R (stairs 1 s n J + stairs 2 1 n fun _ => a) (stairs 1 s n J' + stairs 2 1 n fun _ => a') (by simp [stair_apply])
    (by simp [stair_apply]) fun t x y => ?_
  have (J J' : ℕ → ℕ) : {i | t < (stairs 1 s n J + stairs 2 1 n J') i} = {i | t < stairs 1 s n J i} ∪ {i | t < stairs 2 1 n J' i} := by
    ext (⟨_, _, _⟩ | _) <;> simp [stairs]; grind
  simpa only [this, eqOn_union, eqOn_stairs, Fin.forall_fin_one, Fin.val_zero] using h t x y

structure Inner (s n : ℕ) (y : L.SubspaceFlag) : Prop extends Centred (R.site '' block 1 s 0 n) y where
  fix {δ} : (∀ x, (register ℓ 1 s n).read (pull δ x) = (register ℓ 1 s n).read x) → R.gate δ • y = y

variable {R} {y y' : L.SubspaceFlag} {d : L.SubspaceFlag → L.SubspaceFlag → ℝ} {Φ : L.SubspaceFlag → L.SubspaceFlag → L.SubspaceFlag → ℝ}

theorem Inner.linear (h : Inner R s n y) (g : GL (Fin s) ℤ_[ℓ]) : Inner R s n (R.gate (linear 1 n g) • y) :=
  ⟨⟨h.on.aut (R.on_gate (linear_on g)), by simp [h.mean]⟩, fun {δ} e => by
    simpa [mul_smul, inv_smul_eq_iff] using h.fix (δ := (SlidingFunctions.linear 1 n g)⁻¹ * δ * SlidingFunctions.linear 1 n g) fun x => by
      rw [pull_mul, pull_mul, read_linear, e, ← read_linear, pull_pull_inv]⟩

theorem Pairs.short_le_single (h : Pairs d Φ) (a : Inner R s n y) (a' : Inner R s n y') (b : Fin s) {c : ℤ_[ℓ]} (u : IsUnit c) :
    Φ y y' (full R s j n) - Φ y y' (short R s j n b) ≤
      (d (R.gate (test j n (Pi.single b c)) • y) y + d (R.gate (test j n (Pi.single b c)) • y') y') / 2 * √(n - j : ℕ) := by
  obtain ⟨c', inv⟩ := (u.map (PadicInt.toZModPow n)).exists_left_inv
  let δ := (register ℓ 2 1 n).move fun x _ => -(c' * (register ℓ 1 s n).read x b)
  have one (x) : (register ℓ 1 s n).read (pull δ x) = _ := (off_register (by simp)).move ..
  have two (x) : (register ℓ 2 1 n).read (pull δ x) = _ :=
    Boxes.Register.read_move ((off_register (r' := 1) (by simp)).comp fun (v : Fin s → ZMod (ℓ ^ n)) _ => -(c' * v b)) x
  have out (J) := (centred_stair R (r := 2) (s := 1) (n := n) (J := J)).mono
    (R.disjoint_sites (Finset.disjoint_coe.2 (disjoint_block (r' := 1) (s' := s) (j' := 0) (n' := n) (by simp)))).subset_compl_right
  refine (h.sub_le (u := R.q (stair 2 1 n fun _ => j + 1)) (u' := R.q (stair 2 1 n fun _ => j)) (γ := R.gate (test j n (Pi.single b c))) a.1 a'.1
    (by simp [centred_stair, R.neutral_q]) (by simp [out, R.neutral_q]) ?_ ?_ (a.fix one) (a'.fix one)).trans_eq ?_
  · refine gate_smul_q_stair_add R fun t x y => ?_
    simp +contextual [diff_test, diff_test_spare]
  · rw [smul_smul, ← map_mul]
    refine gate_smul_q_stair_add R fun t x y => ?_
    have one (i : Fin s) : diff 1 n i (pull δ x) (pull δ y) = diff 1 n i x y := by simp only [diff_eq, one]
    have two : diff 2 n (0 : Fin 1) (pull δ x) (pull δ y) = diff 2 n (0 : Fin 1) x y - c' * diff 1 n b x y := by
      simp only [diff_eq, two, Pi.add_apply]; ring
    have split (P : Fin s → Prop) (Q) : (∀ a, P a) ∧ Q ↔ (∀ a ≠ b, P a) ∧ P b ∧ Q := by clear * -; grind
    rw [split, Iff.comm, split, Iff.comm]
    simp only [pull_mul, diff_test (Nat.le_add_left j t), diff_test_spare, one, show diff 2 n 0 _ _ = _ from two, residue_apply, Fin.val_zero,
      Pi.single_eq_same, ↓reduceIte]
    refine and_congr (forall₂_congr fun i n => by simp [n, Fin.val_inj]) ?_
    rw [sub_eq_zero.1 (show _ + _ - ℓ ^ (t + j) * diff 2 n 0 x y * PadicInt.toZModPow n c = 0 by
      linear_combination (-(ℓ ^ (t + j) * diff 1 n b x y)) * inv :
        ℓ ^ (t + j) * diff 1 n b x y + ℓ ^ (t + j) * (diff 2 n 0 x y - c' * diff 1 n b x y) * PadicInt.toZModPow n c - _ = 0),
      (u.map (PadicInt.toZModPow n)).mul_left_eq_zero, and_comm]
    refine and_congr_left fun e => ⟨fun k => ?_, fun k => by linear_combination ℓ * e - c' * k⟩
    linear_combination PadicInt.toZModPow n c * (ℓ * e - k) - ℓ ^ (t + j + 1) * diff 1 n b x y * inv
  · rw [d2_comm, ← R.q_add, ← R.q_add, R.d2_q, add_sub_add_left_eq_sub, stair_succ, add_sub_cancel_left, R.norm_ones, card_block, one_mul]

theorem Pairs.short_le (h : Pairs d Φ) (a : Inner R s n y) (a' : Inner R s n y') (k : ∀ (τ : Aut L) y z, d (τ • y) (τ • z) = d y z)
    (g : GL (Fin s) ℤ_[ℓ]) (b : Fin s) {c : ℤ_[ℓ]} (u : IsUnit c) :
    Φ y y' (full R s j n) - Φ y y' (R.gate (linear 1 n g) • short R s j n b) ≤
      (d (R.gate (test j n (c • g.1.col b)) • y) y + d (R.gate (test j n (c • g.1.col b)) • y') y') / 2 * √(n - j : ℕ) := by
  have := h.short_le_single (j := j) (a.linear g⁻¹) (a'.linear g⁻¹) b u
  have e (y : L.SubspaceFlag) : d (R.gate (test j n (Pi.single b c)) • R.gate (linear 1 n g⁻¹) • y) (R.gate (linear 1 n g⁻¹) • y) =
      d (R.gate (test j n (c • g.1.col b)) • y) y := by
    rw [← k (R.gate (linear 1 n g)), smul_smul, ← map_mul, linear_mul_test]; simp [mul_smul]
  rw [e, e, ← h.aut (R.gate (linear 1 n g)), ← h.aut (R.gate (linear 1 n g)) _ _ (short ..)] at this
  simpa using this

variable (R) in
theorem Pairs.low_le (h : Pairs d Φ) (g : GL (Fin s) ℤ_[ℓ]) (y y') :
    Φ y y' (low R 1 s j n) ≤ ∑ b : Fin s, (Φ y y' (full R s j n) - Φ y y' (R.gate (linear 1 n g) • short R s j n b)) := by
  let F c := Φ y y' (R.gate (linear 1 n g) • R.q c)
  have add (c c') : F c + F c' ≤ F (c + c') := by
    simp only [F, R.q_add, aut_add]; exact h.le_add _ _ ((in_neutral_aut _).2 (R.neutral_q c)) ((in_neutral_aut _).2 (R.neutral_q c'))
  have sum := Finset.le_sum_of_subadditive (-F ·) (by simp [F, h.zero_right]) (fun c c' => by linarith [add c c'])
    .univ fun b : Fin s => stair 1 s n fun i => if i = b then j + 1 else j
  have := (add _ _).trans_eq (congrArg F (sum_stair (s := s) (j := j) (n := n)))
  simp only [F, R.q_smul _ s.cast_nonneg, aut_smul, h.smul _ _ _ s.cast_nonneg, linear_low, linear_full, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this sum ⊢
  linarith

theorem exists_basis (M : Coefs ℓ) : ∃ g : GL (Fin M.s) ℤ_[ℓ], ∀ b, ∃ σ, (M.act σ * g.1).col b = M.f := by
  obtain ⟨κ, σ, b, e⟩ := Module.exists_basis_of_span_of_flat _ M.span_f
  let i := b.indexEquiv (Pi.basisFun ℤ_[ℓ] (Fin M.s))
  let := (Pi.basisFun ℤ_[ℓ] (Fin M.s)).invertibleToMatrix (b.reindex i)
  refine ⟨unitOfInvertible ((Pi.basisFun ℤ_[ℓ] (Fin M.s)).toMatrix (b.reindex i)), fun k => ⟨(σ (i.symm k))⁻¹, ?_⟩⟩
  have : ((Pi.basisFun ℤ_[ℓ] (Fin M.s)).toMatrix (b.reindex i)).col k = M.act (σ (i.symm k)) *ᵥ M.f := by
    ext; simp [Module.Basis.toMatrix_apply, e]
  rw [← mulVec_single_one, ← mulVec_mulVec, mulVec_single_one, val_unitOfInvertible, this, mulVec_mulVec, ← map_mul]; simp

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
