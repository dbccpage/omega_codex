import Gln.GaussianModel.Ramanujan.Gaussian.Variables
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.GroupTheory.Perm.DomMulAct

noncomputable section

namespace RamanujanBound
open Entropy Real Finset Filter Topology
open scoped BigOperators Nat

variable {Ω X Y : Type}

theorem Gauss.exists_trivial [Finite X] (f : X → Y) {c : ℕ} (h : ∀ y, Nat.card {x // f x = y} = c) : ∃ e : Fin c × Y ≃ X, ∀ p, f (e p) = p.2 :=
  ⟨(Equiv.prodComm ..).trans ((Equiv.sigmaEquivProdOfEquiv fun y => Finite.equivFinOfCardEq (h y)).symm.trans (.sigmaFiberEquiv f)),
    fun p => ((Finite.equivFinOfCardEq (h p.2)).symm p.1).2⟩

theorem Gauss.log_factorial (n : ℕ) : log n ! - (n * log n - n) ∈ Set.Icc 0 (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain rfl | p := n.eq_zero_or_pos
    · simp
    have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (x := (n + 1) / n) (by positivity)) n.cast_nonneg
    have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (x := n / (n + 1)) (by positivity)) n.cast_nonneg
    rw [log_div (by positivity) (by positivity)] at a b
    rw [show (n : ℝ) * ((n + 1) / n - 1) = 1 by field_simp; ring] at a
    rw [show (n : ℝ) * (n / (n + 1) - 1) = (n + 1 : ℝ)⁻¹ - 1 by field_simp; ring] at b
    rw [Nat.factorial_succ, harmonic_succ]; push_cast; rw [log_mul (by positivity) (by positivity)]
    constructor <;> linarith [ih.1, ih.2]

namespace Var

def IsUniform (P : Var Ω) : Prop := ∃ c, ∀ v, Nat.card {x // P.val x = v} = c

variable [Fintype Ω] [Nonempty Ω] {P R : Var Ω}

theorem H_of_fibres {c : ℕ} (h : ∀ v, Nat.card {x // P.val x = v} = c) : P.H = logb 2 (Fintype.card Ω / c) := by
  simp only [H, ent, probability_eq_card_div, h, ← logb_inv, inv_div, Fintype.expect_const]

theorem IsUniform.H_eq (h : P.IsUniform) : P.H = logb 2 (Nat.card P.Val) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨e, -⟩ := Gauss.exists_trivial _ h
  have := (e.symm (Classical.arbitrary _)).1.pos
  rw [H_of_fibres h, ← Nat.card_eq_fintype_card, ← Nat.card_congr e]; simp [this.ne']

theorem IsUniform.exists_equiv (h : P.IsUniform) (k : R.IsUniform) (l : P ≤ R) : ∃ (b c : ℕ) (e : Fin c × Fin b × Fin (Nat.card P.Val) ≃ Ω),
    Nat.card R.Val = b * Nat.card P.Val ∧ (∀ p q, P.val (e p) = P.val (e q) ↔ p.2.2 = q.2.2) ∧ ∀ p q, R.val (e p) = R.val (e q) ↔ p.2 = q.2 := by
  obtain ⟨a, h⟩ := h; obtain ⟨c, k⟩ := k
  obtain ⟨e, r⟩ := Gauss.exists_trivial _ k
  have i := (e.symm (Classical.arbitrary _)).1
  let f v := P.val (e (i, v))
  have p x : P.val (e x) = f x.2 := le_def.1 l _ _ (by simp [r])
  obtain ⟨g, q⟩ := Gauss.exists_trivial f (c := a / c) fun v => by
    rw [← h v, ← Nat.card_congr (e.subtypeEquiv (p := fun x => True ∧ f x.2 = v) (q := (P.val · = v)) (by simp [p])),
      Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun _ : Fin c => True) (q := (f · = v)))]
    simp [i.pos]
  refine ⟨a / c, c, (Equiv.prodCongr (.refl _) ((Equiv.prodCongr (.refl _) (Finite.equivFin _).symm).trans g)).trans e,
    by simp [← Nat.card_congr g], by simp [p, q], by simp [r]⟩

def shuffle (P : Var Ω) : Var (Equiv.Perm Ω) := of fun g => P.val ∘ g

omit [Nonempty Ω] in
theorem card_shuffle (P : Var Ω) [Fintype P.Val] (v) : Nat.card {g // P.shuffle.val g = v} = ∏ w, (Nat.card {x // P.val x = w})! := by
  classical
  obtain ⟨g, rfl⟩ := val_surjective _ v
  rw [← Nat.card_congr ((Equiv.mulRight g).subtypeEquiv (p := fun h : Equiv.Perm Ω => P.val ∘ h = P.val) fun h => ?_)]
  · simpa only [Nat.card_eq_fintype_card] using DomMulAct.stabilizer_card P.val
  · rw [shuffle, val_of]; exact g.surjective.injective_comp_right.eq_iff.symm

theorem H_shuffle [DecidableEq Ω] (P : Var Ω) :
    |P.shuffle.H - Fintype.card Ω * P.H| ≤ Nat.card P.Val * (1 + log (Fintype.card Ω)) / log 2 := by
  classical
  have := Fintype.ofFinite P.Val
  let n w := Nat.card {x // P.val x = w}
  have pos w : 0 < n w := let ⟨x, e⟩ := P.val_surjective w; Finite.card_pos_iff.2 ⟨x, e⟩
  have s (f : P.Val → ℝ) : ∑ x, f (P.val x) = ∑ w, n w * f w := by simp [← Fintype.sum_fiberwise' P.val f, n]
  have one := s fun _ => 1
  have e : Fintype.card Ω * P.H = (Fintype.card Ω * log (Fintype.card Ω) - ∑ w, n w * log (n w)) / log 2 := by
    rw [← s, H, ent, Fintype.card_mul_expect, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [probability_eq_card_div, logb, log_div (mod_cast (pos _).ne') (by simp), card_univ]; ring
  have b {k : ℕ} (p : 0 < k) (l : k ≤ Fintype.card Ω) : log k ! - (k * log k - k) ≤ 1 + log (Fintype.card Ω) := by
    grw [(Gauss.log_factorial k).2, harmonic_le_one_add_log, l]
  have lo := sum_nonneg fun w (_ : w ∈ univ) => (Gauss.log_factorial (n w)).1
  have hi := sum_le_sum fun w (_ : w ∈ univ) => b (pos w) ((Finite.card_subtype_le _).trans_eq Nat.card_eq_fintype_card)
  have m : 1 + log (Fintype.card Ω) ≤ Nat.card P.Val * (1 + log (Fintype.card Ω)) :=
    le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Finite.card_pos_iff.2 (.map P.val ‹_›)))
  rw [H_of_fibres (card_shuffle P), e, logb, ← sub_div, abs_div, abs_of_pos (log_pos one_lt_two), log_div (by positivity) (by positivity),
    Nat.cast_prod, log_prod fun _ _ => by positivity, Fintype.card_perm]
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card (α := P.Val), n] at lo hi one ⊢
  gcongr; rw [abs_le]; constructor <;> linarith [(Gauss.log_factorial (Fintype.card Ω)).1, b Fintype.card_pos le_rfl]

variable (Ω) in
theorem exists_uniform {ε : ℝ} (pos : 0 < ε) (M₀ : ℝ) : ∃ M > M₀, ∃ (Ω' : Type) (_ : Fintype Ω') (_ : Nonempty Ω') (f : Var Ω → Var Ω'),
    (∀ P Q, f (P ⊔ Q) = f P ⊔ f Q) ∧ ∀ P, (f P).IsUniform ∧ |(f P).H - M * P.H| ≤ ε * M := by
  classical
  have t := ((((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).add isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (Fintype.card Ω / log 2)).eventually_le_const
    (u := ε) (by simpa)
  obtain ⟨k, p, l, e⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (r := (Fintype.card Ω : ℝ)) (by positivity)).eventually
    ((eventually_gt_atTop M₀).and t))).exists
  have := NeZero.of_pos p
  refine ⟨_, l, Equiv.Perm (Fin k × Ω), inferInstance, inferInstance, fun P => (P.comap Prod.snd).shuffle,
    fun P Q => by ext; simp [shuffle, funext_iff, forall_and, -comap_sup], fun P => ?_⟩
  have := Fintype.ofFinite (P.comap (Prod.snd : Fin k × Ω → Ω)).Val
  have h := H_shuffle (P.comap (Prod.snd : Fin k × Ω → Ω))
  have c : Nat.card (P.comap (Prod.snd : Fin k × Ω → Ω)).Val ≤ Fintype.card Ω := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective (fun x => val _ (0, x)) ((val_surjective _).forall.2 fun x => ⟨x.2, by simp⟩)
  rw [H_comap uniform_snd, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  have n : 0 ≤ log (k * Fintype.card Ω) := mod_cast log_natCast_nonneg (k * Fintype.card Ω)
  refine ⟨⟨_, card_shuffle _⟩, h.trans ?_⟩
  grw [c, ← e]; apply le_of_eq; simp only [id]; field_simp

end Var

theorem Gauss.exists_rate {ℓ : ℕ → ℝ} {C : ℝ} (nonneg : ∀ m > 0, 0 ≤ ℓ m) (super : ∀ a > 0, ∀ b > 0, ℓ a ^ 2 + ℓ b ^ 2 ≤ ℓ (b * a) ^ 2)
    (mono : ∀ a > 0, ∀ b ≥ a, ℓ a ≤ ℓ b + C) (bound : ∀ m > 0, ∀ k : ℕ, m ≤ 2 ^ k → ℓ m ^ 2 ≤ C ^ 2 * k) (pos : 0 < ℓ 2) :
    ∃ r > 0, (∀ m > 0, ℓ m ^ 2 ≤ r * logb 2 m) ∧ ∀ ε > 0, ∃ B, ∀ m > (0 : ℕ), (r - ε) * logb 2 m - B ≤ ℓ m ^ 2 := by
  have one (m : ℕ) : 1 ≤ logb 2 ↑(m + 2) := by rw [le_logb_iff_rpow_le one_lt_two (by positivity)]; simp
  let f (m : ℕ) := ℓ (m + 2) ^ 2 / logb 2 ↑(m + 2)
  have bdd : BddAbove (.range f) := ⟨C ^ 2 * 2, Set.forall_mem_range.2 fun m => by
    have := one m
    rw [div_le_iff₀ (by positivity), mul_assoc]
    refine (bound _ (by simp) _ (Nat.le_pow_clog one_lt_two _)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [← natCeil_logb_natCast, Nat.cast_two]; linarith [Nat.ceil_lt_add_one (zero_le_one.trans this)]⟩
  have rp : 0 < iSup f := (div_pos (by positivity) (one_pos.trans_le (one 0))).trans_le (le_ciSup bdd 0)
  have up : ∀ m > 0, ℓ m ^ 2 ≤ iSup f * logb 2 m
    | 1, _ => by simpa using bound 1 one_pos 0 le_rfl
    | m + 2, _ => (div_le_iff₀ (one_pos.trans_le (one m))).1 (le_ciSup bdd m)
  refine ⟨_, rp, up, fun ε p => ?_⟩
  obtain ⟨b, l⟩ := exists_lt_of_lt_ciSup (sub_lt_self (iSup f) (half_pos p))
  obtain ⟨δ, d, e⟩ : ∃ δ > 0, δ * iSup f = ε / 2 := ⟨ε / 2 / iSup f, by positivity, by field_simp⟩
  refine ⟨ℓ (b + 2) ^ 2 + C ^ 2 + δ⁻¹ * C ^ 2, fun m q => ?_⟩
  have pow (j : ℕ) : j * ℓ (b + 2) ^ 2 ≤ ℓ ((b + 2) ^ j) ^ 2 := by
    induction j with
    | zero => simp [sq_nonneg]
    | succ j ih => rw [pow_succ _ j, Nat.cast_succ]; linarith [super (b + 2) (by simp) ((b + 2) ^ j) (by simp)]
  let j := Nat.log (b + 2) m
  have a := (pow j).trans (pow_le_pow_left₀ (nonneg _ (by simp)) (mono _ (by simp) m (Nat.pow_log_le_self _ q.ne')) 2)
  have o := one b
  have c : f b * logb 2 m ≤ (j + 1) * ℓ (b + 2) ^ 2 := by
    have : logb 2 m ≤ ↑(j + 1) * logb 2 ↑(b + 2) := by
      rw [← logb_pow]; exact logb_le_logb_of_le one_lt_two (by positivity) (mod_cast (Nat.lt_pow_succ_log_self (by simp) m).le)
    simp only [f]; grw [this]; apply le_of_eq; field_simp; simp
  have n : 0 ≤ logb 2 m := logb_nonneg one_lt_two (mod_cast q)
  have u := mul_le_mul_of_nonneg_left (up m q) d.le
  rw [← mul_assoc, e] at u
  linarith [mul_le_mul_of_nonneg_right l.le n, two_mul_le_add_mul_sq (a := ℓ m) (b := C) d]

end RamanujanBound
