import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Cocycle.Summand
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Cocycle.TopChernNumber
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Cocycle.RationalFlags
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.ExcessChernNumber

noncomputable section
namespace RamanujanBound.Gram
open Tube Cocycle Matrix Variety Placing Chern PowerSeries
variable {k : Type} [Field k] {m r r' a b : ℕ} {I : Finset (Fin (m + 1))} {W : Variety k} {U : W.Placing (Frame.funs k r r' I)} {E : W.Mod}

def Excess.coords (e : Excess U E) (zero : 0 ∉ I) (same : ∀ w w', U.pt w = U.pt w' → w.Same w') :
    U.Coords (fun w w' => fromBlocks (homs I (·.A) (·.A) w w') 0 0 (homs (insert 0 I)ᶜ (dualGL ·.B) (dualGL ·.B) w w')) E where
  coord w := ⟨⟨fun x i => e.coord w (i.elim (↑) (↑)) x, by intros; ext; simp⟩, by intros; ext; simp [e.smul]⟩
  vector d := ⟨fun _ => e.regular _ _, fun {w w'} q => funext fun j => by
    have s := same _ _ q
    obtain j | j := j
    · have s' := same _ _ q.symm
      have := row_zero zero s'.A fun l n => s.A' l n 0 (by simp)
      rw [← Units.val_mul, mul_assoc, mul_inv_cancel_left, inv_mul_cancel, Units.val_one, one_apply_eq] at this
      refine (e.left s d j.2).trans (congrArg (_ * ·) ?_)
      rw [div_eq_inv_mul, inv_eq_of_mul_eq_one_left this.symm, ← Finset.sum_coe_sort, Finset.mul_sum, vecMul_fromBlocks, vecMul_zero, add_zero]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    · refine (e.right s d (Finset.mem_compl.1 j.2)).trans (congrArg (_ * ·) ?_)
      rw [← Finset.sum_coe_sort, Finset.mul_sum, vecMul_fromBlocks, Sum.elim_inr, vecMul_zero, zero_add]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [homs, cob, ← map_inv, ← map_mul]
      exact (mul_rotate' ..).symm⟩
  onto w v := by
    obtain ⟨x, h⟩ := e.onto w fun i => if m : i ∈ I then v (.inl ⟨i, m⟩) else if m : i ∈ (insert 0 I)ᶜ then v (.inr ⟨i, m⟩) else 0
    refine ⟨x, funext ?_⟩
    rintro (⟨i, m⟩ | ⟨i, m⟩)
    · exact (h i (ne_of_mem_of_not_mem m zero)).trans (by simp [m])
    · have : i ≠ 0 ∧ i ∉ I := by simpa using m
      exact (h i this.1).trans (by simp [this])

theorem Cocycle.compare {R : Type*} [CommRing R] [Algebra ℚ R] {q r r' : ℚ} (hq : r * r' = q) (one : 1 < q) {u v : R} (J : R →ₗ[ℚ] ℚ)
    (h₁ : fall q u (r • v) (a + 1) = 0) (h₂ : fall q (-v) (r' • -u) (b + 1) = 0) :
    J (twist q (r' • u) (r' • r • v) v a * twist q (r • -v) (r • r' • -u) (-u) b) * (qBinom q (a + b + 1) a * qBinom q (b + 1) 1) =
      (-r) ^ (b - a : ℤ) * number q a b * (-1) ^ (a + b) * J (twist q (q • u) (q • r • v) u a * twist q (q • -v) (q • r' • -u) (-v) b) := by
  have ne : r ≠ 0 := by rintro rfl; linarith
  obtain ⟨u, rfl⟩ : ∃ x, r • x = u := ⟨_, smul_inv_smul₀ ne u⟩
  have := Gram.integral_eq one (a := a) (b := b) (u := u) (v := v) J (by simpa [fall_smul, ne] using h₁) <| by
    have := fall_smul (q := q) (-v) (r' • -(r • u)) (b + 1) (-1)
    rw [h₂, smul_zero] at this
    subst hq
    convert this using 2 <;> module
  have tw (c : ℚ) (x y z : R) {x' y' z' n} (e : x' = c • x ∧ y' = c • y ∧ z' = c • z) : twist q x' y' z' n = c ^ n • twist q x y z n := by
    rw [e.1, e.2.1, e.2.2, twist_smul]
  rw [tw 1 (q • u) (q • v) v (z' := v), tw (-r) v (q • u) u (z' := -(r • u)), tw r (q • u) (q • v) u (z' := r • u), tw (-1) (q • v) (q • q • u) v (z' := -v)]
  · simp only [smul_mul_smul_comm, map_smul, smul_eq_mul]
    rw [mul_assoc, this, zpow_sub₀ (neg_ne_zero.2 ne), zpow_natCast, zpow_natCast, neg_pow r a, pow_add]
    rcases neg_one_pow_eq_or ℚ b with e | e <;> rw [e, one_pow] <;> field_simp
  all_goals subst hq; refine ⟨?_, ?_, ?_⟩ <;> module

variable [IsAlgClosed k] [W.Projective] [W.Integral]

theorem Excess.euler_eq (e : Excess U E) (F : Local) [Algebra F.𝔽 k] (hq : r * r' = F.q) (hr : F.p ∣ r) (hr' : F.p ∣ r') (zero : 0 ∉ I)
    (ha : I.card = a) (hb : a + b = m) (smooth : W.SmoothAlong ⊥) (dim : W.dim = m) (atlas : U.IsAtlas)
    (onto : ∀ x, IsMax x → ∃ w, U.pt w = x) (same : ∀ w w', U.pt w = U.pt w' ↔ w.Same w') :
    ((E.eulerClass (·.euler 0) : ℤ) : ℚ) = (-r) ^ (b - a : ℤ) * number F.q a b := by
  have := charP_of_injective_algebraMap (algebraMap F.𝔽 k).injective F.p
  have : (plain W).Smooth := ⟨smooth⟩
  have : U.Covers := ⟨atlas, onto⟩
  have facts {r} (d : r ∣ F.q) (h : F.p ∣ r) : IsFrobenius k r ∧ 2 ≤ r ∧ ∃ n, r = F.p ^ n :=
    ⟨isFrobenius k F d, F.p_prime.two_le.trans (Nat.le_of_dvd (isFrobenius k F d).ne.bot_lt h), ((Nat.dvd_prime_pow F.p_prime).1 (F.q_eq ▸ d)).imp fun _ => And.right⟩
  obtain ⟨_, two, pow⟩ := facts (Dvd.intro _ hq) hr
  obtain ⟨_, two', pow'⟩ := facts (Dvd.intro_left _ hq) hr'
  have one : (1 : ℚ) < F.q := mod_cast F.one_lt_q
  have hq' : (r * r' : ℚ) = F.q := mod_cast hq
  have card : (insert 0 I)ᶜ.card = b := by rw [Finset.card_compl, Finset.card_insert_of_notMem zero, Fintype.card_fin]; omega
  have A : IsFlag I (·.A) U := ⟨reg_A, zero, fun e => ((same ..).1 e).A, fun e => ((same ..).1 e).A'⟩
  have B : IsFlag I (·.B) U := ⟨reg_B, zero, fun e => ((same ..).1 e).B, fun e => ((same ..).1 e).B'⟩
  obtain ⟨v, hv⟩ := A.exists_line
  obtain ⟨u, hu⟩ := B.exists_line
  obtain ⟨z₁, ⟨c₁, hc₁, ec₁⟩, d₁, hd₁, ed₁⟩ := half hq' one pow pow' (fun w => w) A B hv hu
  obtain ⟨z₂, ⟨c₂, hc₂, ec₂⟩, d₂, hd₂, ed₂⟩ := half ((mul_comm ..).trans hq') one pow' pow (dual · zero) B.dual A.dual (B.line_dual hu) (A.line_dual hv)
  have top {ρ : _ → _ → Matrix I I k} {τ : _ → _ → Matrix ↥(insert 0 I)ᶜ ↥(insert 0 I)ᶜ k} {c d} (h : U.HasChern ρ c) (h' : U.HasChern τ d) :
      coeff m (c * d) = coeff I.card c * coeff (insert 0 I)ᶜ.card d := by
    refine (coeff_mul ..).trans (Finset.sum_eq_single_of_mem (I.card, (insert 0 I)ᶜ.card) (by rw [ha, card]; simpa) fun ⟨i, j⟩ s n => ?_)
    obtain l | l : I.card < i ∨ (insert 0 I)ᶜ.card < j := by simp only [Finset.HasAntidiagonal.mem_antidiagonal, ne_eq, Prod.mk.injEq] at s n; omega
    · rw [h.coeff_eq_zero (by rwa [Fintype.card_coe]), zero_mul]
    · rw [h'.coeff_eq_zero (by rwa [Fintype.card_coe]), mul_zero]
  have rank : Fintype.card (I ⊕ ↥(insert 0 I)ᶜ) = m := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]; omega
  have s₁ := isVector_turn (fun w => w) B
  have s₂ := isVector_turn (dual · zero) A.dual
  have count := (hd₁.prod hd₂).integral_eq (v := (Cocycle.slope · zero)) (rank.trans dim.symm)
    ⟨Sum.forall.2 ⟨s₁.regular, s₂.regular⟩, fun q => by
      rw [vecMul_fromBlocks, vecMul_zero, vecMul_zero, add_zero, zero_add]
      exact funext (Sum.forall.2 ⟨congrFun (s₁.move q), congrFun (s₂.move q)⟩)⟩
    fun w z J m sq φ h => mem_of_slope F hq two two' z J m sq φ fun w' s => h w' ((same ..).2 s)
  have euler := euler_eq_integral e.bundle dim.le
  rw [← (hc₁.prod hc₂).unique ⟨E, e.coords zero fun w w' => (same w w').1, by rw [rank]; exact e.bundle, rfl⟩, top hc₁ hc₂, ec₁, ec₂, ha, card,
    ← inv_mul_eq_iff_eq_mul₀ (by simp)] at euler
  rw [card_zeros F hq zero (ha ▸ hb) same, dim, top hd₁ hd₂, ed₁, ed₂, ha, card] at count
  obtain ⟨J, hJ⟩ : ∃ J : BundleGrothendieckRing W →ₗ[ℚ] ℚ, ∀ {x} (c : ℚ), integral x = c → J x = c := by
    obtain ⟨l, h⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    exact ⟨l ∘ₗ (integral (X := W)).toAddMonoidHom.toRatLinearMap, fun c e => (congrArg l e).trans congr($h c)⟩
  have := Cocycle.compare (a := a) (b := b) hq' one J (ha ▸ z₁) (card ▸ z₂)
  rw [hJ (((-1) ^ m)⁻¹ * (E.eulerClass (·.euler 0) : ℤ)) (euler.symm.trans (by simp)), hJ _ (count.trans (Rat.cast_natCast _).symm), hb,
    ← cast_qBinom, ← cast_qBinom, ← Nat.cast_mul] at this
  have := mul_right_cancel₀ (Nat.cast_ne_zero.2 (Nat.mul_pos (qBinom_pos _ (by omega)) (qBinom_pos _ (by omega))).ne') this
  rcases neg_one_pow_eq_or ℚ m with e | e <;> simpa [e] using this
end RamanujanBound.Gram
