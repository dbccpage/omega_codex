import Gln.GaussianModel.SteinbergForms.Leaf.Period.TwoPeriods

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset
open scoped NNReal

section
variable {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E} {r : ℝ≥0}
theorem nn_add_le (h : ‖a‖₊ ≤ r) (k : ‖b‖₊ ≤ r) : ‖a + b‖₊ ≤ r := norm_add_le' (r := r) h k
theorem nn_sub_le (h : ‖a‖₊ ≤ r) (k : ‖b‖₊ ≤ r) : ‖a - b‖₊ ≤ r := norm_sub_le' (r := r) h k
theorem nn_add_lt (h : ‖a‖₊ < r) (k : ‖b‖₊ < r) : ‖a + b‖₊ < r := (nn_add_le le_sup_left le_sup_right).trans_lt (max_lt h k)
theorem nn_sub_lt (h : ‖a‖₊ < r) (k : ‖b‖₊ < r) : ‖a - b‖₊ < r := (nn_sub_le le_sup_left le_sup_right).trans_lt (max_lt h k)
theorem nn_le_iff (h : ‖a - b‖₊ ≤ r) : ‖a‖₊ ≤ r ↔ ‖b‖₊ ≤ r := ⟨fun k => by simpa using nn_sub_le k h, fun k => by simpa using nn_add_le h k⟩
end

variable [SteinbergRankThree.Datum] {n : ℕ} {w : Valuation Curve ℝ≥0} {ρ ν : ℝ} {C D : ℝ≥0} {f g : Curve} {a b : Tilted} {x y : Roots ℂ_[ℓ]}

structure OnCircle (w : Valuation Curve ℝ≥0) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  teich (a : Tilted) : w (teich a) = ‖a‖₊
  le (f : Curve) : w f ≤ gauss ρ f
theorem onCircle_gauss (p : 0 < ρ) : OnCircle (gauss ρ) ρ := ⟨p, gauss_teich, fun _ => le_rfl⟩
theorem onCircle_leg (h : y ≠ 0) : OnCircle y.leg y.size := ⟨Roots.size_pos h, Roots.leg_teich, (Roots.leg_le_gauss · h)⟩

def Leads (w : Valuation Curve ℝ≥0) (ρ : ℝ) (C : ℝ≥0) (f : Curve) (a : Tilted) : Prop := ‖a‖₊ ≤ C ∧ w (f - teich a) ≤ pw ρ * C
theorem Leads.teich (h : ‖a‖₊ ≤ C) : Leads w ρ C (teich a) a := ⟨h, by simp⟩
theorem Leads.lead (h : y ≠ 0) (l : y.leg f ≤ C) : Leads y.leg y.size C f (y.lead f) := ⟨by simpa, by grw [Roots.leg_sub_lead f h, l]⟩

namespace OnCircle
variable (o : OnCircle w ρ)
include o
theorem le_iff (h : Leads w ρ C f a) (l : pw ρ * C ≤ D) : w f ≤ D ↔ ‖a‖₊ ≤ D :=
  ⟨fun k => by simpa [o.teich] using w.map_sub_le k (h.2.trans l), fun k => by simpa using w.map_add_le (h.2.trans l) ((o.teich a).trans_le k)⟩
theorem add (h : Leads w ρ C f a) (k : Leads w ρ C g b) : Leads w ρ C (f + g) (a + b) := ⟨nn_add_le h.1 k.1, by
  convert w.map_sub_le (w.map_add_le h.2 k.2) ((o.le _).trans <| (teich_add o.pos a b).trans (mul_le_mul_right (max_le h.1 k.1) _)) using 2; ring⟩
theorem sub (h : Leads w ρ C f a) (k : Leads w ρ C g b) : Leads w ρ C (f - g) (a - b) := ⟨nn_sub_le h.1 k.1, by
  convert w.map_add_le (w.map_sub_le h.2 k.2) ((o.le _).trans <| (teich_add o.pos (a - b) b).trans (mul_le_mul_right (max_le (nn_sub_le h.1 k.1) k.1) _)) using 2
  rw [sub_add_cancel]; ring⟩
theorem mul (h : Leads w ρ C f a) (k : Leads w ρ 1 g b) : Leads w ρ C (f * g) (a * b) := ⟨by simpa using mul_le_mul' h.1 k.1, by
  rw [show f * g - Leaf.teich (a * b) = f * (g - Leaf.teich b) + (f - Leaf.teich a) * Leaf.teich b by simp; ring]
  refine w.map_add_le ?_ ?_ <;> rw [map_mul]
  · grw [(o.le_iff h (mul_le_of_le_one_left' (negPower_le_one.2 o.pos.le))).2 h.1, k.2, mul_one, mul_comm]
  · grw [o.teich, k.1, h.2, mul_one]⟩
theorem sum {ι} {s : Finset ι} {f : ι → Curve} {a : ι → Tilted} (h : ∀ i, Leads w ρ C (f i) (a i)) : Leads w ρ C (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simp [Leads]
  | cons i s _ k => rw [sum_cons, sum_cons]; exact o.add (h i) k
theorem nsmul (h : Leads w ρ C f a) (k : ℕ) : Leads w ρ C (k • f) (k • a) := by simpa using o.sum (s := range k) fun _ => h
end OnCircle

namespace Roots
def root (x : Roots ℂ_[ℓ]) : Tilted := ((ℓ : ℚ_[ℓ])⁻¹ • x).coord
theorem root_pow : x.root ^ ℓ = x.coord := by simp [root, ← coord_smul]
theorem nnnorm_root_le : ‖x.root‖₊ ≤ 1 := (nnnorm_coord _).trans_le (norm_lt_one _).le

theorem term_le (p : 0 < ρ) (h : ‖x‖₊ ≤ pw ν) (l : 3 * ρ ≤ ℓ * ν) {i : ℤ} (a : i ≠ 0) (b : i ≠ 1) : pw (i * ρ) * ‖x‖₊ ^ ((ℓ : ℝ) ^ (-i)) ≤ pw (ρ + ρ) := by
  obtain k | m : 2 ≤ i ∨ i < 0 := by omega
  · exact mul_le_of_le_of_le_one (negPower_anti (by rify at k; nlinarith)) (NNReal.rpow_le_one x.norm_lt_one.le (by positivity))
  obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat m.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := j) (by omega)
  have : (k + 1 : ℝ) ≤ ℓ ^ k := mod_cast Nat.lt_pow_self ell_prime.one_lt
  grw [h, negPower_rpow, ← pw_add, negPower_le_negPower, neg_neg, zpow_natCast, pow_succ]; push_cast
  nlinarith [mul_le_mul this l (by positivity) (by positivity), k.cast_nonneg (α := ℝ)]

theorem leads_root (p : 0 < ρ) (h : ‖x‖₊ ≤ pw (ρ + ρ)) : Leads (gauss ρ) ρ 1 (fn ((ℓ : ℚ_[ℓ])⁻¹ • x)) x.root := ⟨nnnorm_root_le, by
  have := gauss_fn_sub p x {1} (C := pw (ρ + ρ)) fun i m => by
    obtain rfl | k := eq_or_ne i 0; · simpa
    exact term_le p h (by have : (2 : ℝ) ≤ ℓ := mod_cast ell_prime.two_le
                          nlinarith) k (by simpa using m)
  rw [← smul_inv_smul₀ (NeZero.ne (ℓ : ℚ_[ℓ])) (fn x), sum_singleton, zpow_one, ← smul_sub, gauss_smul p, pw_add,
    show ‖(ℓ : ℚ_[ℓ])‖₊ ^ ρ = pw ρ by rw [pw]; congr 1; ext; simp] at this
  simpa [root] using this⟩

theorem leads_fn (o : y ≠ 0) (h : ‖x‖₊ ≤ pw ν) (l : 3 * y.size ≤ ℓ * ν) (k : ν ≤ y.size) :
    Leads y.leg y.size (pw ν) (fn x) (x.root ^ ℓ + y.lead ℓ * x.root) := by
  have c := onCircle_leg o
  have A := c.add (.teich (a := x.root ^ ℓ) (C := pw ν) (by simpa [root_pow])) <| c.mul (.lead (f := ℓ) o (by
    rw [← map_natCast (algebraMap ℚ_[ℓ] _), leg_algebraMap o, show ‖(ℓ : ℚ_[ℓ])‖₊ = pw 1 by ext; simp [negPower_one]]; simpa [negPower_rpow])) (.teich x.nnnorm_root_le)
  have B := (c.le _).trans <| (gauss_fn_sub c.pos x {0, 1} fun i m => term_le c.pos h l (by grind) (by grind)).trans ((pw_add ..).trans_le (mul_le_mul_right (negPower_anti k) _))
  refine ⟨A.1, ?_⟩; convert y.leg.map_add_le B A.2 using 2
  rw [root_pow]; simp [root, Algebra.smul_def]
end Roots

theorem exists_near_nat {c : Tilted} (h : ‖c ^ ℓ - c‖₊ < 1) : ∃ k : ℕ, ‖c - k‖₊ ≤ ‖c ^ ℓ - c‖₊ := by
  obtain ⟨k, l⟩ : ∃ k : ZMod ℓ, ‖c - k.val‖₊ < 1 := by
    have r := FiniteField.roots_X_pow_card_sub_X (ZMod ℓ)
    rw [ZMod.card] at r
    have := congrArg (Polynomial.eval₂RingHom (ZMod.castHom dvd_rfl Tilted) c) <| Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (R := ZMod ℓ)
      (Polynomial.monic_X_pow_sub (n := ℓ) (p := .X) (by simpa using ell_prime.one_lt)) (by simp [r, FiniteField.X_pow_card_sub_X_natDegree_eq _ ell_prime.one_lt])
    rw [r, ← Finset.prod, map_prod] at this; simp at this
    contrapose! h; rw [← this, nnnorm_prod]; exact one_le_prod fun k _ => by simpa using h k
  use k.val
  rw [show c ^ ℓ - c = (c - k.val) ^ ℓ - (c - k.val) by rw [sub_pow_char, ← frobenius_def (p := ℓ) (x := (k.val : Tilted)), map_natCast]; ring]
  generalize c - k.val = d at l
  obtain rfl | o := eq_or_ne d 0; · simp
  by_contra! k; simpa using nn_sub_lt ((nnnorm_pow d ℓ).trans_lt (pow_lt_self_of_lt_one₀ (nnnorm_pos.2 o) l ell_prime.one_lt)) k

theorem moore [NeZero n] {M : Fin n → Fin n → Tilted} {U : Module.End Tilted (Fin n → Tilted)} {η : ℝ} (p : 0 < η) (u : ∀ v, ‖U v‖₊ ≤ pw (η - η * ℓ) * ‖v‖₊)
    (h : ∀ i, ‖M i - U (M i ^ ℓ)‖₊ ≤ pw ρ) (N : ∀ i, ‖M i‖₊ ≤ 1) (l : n * η < ρ)
    (I : ∀ (k : Fin n → ℕ) i, k i = 1 → pw η ≤ ‖∑ i, k i • M i‖₊) : pw (n * η * n) ≤ ‖(of M).det‖₊ := by
  have H (s : Finset (Fin n)) : ∀ c : Fin n → Tilted, (∀ i ∉ s, c i = 0) → ‖c‖₊ * pw (#s * η) ≤ ‖∑ i, c i • M i‖₊ := by
    induction s using Finset.eraseInduction with | H s r
    intro c o
    obtain ⟨i, -, e⟩ := exists_mem_eq_sup univ univ_nonempty (‖c ·‖₊)
    rw [← Pi.nnnorm_def] at e
    wlog one : c i = 1 generalizing c
    · by_cases z : c i = 0; · simp [e, z]
      simpa [nnnorm_smul, mul_smul, ← smul_sum, mul_assoc, z] using this ((c i)⁻¹ • c) (by simp +contextual [o]) (by simp [nnnorm_smul, e]) (by simp [z])
    rw [one, nnnorm_one] at e; rw [e, one_mul]
    have m : i ∈ s := by_contra fun m => by simp [o i m] at one
    have S : (#s : ℝ) = #(s.erase i) + 1 := mod_cast (card_erase_add_one m).symm
    by_contra! k
    have A : ‖∑ i, c i ^ ℓ • M i‖₊ < pw (#s * η) := by
      rw [show ∑ i, c i ^ ℓ • M i = ∑ i, c i ^ ℓ • (M i - U (M i ^ ℓ)) + U ((∑ i, c i • M i) ^ ℓ) by
        rw [show (∑ i, c i • M i) ^ ℓ = ∑ i, c i ^ ℓ • M i ^ ℓ by ext; simp [sum_pow_char, mul_pow]]; simp [smul_sub]]
      refine nn_add_lt (lt_of_le_of_lt (b := pw ρ) (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun j _ => ?_) (powNeg_lt_powNeg_iff.2 ?_)) ?_
      · grw [nnnorm_smul, nnnorm_pow, nnnorm_le_pi_nnnorm c, e, h]; simp
      · grw [card_le_univ]; simpa
      · grw [u, (pi_nnnorm_le_iff (x := (∑ i, c i • M i) ^ ℓ)).2 fun j => (nnnorm_pow _ ℓ).trans_le (pow_le_pow_left' (nnnorm_le_pi_nnnorm (∑ i, c i • M i) j) _)]
        refine (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ k zero_le ell_ne) (negPower_pos _)).trans_le ?_
        rw [negPower_pow, ← pw_add, negPower_le_negPower, S]; nlinarith [ell_gt, mul_nonneg (#(s.erase i)).cast_nonneg p.le]
    have B := (r i m (c ^ ℓ - c) fun j q => by obtain rfl | q : j = i ∨ j ∉ s := (by grind) <;> simp [*]).trans_lt (by simpa [sub_smul] using nn_sub_lt A k)
    rw [S, add_one_mul, add_comm, pw_add, mul_lt_mul_iff_left₀ (negPower_pos _)] at B
    have C (j) : ∃ k : ℕ, (j = i → k = 1) ∧ ‖c j - k‖₊ ≤ ‖c ^ ℓ - c‖₊ := by
      obtain rfl | q := eq_or_ne j i; · exact ⟨1, by simp [one]⟩
      have := nnnorm_le_pi_nnnorm (c ^ ℓ - c) j
      exact (exists_near_nat (this.trans_lt (B.trans (by simpa)))).imp fun k h => ⟨by simp [q], h.trans this⟩
    choose d a b using C
    refine (I d i (a i rfl)).not_gt ?_
    convert nn_sub_lt (k.trans_le (negPower_anti (v := η) (le_mul_of_one_le_left p.le (by simp [S])))) ((IsUltrametricDist.nnnorm_sum_le_of_forall_le (s := univ) (f := fun j => (c j - d j) • M j) fun j _ =>
      (nnnorm_smul ..).trans_le (mul_le_of_le_of_le_one (b j) (N j))).trans_lt B) using 2
    simp [sub_smul, Nat.cast_smul_eq_nsmul]
  replace H (c) : ‖c‖₊ * pw (n * η) ≤ ‖c ᵥ* of M‖₊ := by simpa [vecMul_eq_sum] using! H univ c (by simp)
  have d : (of M).det ≠ 0 := fun d => let ⟨c, p, q⟩ := exists_vecMul_eq_zero_iff.2 d; by simpa [p, q] using H c
  have := val_det_le NormedField.valuation (M := (of M)⁻¹) (C := fun _ => 1 / pw (n * η)) fun i j => (nnnorm_le_pi_nnnorm ((of M)⁻¹ i) j).trans <| by
    grw [le_div_iff₀ (negPower_pos _), H, ← mul_apply_eq_vecMul, nonsing_inv_mul _ d.isUnit]
    exact pi_nnnorm_le_iff.2 fun j => by rw [one_apply]; split <;> simp
  simpa [inv_le_inv₀, d, negPower_pow] using this

end SteinbergForms.Leaf
