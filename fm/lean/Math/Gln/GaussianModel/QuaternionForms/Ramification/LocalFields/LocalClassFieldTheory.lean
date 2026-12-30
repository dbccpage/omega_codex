import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.LubinTateCharacter
import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.TowerBreaks

noncomputable section
namespace QuaternionForms.Local.Fields
open WeilGroup Subgroup MulAction
open scoped commutatorElement
variable {p : ℕ} [hp : Fact p.Prime] {a x π : PadicAlgCl p} {J : Subgroup (WeilGroup p)} {w θ τ : WeilGroup p} {f m n : ℕ}

def level (J : Subgroup 𝕎) (f : ℕ) (π : 𝕂) (m : ℕ) : Subgroup 𝕎 := fixingSubgroup 𝕎 {x | Tors f π m x} ⊓ J

theorem mem_level : w ∈ level J f π m ↔ (∀ x, Tors f π m x → w • x = x) ∧ w ∈ J := and_congr_left' (mem_fixingSubgroup_iff _)

namespace Base
variable (b : Base J θ f π)
include b

theorem level_succ (r : Prim f π n x) : level J f π (n + 1) = stabilizer 𝕎 x ⊓ J := Subgroup.ext fun w => mem_level.trans <|
  and_congr_left fun m => ⟨fun h => h x r.tors, b.char_eq m J.one_mem r⟩

theorem tower : Tower J (p ^ f) (level J f π) := by
  have zero : level J f π 0 = J := by ext; simp [mem_level, Tors]
  have j : ∀ n, Inertial (level J f π n)
    | 0 => zero.symm ▸ b.inertial
    | n + 1 => let ⟨x, r⟩ := b.exists_prim n; b.level_succ r ▸ b.inertial.adjoin x
  refine ⟨zero, pow_pos hp.1.pos _, j, fun n => ?_, fun n => ?_⟩ <;> obtain ⟨x, r⟩ := b.exists_prim n
  · rw [b.level_succ r, (b.eisenstein r).2.1]
  refine ((j _).oneBreak_iff (b.level_succ r ▸ (b.eisenstein r).1) (j n) fun w m =>
    mem_level.2 ⟨fun y k => (mem_level.1 m).1 y (k.mono n.le_succ), m.2⟩).2 fun w m k => ?_
  have pos : 0 < ‖w • x - x‖ := norm_sub_pos_iff.2 fun e => k (b.level_succ r ▸ ⟨e, m.2⟩)
  have e := (mem_level.1 m).1 (lub f π x) r.tors
  rw [smul_lub, b.fixes m.2, lub, lub] at e
  have := norm_eq_of_near (x := -(w • x - x) ^ p ^ f) (y := π * (w • x - x)) <| by
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ (add_pow_near le_rfl (sub_le (norm_act w x).le le_rfl) f)) ?_
    · rw [add_sub_cancel]; congr 1; linear_combination -e
    · rw [norm_mul]
      exact (mul_lt_of_lt_one_right (mul_pos norm_p_pos pos) (pow_lt_one₀ (norm_nonneg _) (b.tors_lt r.tors) b.pred_ne)).trans_le (by gcongr; exact b.p_le)
  rw [norm_neg, norm_pow, norm_mul, ← pow_sub_one_mul (pow_ne_zero _ hp.1.ne_zero), mul_left_inj' pos.ne', ← b.norm_prim r, pow_mul,
    pow_left_inj₀ pos.le (by positivity) b.pred_ne] at this
  exact_mod_cast this

theorem mem_level_iff (k : w ∈ J) (h : Mult f π n (w • ·) a) (l : m ≤ n) : w ∈ level J f π m ↔ ‖a - 1‖ ≤ ‖π‖ ^ m := by
  refine ⟨fun k => (h.mono b l).unique b (.one (mem_level.1 k).1), fun e => ?_⟩
  cases m
  exacts [b.tower.zero.ge k, mem_level.2 ⟨b.char_injective k J.one_mem ((h.mono b l).near e) (.one (by simp)), k⟩]

theorem char_inv (k : w ∈ J) (h : Mult f π (n + 1) (w • ·) a) : ‖a‖ = 1 ∧ Mult f π (n + 1) (w⁻¹ • ·) a⁻¹ := by
  obtain ⟨c, -, s⟩ := b.exists_char (inv_mem k) n
  have l := (b.char_mul s.mult h k).unique b (.one (by simp))
  have u : ‖a‖ = 1 := (h.le b).antisymm <| by
    simpa only [norm_eq_of_near (y := 1) (l.trans_lt (by simpa using pow_lt_one₀ b.pos.le b.lt n.succ_ne_zero)), norm_one]
      using mul_le (s.mult.le b) (le_refl ‖a‖)
  exact ⟨u, s.mult.near (by rwa [← one_div, sub_div' (by rintro rfl; simp at u), norm_div, u, div_one])⟩

theorem char_commutator (t : τ ∈ normalizer (J : Set 𝕎)) (fix : θ • τ • π = τ • π) (m : w ∈ J) (h : Mult f π (n + 1) (w • ·) a) :
    Mult f π (n + 1) (⁅τ, w⁆ • ·) (τ • a / a) := div_eq_mul_inv (τ • a) a ▸ b.char_mul (b.char_conj t fix m h) (b.char_inv m h).2 (inv_mem m)

theorem centralises (t : τ ∈ normalizer (J : Set 𝕎)) (fix : ∀ a ∈ ground J θ, τ • a = a) : Centralises τ J (level J f π (n + 1)) := fun w m => by
  obtain ⟨a, k, h⟩ := b.exists_char m n
  refine (b.mem_level_iff (J.mul_mem (conj_mem t m) (inv_mem m))
    (b.char_commutator t (by rw [fix π (mem_ground.2 ⟨b.mem, b.fix⟩), b.fix]) m h.mult) le_rfl).2 ?_
  rw [fix a k, div_self (norm_pos_iff.1 ((b.char_inv m h.mult).1 ▸ one_pos))]; simp

theorem exists_up (mem : a ∈ ground J θ) (unit : ‖a‖ = 1) (l : ‖a - 1‖ ≤ ‖π‖ ^ m) (n) :
    ∃ w ∈ up (ramificationGroup p) J (m + 1), Mult f π (m + n + 1) (w • ·) a := by
  obtain ⟨w, k, h⟩ := b.char_surjective mem unit (m + n)
  obtain ⟨g, i, v, j, rfl⟩ := b.tower.exists_mul ((b.mem_level_iff k h (by omega)).2 l) (n + 1)
  exact ⟨g, i, h.congr fun x r => by rw [mul_smul, (mem_level.1 j).1 x r]⟩

end Base

theorem Inertial.move_pow {H : Subgroup 𝕎} {b j : ℕ} (k : Inertial J) (u : Uniformiser (fixed J) π) (h : Inertial H) (le : J ≤ H)
    (normal : H ≤ normalizer (J : Set 𝕎)) (prime : (J.relIndex H).Prime) (one : OneBreak (up (ramificationGroup p) H) J (b + 1))
    (slope : b = if J.relIndex H = p then 1 else 0) (cop : ¬J.relIndex H ∣ j) (m : τ ∈ H) (out : τ ∉ J) :
    ‖τ • π ^ j - π ^ j‖ = ‖π‖ ^ (j + b) := by
  have key (w) (m : w ∈ H) (out : w ∉ J) : ‖w • π / π - 1‖ = ‖π‖ ^ b := by
    rw [div_sub_one u.ne, norm_div, (k.oneBreak_iff u h le).1 one w m out, Real.rpow_add_one u.pos.ne']; simp [u.ne]
  suffices ‖(τ • π / π) ^ j - 1‖ = ‖π‖ ^ b by
    rw [pow_add, ← this, ← norm_pow, ← norm_mul, mul_sub_one, ← mul_pow, mul_div_cancel₀ _ u.ne, smul_pow']
  split_ifs at slope with e <;> subst slope
  · rw [norm_pow_sub_one (by simpa [key τ m out] using u.lt) (by rwa [e] at cop), key τ m out]
  have unit : ‖τ • π / π‖ ≤ 1 := by simp [u.ne]
  have near (i : ℕ) : ‖τ ^ i • π / π - (τ • π / π) ^ i‖ < 1 := by
    induction i with
    | zero => simp [u.ne]
    | succ i ih =>
      convert (mul_near (by rwa [norm_act]) (pow_le unit i) le_sup_left le_sup_right).trans_lt
        (max_lt (inertia_near (h.le (pow_mem m i)) unit) ih) using 3
      · rw [smul_div₀', div_mul_div_cancel₀ ((smul_ne_zero_iff_ne _).2 u.ne), pow_succ, mul_smul]
      · exact pow_succ' _ _
  refine (sub_le (pow_le unit j) norm_one.le).eq_of_not_lt fun l => (near_lt (near j) l).ne (key _ (pow_mem m j) fun mem => out ?_)
  have := (normal_subgroupOf_iff_le_normalizer le).2 normal
  have mem' : τ ^ J.relIndex H ∈ J := (J.subgroupOf H).pow_index_mem ⟨τ, m⟩
  obtain ⟨r, s, e⟩ := (prime.coprime_iff_not_dvd.2 cop).isCoprime
  rw [← zpow_one τ, ← e, zpow_add, zpow_mul', zpow_mul', zpow_natCast, zpow_natCast]
  exact mul_mem (zpow_mem mem' _) (zpow_mem mem _)

theorem _root_.QuaternionForms.Local.exists_abelian (o : IsOpen (J : Set (WeilGroup p))) (le : J ≤ ramificationGroup p 0) (t : θ ∈ normalizer (J : Set (WeilGroup p)))
    (d : deg θ = f) (pos : 0 < f) (n : ℕ) : ∃ K ≤ J, IsOpen (K : Set (WeilGroup p)) ∧ Centralises θ J K ∧ (∀ a ∈ J, Centralises a J K) ∧
      Below (up (ramificationGroup p) J) K (n + 1) ∧ p ^ f - 1 ≤ K.relIndex (up (ramificationGroup p) J (n + 1)) ∧
      ∀ J₀ ≤ ramificationGroup p 0, ∀ b j : ℕ, J ≤ J₀ → J₀ ≤ normalizer (J : Set (WeilGroup p)) → (J.relIndex J₀).Prime → Centralises θ J₀ J →
        OneBreak (up (ramificationGroup p) J₀) J (b + 1) → b = (if J.relIndex J₀ = p then 1 else 0) → ¬J.relIndex J₀ ∣ j → n = j + b →
        ∀ τ ∈ J₀, τ ∉ J → ∀ g ∈ up (ramificationGroup p) J (n + 1), ∃ h ∈ up (ramificationGroup p) J (j + 1), g⁻¹ * ⁅τ, h⁆ ∈ K := by
  have k : Inertial J := ⟨o, le.trans inf_le_left⟩
  obtain ⟨π, u, fix⟩ := k.exists_uniformiser_fixed t d pos
  have B : Base J θ f π := ⟨u, k, t, d, pos, fix⟩
  have T := B.tower
  refine ⟨_, T.le (n + 1), (T.inertial _).isOpen, B.centralises t fun a m => (mem_ground.1 m).2,
    fun w m => B.centralises (le_normalizer m) fun a k => mem_fixed.1 k.1 w m, mod_cast T.below (n + 1), by rw [T.last_index]; split_ifs <;> omega, ?_⟩
  rintro H top b j le normal prime central one slope cop rfl τ m out g high
  have size := k.move_pow u ⟨isOpen_mono le o, top.trans inf_le_left⟩ le normal prime one slope cop m out
  have fix' : θ • τ • π = τ • π := by
    have := mem_fixed.1 (smul_mem_fixed (normal m) u.mem) _ (central τ m)
    simpa only [commutatorElement_def, mul_smul, inv_smul_smul, B.fix'] using this
  have mem := pow_mem (mem_ground.2 ⟨u.mem, fix⟩) j
  have mem' : τ • π ^ j - π ^ j ∈ ground J θ := sub_mem (smul_pow' τ π j ▸ pow_mem (mem_ground.2 ⟨smul_mem_fixed (normal m) u.mem, fix'⟩) j) mem
  obtain ⟨c, hc, char⟩ := B.exists_char (up_le high) (j + b)
  have near := (B.mem_level_iff (up_le high) char.mult (Nat.le_succ _)).1 (T.below _ _ (lt_add_one _) high)
  obtain ⟨y, hy, l, e⟩ : ∃ y ∈ ground J θ, ‖y‖ ≤ 1 ∧ y * (τ • π ^ j - π ^ j) = c - 1 := ⟨_, div_mem (sub_mem hc (one_mem _)) mem',
    by rwa [norm_div, size, div_le_one (pow_pos u.pos _)], div_mul_cancel₀ _ (norm_pos_iff.1 (size ▸ pow_pos u.pos _))⟩
  obtain ⟨z, teich, l⟩ := exists_teich l
  have hz := teich.mem l hy
  have deep := mul_le teich.le (norm_pow π j).le
  have small := deep.trans (pow_le_of_le_one u.pos.le u.lt.le (by rintro rfl; simp at cop))
  have unit : ‖1 + z * π ^ j‖ = 1 := (norm_eq_of_near (y := 1) (by simpa using small.trans_lt u.lt)).trans norm_one
  obtain ⟨h, low, mult⟩ := B.exists_up (m := j) (add_mem (one_mem _) (mul_mem hz mem)) unit (by simpa using deep) b
  have inside : ⁅τ, h⁆ ∈ J := J.mul_mem (conj_mem (normal m) (up_le low)) (inv_mem (up_le low))
  refine ⟨h, low, mem_level.2 ⟨fun x r => ?_, mul_mem (inv_mem (up_le high)) inside⟩⟩
  rw [mul_smul, inv_smul_eq_iff]
  refine B.char_injective inside (up_le high) ((B.char_commutator (normal m) fix' (up_le low) mult).near ?_) char.mult x r
  rw [div_sub' (norm_pos_iff.1 (unit ▸ one_pos)), norm_div, unit, div_one, pow_succ']
  convert sub_le (norm_mul_le_of_le (rev_le (u.max _ (sub_mem hy hz).1 l)) size.le) (norm_mul_le_of_le small near) using 2
  rw [smul_add, smul_one, smul_mul', teich.inertia (top m).1]; linear_combination e

theorem _root_.QuaternionForms.Local.ram_ne_bot (s : ℝ) : ramificationGroup p s ≠ ⊥ := fun e => by
  have f := isFiltration_ram p
  obtain ⟨θ, d⟩ := deg_surjective (p := p) 2
  obtain ⟨n, l⟩ := exists_nat_ge s
  obtain ⟨K, -, -, -, -, -, h, -⟩ := exists_abelian (f := 2) f.isOpen le_rfl (le_normalizer_of_normal (mem_top θ)) d two_pos n
  rw [f.up_self, le_bot_iff.1 ((f.anti (show s ≤ n + 1 by linarith)).trans e.le), relIndex_bot_right] at h
  have := Nat.pow_le_pow_left hp.1.two_le 2; omega

end QuaternionForms.Local.Fields
