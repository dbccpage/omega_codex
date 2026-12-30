import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.DivisionByFlag
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.Marginal

noncomputable section
namespace GaussianFoundations.Nullstellensatz.DeFinettiTheory
open Galois Equiv GaussianFoundations.Flag Real Finset

variable {K : Lin} [Tensor K] {P : Spins} {a b q : ℝ} {m k v : ℕ} {σ : RankOneConstantFlag K} {A : Finset ℕ}

def key {P : Shape} (j : ℕ) (M : Model P K) : ℝ := j * entropy (M.y (some (j + 1))) +
  ∑ v ∈ range (j + 1), cross (M.y (some (j + 1))) (img (perm (P.move (swap v j))) (M.y (some j))) + entropy (M.y (some 0))

theorem rising_key {P : Shape} (j) : Rising (key (P := P) (K := K) j) :=
  (((Rising.entropy _).mul j.cast_nonneg).add (.sum (fun _ => .cross ..) _)).add (.entropy _)

variable (P) in
abbrev shape (a0 : 0 < a) (ab : a ≤ b) : Shape where
  toSpins := P
  lo o := 2⁻¹ * o.elim b⁻¹ ((a / b) ^ ·)
  hi o := o.elim a⁻¹ ((b / a) ^ ·)
  pos o := by have := a0.trans_le ab; cases o <;> dsimp <;> positivity
  Rel o o' c := o = some 0 ∧ o' = some 1 ∧ b / a = c ∨ o = some 1 ∧ o' = none ∧ b = c

theorem smul_le_iff {y z : RankOneConstantFlag K} (a0 : 0 < a) : a • y ≤ z ↔ y ≤ a⁻¹ • z := by
  have := inv_pos.2 a0
  constructor <;> intro l
  exacts [by simpa [Flag.smul_smul _ this.le a0.le, a0.ne'] using smul_mono a⁻¹ l, by simpa [Flag.smul_smul _ a0.le this.le, a0.ne'] using smul_mono a l]

variable (P m σ) in
def H (k : ℕ) : ℝ := entropy (marginal P m σ (range k))

variable [Complete K] (h : P.Exchangeable a b m σ) (a0 : 0 < a) (ab : a ≤ b)
include h

theorem entropy_marginal (l : #A ≤ m) : entropy (marginal P m σ A) = H P m σ #A := by
  obtain ⟨g, e⟩ := exists_image_range (A := A) rfl
  conv_lhs => rw [← e, marginal_image h (by simpa), entropy, (Map.isEmb_ofEmb _).law]
  rfl

theorem cross_marginal (l : #A < m) (n : v ∉ A) : cross (marginal P m σ (insert v A)) (marginal P m σ A) = -H P m σ #A := by
  have p := pos_marginal h l.le
  obtain ⟨φ, s, e, -⟩ := p.logFlag_spec.2
  obtain ⟨_, -, _, k⟩ := pos_marginal h (A := insert v A) (by simpa [n])
  rw [← entropy_marginal h l.le, ← cross_self, p.cross_eq, p.cross_eq, e, ← shadow_marginal h l n, pair_shadow_comp k]

include a0 ab

theorem marginal_between (l : #A < m) (n : v ∉ A) : (a / b) • marginal P m σ A ≤ marginal P m σ (insert v A) ∧
    marginal P m σ (insert v A) ≤ (b / a) • marginal P m σ A ∧ ∃ τ, IsState (P.sites A) τ ∧
      b⁻¹ • marginal P m σ A ≤ τ ∧ τ ≤ a⁻¹ • marginal P m σ A ∧ marginal P m σ (insert v A) ≤ b • τ := by
  have b0 := a0.trans_le ab
  obtain ⟨τ, s, l₁, l₂⟩ := marginal_bounds h l n
  obtain ⟨_, -, _, k⟩ := pos_marginal h (A := insert v A) (by simpa [n])
  obtain ⟨_, k'⟩ := s.bounded
  have m₁ := shadow_mono (lawSupportedIn_const_smul k' a0.le) k l₁ (P.sites A)
  have m₂ := shadow_mono k (lawSupportedIn_const_smul k' b0.le) l₂ (P.sites A)
  rw [shadow_marginal h l n, shadow_smul k' (by positivity), shadow_eq_self s.on] at m₁ m₂
  rw [smul_le_iff a0] at m₁; rw [← inv_inv b, ← smul_le_iff (inv_pos.2 b0)] at m₂
  refine ⟨?_, ?_, τ, s, m₂, m₁, l₂⟩ <;> rw [div_eq_mul_inv, ← Flag.smul_smul _ (by positivity) (by positivity)]
  exacts [(smul_mono a m₂).trans l₁, l₂.trans (smul_mono b m₁)]

theorem marginal_union {j n : ℕ} (l : #A + n ≤ m) (d : ∀ v ∈ A, n ≤ v) : (a / b) ^ j • marginal P m σ A ≤ marginal P m σ (range (min j n) ∪ A) ∧
    marginal P m σ (range (min j n) ∪ A) ≤ (b / a) ^ j • marginal P m σ A := by
  have b0 := a0.trans_le ab
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ', ← Flag.smul_smul _ (by positivity) (by positivity), ← Flag.smul_smul _ (by positivity) (by positivity)]
    refine And.imp (smul_mono _ ih.1).trans (smul_mono _ ih.2).trans' ?_
    have c := card_union_le (range (min j n)) A; rw [card_range] at c
    obtain k | k := lt_or_ge j n
    · rw [min_eq_left k.le] at c ⊢; rw [min_eq_left k, range_add_one, insert_union]
      exact (marginal_between h a0 ab (by omega) (by grind)).imp_right And.left
    rw [show min (j + 1) n = min j n by omega]
    have p := (pos_marginal h (A := range (min j n) ∪ A) (by omega)).isWeight
    rw [smul_le_iff (by positivity), inv_div, and_self]
    refine fun t => (?_ : _ ≤ _).trans (Flag.smul_apply _ (by positivity) t).ge
    obtain t0 | t0 := le_total t 0
    exacts [le_top.trans (p.eq_top (div_nonpos_of_nonpos_of_nonneg t0 (by positivity))).ge, Flag.antitone _ (div_le_self t0 ((one_le_div a0).2 ab))]

omit h

variable (m σ) in
structure Conditioned (k : ℕ) (q : ℝ) (E : (Model (shape P a0 ab) K → ℝ) →ₗ[ℝ] ℝ) : Prop where
  mono : Monotone E
  one : E 1 ∈ Set.Icc 1 q
  mean (o) : E (fun M => (M.y o).mean) = 1
  entropy : E (fun M => entropy (M.y (some 1))) - E (fun M => entropy (M.y (some 0))) = H P m σ (k + 1) - H P m σ k
  key {j} : k + j < m → j * H P m σ (k + j + 1) - (j + 1) * H P m σ (k + j) + H P m σ k ≤ E (key j)
  pair {d C} : P.IsTest d C → k + d ≤ m → pair σ C ≤ E fun M => pair (M.y (some d)) (img M.i.toEmb C)

include h in
theorem exists_conditioned [FlatTheory] (rich : Rich K) (l : k < m) (q1 : 1 < q) (q2 : q ≤ 2) : ∃ E, Conditioned (P := P) m σ a0 ab k q E := by
  obtain ⟨n, n1, e⟩ : ∃ n, 1 ≤ n ∧ k + n = m := ⟨m - k, by omega⟩
  let A := Ico n m
  have cA : #A = k := by simp [A]; omega
  have card {j} (l : j ≤ n) : #(range j ∪ A) = k + j := by rw [card_union_of_disjoint (disjoint_left.2 (by grind)), cA, card_range, add_comm]
  have small j : #(range (min j n) ∪ A) ≤ m := by rw [card (by simp)]; omega
  have zero : 0 ∉ A := by grind
  obtain ⟨l₁, -, τ, sτ, l₂, l₃, l₄⟩ := marginal_between h a0 ab (cA ▸ l) zero
  let z (o : Option ℕ) := o.elim τ fun j => marginal P m σ (range (min j n) ∪ A)
  have zj {j} (l : j ≤ n) : z (some j) = marginal P m σ (range j ∪ A) := by simp [z, l]
  have z0 : z (some 0) = marginal P m σ A := by simp [z]
  have z1 : z (some 1) = marginal P m σ (insert 0 A) := by simp [z, n1]
  have st j := isState_marginal h (small j)
  have s := isState_marginal h (cA ▸ l.le)
  have sh : IsShadow (On (P.sites {0})ᶜ ·) (z (some 1)).meanOn (marginal P m σ A) := by
    obtain ⟨o, ⟨_, k⟩, -⟩ := isState_marginal h (A := insert 0 A) (by simpa [zero, cA])
    have := (shadow_spec k o (P.sites A)).1
    rw [shadow_marginal h (cA ▸ l) zero, ← z1] at this
    refine this.restrict (fun Z o => On.mono o ?_) fun t => P.on_compl (s.on t)
    rw [coe_insert, Set.insert_eq, P.sites_union]; grind
  have b0 := a0.trans_le ab
  have bd j := marginal_union h a0 ab (A := A) (n := n) (j := j) (by omega) (by grind)
  obtain ⟨E, B, mono, one, mean, ent, cr, pr, le⟩ := exists_quotients (P := shape P a0 ab) (z := z) rich (P.countable_sites A) (P.disjoint_sites (by simpa using zero))
    (pos_marginal h (cA ▸ l.le)) s.on
    (by rintro (_ | j) t; exacts [On.inl (sτ.on t), P.sites_union .. ▸ P.on_mono ((st j).on t) (by simp; grind)])
    (by rintro (_ | j); exacts [by simpa [z] using l₂, by simpa [z] using (bd j).1])
    (by rintro (_ | j); exacts [⟨by dsimp; positivity, l₃⟩, ⟨by dsimp; positivity, (bd j).2⟩])
    (by rintro _ _ _ (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩); exacts [by rwa [z0, z1, ← inv_div, ← smul_le_iff (by positivity)], z1 ▸ l₄]) sh q1 q2
  have m1 o : (z o).mean = 1 := by cases o; exacts [sτ.mean, (st _).mean]
  have Hj {j} (l : j ≤ n) : entropy (z (some j)) = H P m σ (k + j) := by rw [zj l, entropy_marginal h (by rw [card l]; omega), card l]
  have B0 j : B (some j) ≤ B (some 0) := le _ _ (by simp [m1]) fun t => by
    rw [z0, ← pair_ind, ← pair_ind]
    exact pair_marginal_le h (small j) ((isLat_class _).ind (P.on_compl (s.on t)))
  refine ⟨E, mono, by simpa [s.mean] using one, fun o => (mean o).trans (m1 o), ?_, fun {j} l => ?_, fun {d C} t l => le_trans ?_ (pr _ C fun s => P.off_mono (t.on s))⟩
  · rw [ent, ent, Hj n1, Hj n.zero_le, (B0 1).antisymm (le _ _ (by simp [m1]) fun t => z0 ▸ (sh.eq t).ge)]; simp
  · have c v (hv : v ∈ range (j + 1)) : -H P m σ (k + j) - B (some (j + 1)) ≤
        E fun M => cross (M.y (some (j + 1))) (img (perm (P.move (swap v j))) (M.y (some j))) := by
      refine le_trans (sub_le_sub_right (Eq.ge ?_) _) (cr _ (some j) _ (P.move_fix (by grind)))
      have c := card (j := j) (by omega)
      have c' := (card_image_of_injective _ (swap v j).injective).trans c
      have mem i : i ∈ (range j ∪ A).image (swap v j) ↔ swap v j i ∈ range j ∪ A := by rw [← (swap v j).injective.mem_finset_image (a := swap v j i)]; simp only [swap_apply_self]
      rw [zj (by omega), zj (by omega), ← marginal_image h (by omega), ← c', ← cross_marginal h (v := v) (by omega) (by rw [mem]; grind)]
      congr 2; ext i; rw [mem_insert, mem]; clear * - hv l e; grind
    have e : key (P := shape P a0 ab) (K := K) j = (j : ℝ) • (fun M => entropy (M.y (some (j + 1)))) + ∑ v ∈ range (j + 1),
        (fun M => cross (M.y (some (j + 1))) (img (perm (P.move (swap v j))) (M.y (some j)))) + fun M => entropy (M.y (some 0)) := by ext; simp [key]
    replace c := sum_le_sum c
    rw [e, map_add, map_add, map_smul, map_sum, ent, ent, Hj (by omega), Hj n.zero_le]
    simp only [sum_const, card_range, nsmul_eq_mul, smul_eq_mul, add_zero, ← add_assoc k, Nat.cast_succ] at c ⊢
    linarith [B0 (j + 1)]
  have u : Ico d n ∪ (range d ∪ A) = range m := by clear * - l e; grind
  have := pair_marginal_le h (B := Ico d n) (A := range d ∪ A) (by simp [u]) fun s => P.off_mono (t.on s)
  rwa [u, marginal_range h, ← zj (by omega)] at this

end GaussianFoundations.Nullstellensatz.DeFinettiTheory
