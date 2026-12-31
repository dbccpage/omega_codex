import Gln.GaussianModel.FormsAsCovers.SheafTests.DegreeNorms

namespace FormsAsCovers.Tests.Sheaves
open MvPolynomial (X)
variable {P : Type} (T : Sheaves P) (S V D : P → ℝ) (t : T.Ob → ℝ)

structure Flat (u : P → ℝ) : Prop where
  div : u ∈ T.Div
  nef (a : ℝ) : ∃ v ∈ T.Nef, ∀ M, T.LiesOn S M → T.twist (a • u) M = T.twist v M

def Slight : Prop := ∀ n : ℕ, ∃ c ≥ 0, ∀ M, T.LiesOn S M → T.Kills ((n : ℝ) • D) M → |t M| ≤ c * T.mass (T.cone V M)

structure Keeps : Prop where
  eff : T.Eff V
  retract : ∃ c ≥ 0, ∀ D M, T.Eff D → T.LiesOn S M → T.Kills D M → T.mass M ≤ c * T.mass (T.cone D M)
  add {D D' t} : T.Eff D → T.Eff D' → T.Additive (T.LiesOn S) t → T.Slight S V D t → T.Slight S V D' t → T.Slight S V (D + D') t

variable {T S V D t} {s χ : T.Ob → ℝ} {u v D' : P → ℝ} {a : ℝ} {A B C M : T.Ob}

theorem Flat.zero : T.Flat S 0 := ⟨zero_mem _, fun _ => ⟨0, by simp⟩⟩

theorem Flat.neg (h : T.Flat S u) : T.Flat S (-u) := ⟨neg_mem h.1, fun a => by simpa using h.2 (-a)⟩

theorem Flat.add (h : T.Flat S u) (k : T.Flat S v) : T.Flat S (u + v) := ⟨add_mem h.1 k.1, fun a =>
  let ⟨x, n, e⟩ := h.2 a; let ⟨y, n', e'⟩ := k.2 a
  ⟨x + y, add_mem n n', fun M m => by
    rw [smul_add, T.twist_add (T.Div.smul_mem _ h.1) (T.Div.smul_mem _ k.1), e _ ((thick_liesOn S).twist _ m), e' M m, T.twist_add (mem_div n) (mem_div n')]⟩⟩

theorem Flat.smul (h : T.Flat S u) (_ : 0 ≤ a) : T.Flat S (a • u) := ⟨T.Div.smul_mem _ h.1, fun b => mul_smul b a u ▸ h.2 _⟩

theorem Flat.nsmul (h : T.Flat S u) (n : ℕ) : T.Flat S (n • u) := Nat.cast_smul_eq_nsmul ℝ n u ▸ h.smul n.cast_nonneg

theorem Flat.mass_le (h : T.Flat S u) (m : T.LiesOn S M) : T.mass (T.twist u M) ≤ T.cost 1 * T.mass M := by
  obtain ⟨x, n, e⟩ := h.2 1
  obtain ⟨y, n', e'⟩ := h.2 (-1)
  simp only [neg_smul, one_smul] at e e'
  refine e M m ▸ T.mass_twist (v := -y) le_rfl (by simpa using add_mem T.nef n) (by simpa using add_mem T.nef n') ?_
  have := congrArg (T.twist (-y)) (e' _ ((thick_liesOn S).twist u m))
  simpa only [← T.twist_add h.neg.1 h.1, ← T.twist_add (neg_mem (mem_div n')) (mem_div n'), neg_add_cancel, T.twist_zero, ← e M m] using this.symm

theorem Flat.eventually {Y : Space P} (s : S ∈ Y.Div) (d : u ∈ Y.Div) (f : Y.FlatOn {p | 0 < S p} u) : ∀ᶠ T : Sheaves P in Y.rich, T.Flat S u := by
  have k {u} (d : u ∈ Y.Div) (f : Y.ConvexOn {p | 0 < S p} u) :
      ∀ᶠ T : Sheaves P in Y.rich, ∀ a ≥ (0 : ℝ), ∃ v ∈ T.Nef, ∀ M, T.LiesOn S M → T.twist (a • u) M = T.twist v M := by
    obtain ⟨v, c, e⟩ := f
    filter_upwards [Y.eventually_eff s, Y.eventually_div d, Y.eventually_nef c, Y.eventually_div (Y.sup_div d (Y.mem_div c))] with T s d c m a p
    refine ⟨a • v, T.Nef.smul_mem p c, fun M on => twist_congr (by rwa [liesOn_sup_zero]) s (T.Div.smul_mem _ d) (T.Div.smul_mem _ (mem_div c)) ?_
      fun p l => congrArg (a * ·) (e (by simpa using l))⟩
    convert T.Div.smul_mem a m using 1
    exact funext fun _ => (mul_max_of_nonneg _ _ p).symm
  filter_upwards [Y.eventually_div d, k d f.1, k (neg_mem d) f.2] with T d x y
  exact ⟨d, fun a => (le_total 0 a).elim (x a) fun l => by simpa using y (-a) (neg_nonneg.2 l)⟩

theorem Flat.test_twist (h : T.Flat S u) (t : T.IsTest (T.LiesOn S) a χ) (m : T.LiesOn S M) : χ (T.twist u M) = χ M := by
  let Q := T.LiesOn S
  have q : T.IsThick Q := thick_liesOn S
  have key (a χ) (t : T.IsTest Q a χ) (z : ∀ M, Q M → T.act ((1 - T.shift u) ^ 2) χ M = 0) (M) (m : Q M) : T.act (1 - T.shift u) χ M = 0 := by
    have ap (χ M) : T.act (1 - T.shift u) χ M = χ M - χ (T.twist u M) := by simp [act_shift h.div]
    simp only [sq, map_mul, Module.End.mul_apply, ap] at z ⊢
    have e (n : ℕ) : χ (T.twist (n • u) M) - χ (T.twist u (T.twist (n • u) M)) = χ M - χ (T.twist u M) ∧
        χ M - χ (T.twist (n • u) M) = n * (χ M - χ (T.twist u M)) := by
      induction n with
      | zero => simp [T.twist_zero]
      | succ n ih =>
        have := z _ (q.twist (n • u) m)
        rw [succ_nsmul', T.twist_add h.div (h.nsmul n).div, Nat.cast_succ]
        constructor <;> linarith [ih.1, ih.2]
    refine eq_zero_of_bounded (b := |χ M| + a * (T.cost 1 * T.mass M)) fun n => (e n).2 ▸ (abs_sub ..).trans ?_
    grw [t.le (q.twist (n • u) m), (h.nsmul n).mass_le m]
    exact t.nonneg
  have (n : ℕ) (k : (1 - T.shift u) ^ (n + 1) ∈ q.kernel) : 1 - T.shift u ∈ q.kernel := by
    induction n with
    | zero => simpa using k
    | succ n ih =>
      refine ih fun c χ t M m => ?_
      rw [pow_succ', map_mul]
      refine key _ _ (q.exists_act t _).choose_spec (fun M m => ?_) M m
      rw [← Module.End.mul_apply, ← map_mul, ← pow_add, add_comm]
      exact k t m
  have := this (2 * T.C) (pow_succ (1 - T.shift u) _ ▸ Ideal.mul_mem_right _ _ (q.triv_le (pow_mem_triv u))) t m
  simp [act_shift h.div] at this
  linarith

theorem mass_third (e : T.Ext A B C) : T.mass C ≤ T.mass A + T.mass B := by
  obtain ⟨A', e, m, -⟩ := T.rotate e
  linarith [T.mass_ext e]

theorem exists_mass_cone (e : T.Eff D) : ∃ c ≥ 0, ∀ M, T.mass (T.cone D M) ≤ c * T.mass M := by
  obtain ⟨R, l, d⟩ := exists_dom e.1
  exact ⟨T.cost R + 1, by linarith [cost_cut_constant_pos (T := T) l], fun M => by linarith [mass_third (T.ext_cone e M), d.neg.mass_le l M]⟩

theorem eff_smul (e : T.Eff D) (p : 0 ≤ a) : T.Eff (a • D) := ⟨T.Div.smul_mem _ e.1, smul_nonneg p e.2⟩

theorem exists_cone_smul (e : T.Eff V) (n : ℕ) : ∃ c ≥ 0, ∀ M, T.mass (T.cone ((n + 1 : ℝ) • V) M) ≤ c * T.mass (T.cone V M) := by
  obtain ⟨R, l, d⟩ := exists_dom e.1
  have p := cost_cut_constant_pos (T := T) l
  induction n with
  | zero => exact ⟨1, zero_le_one, by simp⟩
  | succ n ih =>
    obtain ⟨c, q, h⟩ := ih
    refine ⟨T.cost R * c + 1, by positivity, fun M => ?_⟩
    rw [add_smul, one_smul, Nat.cast_succ]
    grw [T.mass_ext (T.cone_add (eff_smul e (by positivity)) e M), d.neg.mass_le l, h]
    linarith

namespace Slight

theorem of_le (h : T.Slight S V D t) (c : ℝ) (hc : 0 ≤ c) (l : ∀ p, 0 < D' p → D' p ≤ c * D p) : T.Slight S V D' t := fun n =>
  (h (n * ⌈c⌉₊)).imp fun _ h => ⟨h.1, fun M m k => h.2 M m <| T.kills_mono k fun p q => by
    have q := pos_of_mul_pos_right q n.cast_nonneg
    have := pos_of_mul_pos_right (q.trans_le (l p q)) hc
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
    grw [l p q, ← Nat.le_ceil]⟩

theorem congr (h : T.Slight S V D t) (e : ∀ M, T.LiesOn S M → T.LiesOn D M → s M = t M) : T.Slight S V D s := fun n =>
  (h n).imp fun _ h => ⟨h.1, fun M m k => e M m ⟨n, k⟩ ▸ h.2 M m k⟩

theorem zero : T.Slight S V D 0 := fun _ => ⟨0, le_rfl, by simp⟩

theorem add (h : T.Slight S V D t) (k : T.Slight S V D s) : T.Slight S V D (t + s) := fun n =>
  let ⟨a, p, h⟩ := h n; let ⟨b, q, k⟩ := k n
  ⟨a + b, add_nonneg p q, fun M m l => (abs_add_le ..).trans (by linarith [h M m l, k M m l])⟩

theorem smul (h : T.Slight S V D t) (a : ℝ) : T.Slight S V D (a • t) := fun n =>
  let ⟨c, p, h⟩ := h n
  ⟨|a| * c, by positivity, fun M m l => by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (h M m l) (abs_nonneg a)⟩

theorem sum {ι : Type*} {s : Finset ι} {t : ι → T.Ob → ℝ} (h : ∀ i ∈ s, T.Slight S V D (t i)) : T.Slight S V D (∑ i ∈ s, t i) :=
  s.sum_induction _ _ (fun _ _ => add) zero h

end Slight

namespace Keeps
variable (k : T.Keeps S V)
include k

theorem slight_self (h : T.IsTest (T.LiesOn S) a t) : T.Slight S V V t := fun n => by
  obtain ⟨c, p, r⟩ := k.retract
  obtain ⟨b, q, l⟩ := exists_cone_smul k.eff n
  have := h.nonneg
  refine ⟨a * (c * b), by positivity, fun M m z => ?_⟩
  grw [h.le m, r ((n + 1 : ℝ) • V) M (eff_smul k.eff (by positivity)) m
    (T.kills_mono z fun p _ => mul_le_mul_of_nonneg_right (by simp) (k.eff.2 p)), l]
  linarith

theorem slight_X (h : T.IsTest (T.LiesOn S) a χ) (e : T.Eff u) {n : ℕ} (l : ∀ p, 2 * u p ≤ n * V p) : T.Slight S V D (T.op (X u) χ) := fun _ => by
  have q := thick_liesOn (T := T) S
  obtain ⟨b, t⟩ := q.exists_act h (T.todd u)
  obtain ⟨c, p, s⟩ := k.slight_self t n
  obtain ⟨d, _, r⟩ := exists_mass_cone e
  refine ⟨c * d, by positivity, fun M m _ => ?_⟩
  rw [op_X, log, map_mul, Module.End.mul_apply, q.act_cone t.additive e m]
  grw [s _ (q.cone e m) (T.kills_mono (T.kills_cone e M) fun p _ => l p), T.cone_comm k.eff e, r]
  linarith

end Keeps
end FormsAsCovers.Tests.Sheaves
