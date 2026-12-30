import Gln.GaussianModel.Foundations.Laurent.TwoVariables.Poles

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology
variable {F F' : Type} [OpField F] [OpField F'] {ι : Type*} {X Y : Ser (Ser F)} {x : Ser F} {r s a b c : ℝ} {g : Sym}

def ValAt (r a : ℝ) : AddSubgroup (Ser (Ser F)) where
  carrier := {X | X ∈ Val 0 ∧ ∀ n : ℤ, coeff n X ∈ Val (a - r * n)}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_mem]
  neg_mem' := by simp

theorem mem_valAt : X ∈ ValAt r a ↔ X ∈ Val 0 ∧ ∀ n : ℤ, coeff n X ∈ Val (a - r * n) := .rfl

theorem isClosed_mem_val (x : Ser F) : IsClosed {a | x ∈ Val a} := by
  simp only [mem_val, imp_iff_not_or, not_lt, ofPred_and, ofPred_forall, ofPred_or]
  exact isClosed_const.inter (isClosed_iInter fun _ => isClosed_Iic.union isClosed_const)

theorem isClosed_mem_valAt (X : Ser (Ser F)) : IsClosed {p : ℝ × ℝ | X ∈ ValAt p.1 p.2} := by
  simp only [mem_valAt, ofPred_and, ofPred_forall]
  exact isClosed_const.inter (isClosed_iInter fun n => (isClosed_mem_val _).preimage (f := fun p : ℝ × ℝ => p.2 - p.1 * n) (by fun_prop))

namespace ValAt

theorem integral (h : X ∈ ValAt r a) : X ∈ Val 0 := h.1
theorem coeff_mem (h : X ∈ ValAt r a) (n : ℤ) : coeff n X ∈ Val (a - r * n) := h.2 n

theorem of_coeff (h : X ∈ Val c) (p : 0 ≤ c) (k : ∀ n : ℤ, c ≤ n → coeff n X ∈ Val (a - r * n)) : X ∈ ValAt r a :=
  ⟨Val.mono h p, fun n => (lt_or_ge (n : ℝ) c).elim (fun l => by simp [Val.coeff_eq_zero h l]) (k n)⟩

theorem tail (h : X ∈ ValAt r a) (k : X ∈ Val c) (l : r ≤ s) : X ∈ ValAt s (a + (s - r) * c) :=
  ⟨h.1, fun n => (lt_or_ge (n : ℝ) c).elim (fun l => by simp [Val.coeff_eq_zero k l]) fun _ => Val.mono (h.2 n) (by nlinarith)⟩

theorem mono (h : X ∈ ValAt r a) (l : b ≤ a) : X ∈ ValAt r b := ⟨h.1, fun n => Val.mono (h.2 n) (by linarith)⟩
theorem mono_radius (h : X ∈ ValAt r a) (l : r ≤ s) : X ∈ ValAt s a := by simpa using tail h h.1 l

protected theorem C (h : x ∈ Val a) : C x ∈ ValAt r a := ⟨Val.C, fun n => by by_cases n = 0 <;> simp [*]⟩
@[simp] protected theorem one : (1 : Ser (Ser F)) ∈ ValAt r 0 := by simpa using ValAt.C (r := r) (Val.one (F := F))
theorem var : algebraMap _ _ (t (Ser F)) ∈ ValAt (F := F) r r := ⟨by val, fun n => by by_cases n = 1 <;> simp [*]⟩

protected theorem mul (h : X ∈ ValAt r a) (k : Y ∈ ValAt r b) : X * Y ∈ ValAt r (a + b) := ⟨Val.mul_left h.1 k.1, fun n => by
  rw [coeff_mul (m := 0) (n := 0) (by simpa using h.1) (by simpa using k.1)]
  exact sum_mem fun i _ => Val.mul_le (h.2 _) (k.2 _) (by push_cast; linarith)⟩

theorem mul_le (h : X ∈ ValAt r a) (k : Y ∈ ValAt r b) (l : c ≤ a + b := by linarith) : X * Y ∈ ValAt r c := mono (ValAt.mul h k) l

protected theorem pow (h : X ∈ ValAt r a) (n : ℕ) : X ^ n ∈ ValAt r (n * a) := by
  induction n with
  | zero => simp
  | succ n k => exact pow_succ X n ▸ mul_le k h (by push_cast; linarith)

theorem copy (h : X ∈ ValAt r a) : g • X ∈ ValAt r a := ⟨Val.copy h.1, fun n => coeff_smul (g := g) (Val.series h.1) ▸ Val.copy (h.2 n)⟩

theorem of_approx (h : ∀ n : ℕ, ∃ Y ∈ ValAt r a, X - Y ∈ Val n) : X ∈ ValAt r a := by
  refine ⟨let ⟨Y, y, v⟩ := h 0; by simpa using add_mem (Val.mono v (by simp)) y.1, fun n => ?_⟩
  obtain ⟨Y, y, v⟩ := h (n.toNat + 1)
  exact Val.coeff_eq (n := n) v (by norm_cast; omega) ▸ y.2 n

protected theorem adicSum {f : ι → Ser (Ser F)} (h : ∀ i, f i ∈ ValAt r a) : adicSum f ∈ ValAt r a := by
  by_cases c : Converges f
  · exact of_approx fun n => let ⟨s, k⟩ := c.exists_finset n; ⟨_, sum_mem fun i _ => h i, c.sub_sum s k⟩
  · simp [adicSum_of_not_converges c]

protected theorem subst {u} (h : X ∈ ValAt r a) (p : 0 < ord u) (k : algebraMap _ (Ser (Ser F)) u ∈ ValAt s r) : subst u X ∈ ValAt s a := by
  rw [subst_eq_adicSum p (Val.series h.1)]
  refine ValAt.adicSum fun n => ?_
  obtain l | l := lt_or_ge n 0
  · simp [Val.coeff_eq_zero (n := n) h.1 (mod_cast l)]
  lift n to ℕ using l
  rw [zpow_natCast, Algebra.smul_def, map_pow]
  exact mul_le (ValAt.pow k n) (ValAt.C (h.2 n)) (by push_cast; linarith)

theorem of_gt (h : ∀ s > r, X ∈ ValAt s a) : X ∈ ValAt r a :=
  ((isClosed_mem_valAt X).preimage (f := (·, a)) (by fun_prop)).closure_subset_iff.2 (show Ioi r ⊆ _ from h) (by simp : r ∈ closure (Ioi r))

theorem concave {θ : ℝ} (h : X ∈ ValAt r a) (k : X ∈ ValAt s b) (p : 0 ≤ θ) (q : θ ≤ 1) : X ∈ ValAt (θ * r + (1 - θ) * s) (θ * a + (1 - θ) * b) :=
  ⟨h.1, fun n => (le_total (a - r * n) (b - s * n)).elim (fun _ => Val.mono (k.2 n) (by nlinarith)) fun _ => Val.mono (h.2 n) (by nlinarith)⟩

theorem eventually_notMem (h : X ∉ ValAt r a) : ∀ᶠ s in 𝓝 r, X ∉ ValAt s a :=
  ((isClosed_mem_valAt X).preimage (f := (·, a)) (by fun_prop)).isOpen_compl.mem_nhds h

theorem eventually_mem (h : X ∈ ValAt r a) (k : X ∈ ValAt 0 c) (p : 0 < r) (l : b < a) : ∀ᶠ s in 𝓝 r, X ∈ ValAt s b := by
  have : ∀ᶠ s in 𝓝 r, b < s / r * a + (1 - s / r) * c := continuousAt_const.eventually_lt (by fun_prop) (by simpa [p.ne'])
  filter_upwards [this, eventually_gt_nhds p] with s e q
  obtain o | o := le_total r s
  · exact mono (mono_radius h o) l.le
  · simpa [p.ne'] using mono (concave h k (div_pos q p).le ((div_le_one p).2 o)) e.le

end ValAt

theorem isClosed_valAt (r a : ℝ) : IsClosed (ValAt (F := F) r a : Set (Ser (Ser F))) := IsSeqClosed.isClosed fun _ _ h l =>
  have v := Eventually.of_forall (f := atTop) fun i => (h i).1
  ⟨Val.of_tendsto l v, fun n => Val.of_tendsto (tendsto_coeff l v n) (.of_forall fun i => (h i).2 n)⟩

@[simp] theorem C_mem_valAt_iff : C x ∈ ValAt r a ↔ x ∈ Val a := ⟨fun h => by simpa using h.2 0, ValAt.C⟩

theorem Scales.mem_valAt_iff {φ : Ser F →ₒ Ser F'} (h : Scales φ c) : map φ X ∈ ValAt r a ↔ X ∈ ValAt (r / c) (a / c) := by
  simp only [mem_valAt, map_mem_val_iff]
  exact and_congr_right fun v => by simp only [coeff_map φ (Val.series v), h.mem_val_iff, sub_div, mul_div_right_comm]

theorem rotate_mem_valAt_iff {u : Scalar (Ser F)} (z : u ≠ 0) : subst (C.scalar u * t _) X ∈ ValAt r a ↔ X ∈ ValAt (r + ord u) a := by
  have o : ord (C.scalar u * t _) = 1 := by simp [z]
  simp only [mem_valAt, subst_mem_val_iff (o ▸ one_pos), zero_div]
  refine and_congr_right fun v => forall_congr' fun n => ?_
  rw [coeff_rotate z (Val.series v), smul_mem_val_iff (zpow_ne_zero _ z), ord_zpow]; push_cast; ring_nf

end GaussianFoundations.Laurent.Ser
