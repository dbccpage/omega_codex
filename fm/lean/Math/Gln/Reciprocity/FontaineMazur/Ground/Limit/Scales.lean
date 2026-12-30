import Gln.Reciprocity.FontaineMazur.Ground.Limit.Defs

noncomputable section

open Filter Topology

namespace FontaineMazurTheory.Scales

variable {ι : Type}

@[simps factor] def ofFilter (l : Filter ι) [l.NeBot] (factor : ι → ℝ) (pos : ∀ i, 0 < factor i)
    (h : ∃ n : ι → ℕ, Tendsto n l atTop) : Scales ι :=
  ⟨.of l, factor, pos, h.imp fun _ h => h.mono_left (Ultrafilter.of_le l)⟩

theorem ofFilter_le (l : Filter ι) [l.NeBot] (factor pos h) :
    ((ofFilter l factor pos h).filter : Filter ι) ≤ l := Ultrafilter.of_le l

@[simps factor] def ofSeq (factor : ℕ → ℝ) (pos : ∀ i, 0 < factor i) : Scales ℕ :=
  ⟨hyperfilter ℕ, factor, pos, id, Nat.hyperfilter_le_atTop⟩

theorem ofSeq_le (factor pos) : ((ofSeq factor pos).filter : Filter ℕ) ≤ atTop :=
  Nat.hyperfilter_le_atTop

def ultrapower : Scales ℕ := ofSeq (fun _ => 1) fun _ => one_pos

@[simp] theorem ultrapower_factor (n : ℕ) : ultrapower.factor n = 1 := rfl

theorem ultrapower_le : (ultrapower.filter : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

variable (c : Scales ι)

@[simp] theorem factor_ne (i : ι) : c.factor i ≠ 0 := (c.factor_pos i).ne'

class IsFar : Prop where
  tendsto : Tendsto c.factor c.filter atTop

class IsBddBelow : Prop where
  exists_le : ∃ a > 0, ∀ᶠ i in c.filter, a ≤ c.factor i

instance [h : c.IsFar] : c.IsBddBelow := ⟨1, one_pos, h.tendsto.eventually_ge_atTop 1⟩

instance : ultrapower.IsBddBelow := ⟨1, one_pos, .of_forall fun _ => le_rfl⟩

theorem isFar_ofSeq {factor : ℕ → ℝ} (pos) (h : Tendsto factor atTop atTop) :
    (ofSeq factor pos).IsFar := ⟨h.mono_left (ofSeq_le _ _)⟩

variable {c} in
theorem le_of_tendsto_div {f : ι → ℝ} {a b : ℝ}
    (h : Tendsto (fun i => f i / c.factor i) c.filter (𝓝 a))
    (le : ∀ᶠ i in c.filter, f i ≤ b * c.factor i) : a ≤ b :=
  le_of_tendsto h (le.mono fun i => (div_le_iff₀ (c.factor_pos i)).2)

variable {c} in
theorem ge_of_tendsto_div {f : ι → ℝ} {a b : ℝ}
    (h : Tendsto (fun i => f i / c.factor i) c.filter (𝓝 a))
    (le : ∀ᶠ i in c.filter, b * c.factor i ≤ f i) : b ≤ a :=
  ge_of_tendsto h (le.mono fun i => (le_div_iff₀ (c.factor_pos i)).2)

variable {c} in
theorem eq_of_tendsto_div {f : ι → ℝ} {a b : ℝ}
    (h : Tendsto (fun i => f i / c.factor i) c.filter (𝓝 a))
    (eq : ∀ᶠ i in c.filter, f i = b * c.factor i) : a = b :=
  (le_of_tendsto_div h (eq.mono fun _ => Eq.le)).antisymm
    (ge_of_tendsto_div h (eq.mono fun _ => Eq.ge))

variable {c} in
theorem eventually_le_of_tendsto_div {f : ι → ℝ} {a b : ℝ}
    (h : Tendsto (fun i => f i / c.factor i) c.filter (𝓝 a)) (lt : a < b) :
    ∀ᶠ i in c.filter, f i ≤ b * c.factor i :=
  (h.eventually_le_const lt).mono fun i => (div_le_iff₀ (c.factor_pos i)).1

variable {c} in
theorem eventually_ge_of_tendsto_div {f : ι → ℝ} {a b : ℝ}
    (h : Tendsto (fun i => f i / c.factor i) c.filter (𝓝 a)) (lt : b < a) :
    ∀ᶠ i in c.filter, b * c.factor i ≤ f i :=
  (h.eventually_const_le lt).mono fun i => (le_div_iff₀ (c.factor_pos i)).1

def far : Scales ℕ := ofSeq (fun n => n + 1) fun _ => by positivity

@[simp] theorem far_factor (n : ℕ) : far.factor n = n + 1 := rfl

theorem far_le : (far.filter : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

instance : far.IsFar := isFar_ofSeq _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

variable {c} in
theorem isBddBelow_of_one_le (h : ∀ i, 1 ≤ c.factor i) : c.IsBddBelow := ⟨1, one_pos, .of_forall h⟩

theorem tendsto_const_div [h : c.IsFar] (a : ℝ) : Tendsto (fun i => a / c.factor i) c.filter (𝓝 0) :=
  h.tendsto.const_div_atTop a

theorem tendsto_mul_div (a : ℝ) : Tendsto (fun i => a * c.factor i / c.factor i) c.filter (𝓝 a) := by
  simp

theorem exists_tendsto_of_abs_le {f : ι → ℝ} {C : ℝ} (h : ∀ᶠ i in c.filter, |f i| ≤ C) :
    ∃ a, Tendsto f c.filter (𝓝 a) := by
  obtain ⟨a, -, h⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (c.filter.map f)
    (le_principal_iff.2 (h.mono fun _ => abs_le.1))
  exact ⟨a, h⟩

theorem exists_diagonal {p : ℕ → ι → Prop} (h : ∀ n, ∀ᶠ i in c.filter, p n i) :
    ∃ N : ι → ℕ, Tendsto N c.filter atTop ∧ ∀ᶠ i in c.filter, p (N i) i := by
  classical
  obtain ⟨M, hM⟩ := c.exists_tendsto
  refine ⟨fun i => Nat.findGreatest (p · i) (M i), tendsto_atTop.2 fun n => ?_, ?_⟩
  · filter_upwards [h n, hM.eventually_ge_atTop n] with i h₁ h₂ using Nat.le_findGreatest h₂ h₁
  · filter_upwards [h 0] with i h using Nat.findGreatest_spec (P := (p · i)) (Nat.zero_le _) h

theorem exists_diagonal_pos {p : ℝ → ι → Prop} (h : ∀ ε > 0, ∀ᶠ i in c.filter, p ε i) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε c.filter (𝓝 0) ∧ ∀ᶠ i in c.filter, p (ε i) i := by
  obtain ⟨N, hN, h⟩ := c.exists_diagonal fun n : ℕ => h (1 / (n + 1)) (by positivity)
  exact ⟨fun i => 1 / (N i + 1), fun i => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hN, h⟩

theorem eventually_forall {X : ι → Type*} [∀ i, Nonempty (X i)] {p : ∀ i, X i → Prop}
    (h : ∀ x : ∀ i, X i, (∀ᶠ i in c.filter, ¬p i (x i)) → False) : ∀ᶠ i in c.filter, ∀ x, p i x := by
  by_contra no
  obtain ⟨x, hx⟩ := skolem.1 ((Ultrafilter.eventually_not.2 no).mono fun _ => not_forall.1)
  exact h x hx

end FontaineMazurTheory.Scales
