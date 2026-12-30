import Gln.GaussianModel.MaassForms.Variety.SlowSequences

namespace Maass.Cycles
open Filter Topology
noncomputable section

variable {σ S : Type*} [AddCommMonoid S]

def leastGrowth (f : S → ℝ) (N X : S) : ℝ := ⨅ Y : {Y // ∀ M, f (X + M) ≤ f (Y + M)}, f (Y.1 + N) - f Y.1

theorem le_leastGrowth {f : S → ℝ} {N X : S} {v : ℝ} (h : ∀ Y, (∀ M, f (X + M) ≤ f (Y + M)) → v ≤ f (Y + N) - f Y) : v ≤ leastGrowth f N X :=
  have : Nonempty {Y // ∀ M, f (X + M) ≤ f (Y + M)} := ⟨X, fun _ => le_rfl⟩
  le_ciInf fun Y => h Y Y.2

variable (σ S) in
structure Count where
  dim : σ → S → ℝ
  B : S → ℕ → S
  nonneg (s X) : 0 ≤ dim s X
  mono (s X Y) : dim s X ≤ dim s (X + Y)
  growth (s X N) : ∃ (c : ℝ) (d : ℕ), ∀ j ≥ 1, dim s (X + (j : ℕ) • N) ≤ c * j ^ d
  dim_le (s N X) (m : ℕ) : dim s (X + B N m) ≤ dim s X + m * (dim s (X + N) - dim s X)
  le_dim (s N X) (m : ℕ) : m * leastGrowth (dim s) N X ≤ dim s (X + B N m)
  gaps (s N N' X) {m L : ℕ} (j : ℕ) : 0 < m → 0 < L → dim s (X + N) + j * leastGrowth (dim s) (N + N') X ≤
    dim s (X + j • (N + N')) + ((m : ℝ)⁻¹ + (L : ℝ)⁻¹) * dim s (X + B N m) + (1 - (L : ℝ)⁻¹) ^ j * dim s (X + m • N + j • N')

namespace Count
variable (C : Count σ S) {s s' : σ} {N N' X Y : S} {c v δ : ℝ}

def IsCoveredInDimension (s : σ) (X Y : S) : Prop := ∀ M, C.dim s (X + M) ≤ C.dim s (Y + M)

theorem le_add (s) (X Y : S) : C.IsCoveredInDimension s X (X + Y) := fun M => add_right_comm X M Y ▸ C.mono ..

variable {C} in
theorem IsCoveredInDimension.trans (h : C.IsCoveredInDimension s N X) (h' : C.IsCoveredInDimension s X Y) : C.IsCoveredInDimension s N Y := fun M => (h M).trans (h' M)

variable {C} in
theorem IsCoveredInDimension.growth_le (h : C.IsCoveredInDimension s X Y) (N) : leastGrowth (C.dim s) N X ≤ C.dim s (Y + N) - C.dim s Y :=
  ciInf_le (f := fun Y : {Y // C.IsCoveredInDimension s X Y} => C.dim s (Y.1 + N) - C.dim s Y.1) ⟨0, Set.forall_mem_range.2 fun _ => sub_nonneg.2 (C.mono ..)⟩ ⟨Y, h⟩

theorem tendsto_dim (s N X) : Tendsto (fun m : ℕ => C.dim s (X + C.B N m) / m) atTop (𝓝 (leastGrowth (C.dim s) N X)) := by
  refine tendsto_order.2 ⟨fun v l => (eventually_gt_atTop 0).mono fun m p => l.trans_le ((le_div_iff₀' (by positivity)).2 (C.le_dim ..)), fun v l => ?_⟩
  obtain ⟨Y, y, l⟩ : ∃ Y, C.IsCoveredInDimension s X Y ∧ C.dim s (Y + N) - C.dim s Y < v := by contrapose! l; exact le_leastGrowth l
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (C.dim s Y)).eventually_lt_const (sub_pos.2 l)] with m p l
  rw [div_lt_iff₀ (by positivity)] at l ⊢
  linarith [y (C.B N m), C.dim_le s N Y m]

def above (φ : σ → S → ℝ) : Set (σ → S → ℝ) := {ψ | φ ≤ ψ ∧ ∃ c ≥ 0, ∃ Y, ψ = fun s X => c * C.dim s (X + Y)}

structure Cycle where
  toFun : σ → S → ℝ
  mem : toFun ∈ closure (C.above toFun)

instance : FunLike C.Cycle σ (S → ℝ) := ⟨Cycle.toFun, fun ⟨_, _⟩ ⟨_, _⟩ _ => by congr⟩

def whole : C.Cycle := ⟨C.dim, subset_closure ⟨le_rfl, 1, zero_le_one, 0, by simp⟩⟩

@[simp] theorem whole_apply : C.whole s = C.dim s := rfl

variable {C}

namespace Cycle
variable (φ : C.Cycle)

theorem bound (G : (σ → S → ℝ) → ℝ) (h : ∀ c ≥ 0, ∀ Y, (∀ s X, φ s X ≤ c * C.dim s (X + Y)) → v ≤ G fun s X => c * C.dim s (X + Y))
    (g : Continuous G := by fun_prop) : v ≤ G φ :=
  closure_minimal (t := {ψ | v ≤ G ψ}) (by rintro _ ⟨l, c, p, Y, rfl⟩; exact h c p Y l) (isClosed_le continuous_const g) φ.mem

theorem nonneg (s X) : 0 ≤ φ s X := φ.bound (· s X) fun _ p _ _ => mul_nonneg p (C.nonneg ..)

theorem mono (h : C.IsCoveredInDimension s X Y) : φ s X ≤ φ s Y :=
  sub_nonneg.1 (φ.bound (fun ψ => ψ s Y - ψ s X) fun _ p M _ => sub_nonneg.2 (mul_le_mul_of_nonneg_left (h M) p))

theorem le_add (s X Y) : φ s X ≤ φ s (X + Y) := φ.mono (C.le_add s X Y)

theorem exists_above : ∃ c ≥ 0, ∃ Y, ∀ s X, φ s X ≤ c * C.dim s (X + Y) := by
  obtain ⟨_, l, c, p, Y, rfl⟩ := closure_nonempty_iff.1 ⟨_, φ.mem⟩
  exact ⟨c, p, Y, l⟩

theorem exists_lt (h : φ s X < v) : ∃ c ≥ 0, ∃ Y, (∀ s X, φ s X ≤ c * C.dim s (X + Y)) ∧ c * C.dim s (X + Y) < v := by
  contrapose! h
  exact φ.bound (· s X) h

theorem mem_of_tendsto {ψ : σ → S → ℝ} (φ : ℕ → C.Cycle) (c : ℕ → ℝ) (Y : ℕ → S) (p : ∀ m, 0 ≤ c m)
    (l : ∀ m > 0, ∀ s X, ψ s X ≤ c m * φ m s (X + Y m)) (t : ∀ s X, Tendsto (fun m => c m * φ m s (X + Y m)) atTop (𝓝 (ψ s X))) :
    ψ ∈ closure (C.above ψ) := by
  refine isClosed_closure.mem_of_tendsto (f := fun m s X => c m * φ m s (X + Y m))
    (tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 (t s)) ((eventually_gt_atTop 0).mono fun m m0 => ?_)
  refine map_mem_closure (f := fun (χ : σ → S → ℝ) s X => c m * χ s (X + Y m)) (by fun_prop) (φ m).mem ?_
  rintro _ ⟨u, b, q, Z, rfl⟩
  exact ⟨fun s X => (l m m0 s X).trans (mul_le_mul_of_nonneg_left (u ..) (p m)), _, mul_nonneg (p m) q, Y m + Z, by simp [mul_assoc, add_assoc]⟩

theorem exists_res (N) : ∃ ψ : C.Cycle, ∀ s X, (∀ m > 0, ψ s X ≤ φ s (X + C.B N m) / m) ∧ Tendsto (fun m => φ s (X + C.B N m) / m) atTop (𝓝 (ψ s X)) := by
  let ψ (s X) := ⨅ m : ℕ+, φ s (X + C.B N m) / m
  have l (s X) (m) (p : m > 0) : ψ s X ≤ φ s (X + C.B N m) / m :=
    ciInf_le (f := fun m : ℕ+ => φ s (X + C.B N m) / m) ⟨0, Set.forall_mem_range.2 fun _ => div_nonneg (φ.nonneg ..) (by positivity)⟩ ⟨m, p⟩
  have t (s X) : Tendsto (fun m => φ s (X + C.B N m) / m) atTop (𝓝 (ψ s X)) := by
    refine tendsto_order.2 ⟨fun v h => (eventually_gt_atTop 0).mono fun m p => h.trans_le (l s X m p), fun v h => ?_⟩
    obtain ⟨m, h⟩ := exists_lt_of_ciInf_lt h
    have m0 : (0 : ℝ) < m := by positivity
    obtain ⟨c, p, Y, u, h⟩ := φ.exists_lt ((div_lt_iff₀ m0).1 h)
    have : c * leastGrowth (C.dim s) N (X + Y) < v := by rw [add_right_comm] at h; nlinarith [C.le_dim s N (X + Y) m]
    refine (((C.tendsto_dim ..).const_mul c).eventually_lt_const this).mono fun j => LE.le.trans_lt ?_
    grw [u, add_right_comm, mul_div_assoc]
  refine ⟨⟨ψ, mem_of_tendsto (fun _ => φ) (fun m => (m : ℝ)⁻¹) (C.B N) (by simp) ?_ ?_⟩, fun s X => ⟨l s X, t s X⟩⟩ <;> simp only [inv_mul_eq_div]
  exacts [fun m p s X => l s X m p, t]

def res (N : S) : C.Cycle := (φ.exists_res N).choose

theorem res_le (N s X) {m : ℕ} (p : 0 < m) : φ.res N s X ≤ φ s (X + C.B N m) / m := ((φ.exists_res N).choose_spec s X).1 m p
theorem tendsto_res (N s X) : Tendsto (fun m => φ s (X + C.B N m) / m) atTop (𝓝 (φ.res N s X)) := ((φ.exists_res N).choose_spec s X).2

theorem le_res (h : ∀ m > 0, v ≤ φ s (X + C.B N m) / m) : v ≤ φ.res N s X := ge_of_tendsto (φ.tendsto_res ..) ((eventually_gt_atTop 0).mono h)

theorem res_le_least (u : ∀ s X, φ s X ≤ c * C.dim s (X + Y)) (N s X) : φ.res N s X ≤ c * leastGrowth (C.dim s) N (X + Y) :=
  le_of_tendsto_of_tendsto' (φ.tendsto_res ..) ((C.tendsto_dim ..).const_mul c) fun m => by grw [u, add_right_comm, mul_div_assoc]

theorem le_res_of_growth (h : ∀ c ≥ 0, ∀ Y, (∀ s X, φ s X ≤ c * C.dim s (X + Y)) → ∀ Z, C.IsCoveredInDimension s (X + Y) Z → v ≤ c * (C.dim s (Z + N) - C.dim s Z)) :
    v ≤ φ.res N s X := by
  refine φ.le_res fun m m0 => φ.bound (· s (X + C.B N m) / m) fun c p Y u => ?_
  obtain rfl | q := p.eq_or_lt
  · simpa using h 0 p Y u _ fun _ => le_rfl
  rw [mul_div_assoc, ← div_le_iff₀' q, add_right_comm]
  exact (le_leastGrowth fun Z z => (div_le_iff₀' q).2 (h c p Y u Z z)).trans ((le_div_iff₀' (by positivity)).2 (C.le_dim ..))

theorem res_le_growth (N s X) : φ.res N s X ≤ φ s (X + N) - φ s X :=
  φ.bound (fun ψ => ψ s (X + N) - ψ s X) fun c p Y u => by
    grw [φ.res_le_least u, IsCoveredInDimension.growth_le (C := C) (Y := X + Y) fun _ => le_rfl, add_right_comm, mul_sub]

theorem res_mono (h : C.IsCoveredInDimension s N N') (X) : φ.res N s X ≤ φ.res N' s X :=
  φ.le_res_of_growth fun c p Y u Z z => by grw [φ.res_le_least u, z.growth_le, add_comm Z, add_comm Z, h Z]

theorem res_add (N N' s X) : φ.res N s X + φ.res N' s X ≤ φ.res (N + N') s X :=
  φ.le_res_of_growth fun c p Y u Z z => by
    grw [φ.res_le_least u N, φ.res_le_least u N', z.growth_le N, (z.trans (C.le_add s Z N)).growth_le N', add_assoc]
    linarith

theorem mul_le_res (d : 0 ≤ δ) (h : ∀ X Y, C.IsCoveredInDimension s X Y → δ * C.dim s' X ≤ C.dim s (Y + N) - C.dim s Y) (X) : δ * φ s' X ≤ φ.res N s X :=
  φ.le_res_of_growth fun c p Y u Z z => by grw [u, ← h _ _ z, mul_left_comm]

theorem gaps (h : ∀ j ≥ 1, φ s (X + (j : ℕ) • (N + N')) ≤ j * φ.res (N + N') s X + v) : φ s (X + N) ≤ φ.res N s X + v := by
  refine sub_le_iff_le_add.1 (φ.le_res fun m m0 => ?_)
  have t := (tendsto_inv_atTop_nhds_zero_nat.const_add (m : ℝ)⁻¹).mul_const (φ s (X + C.B N m))
  rw [add_zero, inv_mul_eq_div] at t
  refine ge_of_tendsto t ((eventually_gt_atTop 0).mono fun L l => ?_)
  have r : 0 ≤ 1 - (L : ℝ)⁻¹ := sub_nonneg.2 (Nat.cast_inv_le_one _)
  obtain ⟨c, p, Y, u⟩ := φ.exists_above
  obtain ⟨b, d, g⟩ := C.growth s (X + m • N + Y) N'
  have t := ((tendsto_pow_const_mul_const_pow_of_lt_one d r (by simpa)).const_mul (c * b)).const_add (((m : ℝ)⁻¹ + (L : ℝ)⁻¹) * φ s (X + C.B N m))
  rw [mul_zero, add_zero] at t
  refine ge_of_tendsto t ((eventually_ge_atTop 1).mono fun j o => ?_)
  have e : j * φ.res (N + N') s X ≤ _ := φ.bound (fun ψ => ψ s (X + j • (N + N')) + ((m : ℝ)⁻¹ + (L : ℝ)⁻¹) * ψ s (X + C.B N m) +
      (1 - (L : ℝ)⁻¹) ^ j * ψ s (X + m • N + j • N') - ψ s (X + N)) fun c p Y u => by
    simp only [add_right_comm _ _ Y]
    grw [φ.res_le_least u]
    linarith [mul_le_mul_of_nonneg_left (C.gaps s N N' (X + Y) j m0 l) p]
  have : φ s (X + m • N + j • N') ≤ c * (b * j ^ d) := by grw [u, add_right_comm, g j o]
  linarith [h j o, mul_le_mul_of_nonneg_left this (pow_nonneg r j)]

end Cycle
end Count
end
end Maass.Cycles
