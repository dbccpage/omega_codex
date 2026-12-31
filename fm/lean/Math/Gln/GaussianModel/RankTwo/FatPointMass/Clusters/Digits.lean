import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes

noncomputable section
namespace RankTwoForms.Mass.Discs
open GaussianFoundations Maass Points Finset Filter Topology
variable {p : RayPrime} {ρ q x t : ℕ}

def splice (q x t : ℕ) : ℕ := x % q + q * (t / q)

@[simp] theorem splice_mod : splice q x t % q = x % q := by simp [splice]

theorem slopes_eq (f : ℕ → ℝ) : slopes p f = (∑ x ∈ range (p.1 ^ p.1), f x) / (p.1 ^ p.1 : ℕ) := by
  simp [Points.slopes, Weight.uniform_apply, Fin.sum_univ_eq_sum_range]

theorem sum_digits (a b : ℕ) (f : ℕ → ℕ → ℝ) : ∑ x ∈ range (a * b), f (x % a) (x / a) = ∑ t ∈ range b, ∑ x ∈ range a, f x t := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
    refine congrArg _ (sum_congr rfl fun x m => ?_)
    rw [mem_range] at m
    simp [Nat.mul_add_div (Nat.zero_lt_of_lt m), Nat.mod_eq_of_lt m, Nat.div_eq_of_lt m]

theorem slopes_digits (l : ρ ≤ p) (f : ℕ → ℕ → ℝ) : (slopes p fun x => f (x % p.1 ^ ρ) (x / p.1 ^ ρ)) =
    (∑ x ∈ range (p.1 ^ ρ), (∑ t ∈ range (p.1 ^ (p - ρ)), f x t) / p.1 ^ (p - ρ)) / p.1 ^ ρ := by
  rw [slopes_eq, ← pow_mul_pow_sub p.1 l, sum_digits, sum_comm, ← sum_div, div_div, mul_comm]; simp

theorem slopes_low (l : ρ ≤ p) (f : ℕ → ℝ) : (slopes p fun x => f (x % p.1 ^ ρ)) = (∑ x ∈ range (p.1 ^ ρ), f x) / p.1 ^ ρ :=
  (slopes_digits l fun x _ => f x).trans (by simp [p.2.ne_zero])

theorem slopes_high (l : ρ ≤ p) (f : ℕ → ℝ) : (slopes p fun x => f (x / p.1 ^ ρ)) = (∑ t ∈ range (p.1 ^ (p - ρ)), f t) / p.1 ^ (p - ρ) :=
  (slopes_digits l fun _ => f).trans (by simp [p.2.ne_zero])

theorem slopes_splice (l : ρ ≤ p) (f : ℕ → ℝ) : (slopes p fun x => slopes p fun t => f (splice (p.1 ^ ρ) x t)) = slopes p f := by
  have := slopes_digits l fun x t => f (x + p.1 ^ ρ * t)
  simp only [Nat.mod_add_div] at this
  rw [this, ← slopes_low l]; exact Weight.congr _ fun x => slopes_high l fun t => f (x % p.1 ^ ρ + p.1 ^ ρ * t)

theorem prob_digit (l : ρ < p) (b : ℕ) : (slopes p).prob {t | t / p.1 ^ ρ % p = b} ≤ (p : ℝ)⁻¹ := by
  have := p.2.pos
  rw [← mul_one (Weight.prob ..), ← Weight.ite_const]
  obtain ⟨k, e⟩ : ∃ k, p - ρ = k + 1 := ⟨p - ρ - 1, by omega⟩
  rw [slopes_high l.le fun t => if t % p = b then 1 else 0, e, pow_succ' p.1, sum_digits _ _ fun t _ => if t = b then 1 else 0]
  simp; split_ifs
  · rw [pow_succ]; field_simp; rfl
  · simp

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W)

def Differ (ρ : ℕ) (x t : F.I → ℕ) : Prop := ∀ᶠ i in F.𝒰, t i / (F.p i).1 ^ ρ % F.p i ≠ x i / (F.p i).1 ^ ρ % F.p i

theorem ae_differ (ρ x) : ∀ᶠ t in F.slope.ae, Differ F ρ x t :=
  (Weight.ae_ulim_iff_tendsto_prob_zero _ (p := fun i t => t / (F.p i).1 ^ ρ % F.p i ≠ _)).2 <| squeeze_zero' (by simp)
    ((F.tendsto.eventually_gt_atTop ρ).mono fun _ l => by simpa only [not_not] using! prob_digit l _) F.tendsto_real.inv_tendsto_atTop

theorem exists_differ (α : Type) [Finite α] (ρ) {g : (F.I → ℕ) → Prop} (h : ∃ᶠ t in F.slope.ae, g t) :
    ∃ x : α → F.I → ℕ, (∀ a, g (x a)) ∧ Pairwise fun a b => Differ F ρ (x a) (x b) := by
  have : Std.Symm (Differ F ρ) := ⟨fun _ _ h => Eventually.mono h fun _ => Ne.symm⟩
  obtain ⟨x, a, b⟩ := exists_seq_of_forall_finset_exists' g (Differ F ρ) fun s _ => (h.and_eventually (s.eventually_all.2 fun x _ => ae_differ F ρ x)).exists
  obtain ⟨e, i⟩ := exists_injective_nat α
  exact ⟨x ∘ e, fun _ => a _, fun _ _ n => b (i.ne n)⟩

abbrev inDisc (ρ : ℕ) (x t : F.I → ℕ) (i : F.I) : ℕ := splice ((F.p i).1 ^ ρ) (x i) (t i)

end RankTwoForms.Mass.Discs
